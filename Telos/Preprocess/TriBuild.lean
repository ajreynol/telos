import Std.Data.HashMap
import Telos.Core.Step.Certified
import Telos.Rewriter.Rewrite

/-!
# Building triangular substitution steps

The data of a `Certified.tri` step (`Telos/Core/Step/Tri.lean`), built by
non-clausal simplification: entries read off conjuncts of the result, the
justifications of substitutions, the ground order of the conjuncts the entries
come from, the certified rewrites, and the chain of each conjunct.

`substJ` implements `SubstitutionMap::apply`. A term of the substitution is replaced by
its value, which is substituted again (fixed point), and otherwise its children
are, by congruence. A rebuilt term is looked up again in the substitution.
Justifications are shared, as terms are, so the step is
linear in the size of the terms as DAGs. Substitution goes below every operator
kind and indexed operator: by congruence below those of `Op.substOk`, and into the
body of a quantifier. Below an application of a function that is not a declared
one, or of a constructor or selector of a type that is not a datatype, it does
not. If it would change something there, the step cannot be certified.

Nothing here needs a proof: the step is checked (`TriPlan.Ok`) before use.
-/

namespace Telos.Preprocess

open Node

/-- The `minPos` of a justification that uses no entry. (`@[noinline]`: the
compiler would put the literal back, parsed from a string at each use.) -/
@[noinline] def noPos : Nat := 1 <<< 60

/-- The data of a `TriPlan` being built. -/
structure TriB where
  entries : Array Entry := #[]
  justs : Array Just := #[]
  ground : Array GroundItem := #[]
  groundIdx : Std.HashMap Key Nat := {}
  rws : Array ((a : Node) × Rw a) := #[]
  reflIdx : Std.HashMap Key Nat := {}
  /-- The nodes substitution built, one copy of each (`TriM.share`). -/
  nodes : Std.HashMap Key Node := {}
  /-- The rewriter's cache, kept between the rewrites of a pass. -/
  rwCache : Cache := {}
  /-- The order of node ids of the rewriter (`NodeOrder`). -/
  order : NodeOrder := {}
  strictUserPatterns : Bool := false

abbrev TriM := StateT TriB (Except String)

namespace TriM

def addJust (J : Just) : TriM Nat :=
  modifyGet fun s => (s.justs.size, { s with justs := s.justs.push J })

def just (j : Nat) : TriM Just := do
  match (← get).justs[j]? with
  | some J => return J
  | none => throw "tri: no justification"

/-- `n`, or the node equal to it that substitution built before. Each literal is
substituted from the start, as the substitution grows, so the same large terms
are built again for each; another copy of a term is equal to the first only by
a comparison in full, at each lookup of the rewriter (its cache, the numbers of
the nodes). The children of `n` are shared already, so this compares only them. -/
def share (n : Node) : TriM Node :=
  modifyGet fun s => match s.nodes.get? ⟨n⟩ with
    | some m => (m, s)
    | none => (n, { s with nodes := s.nodes.insert ⟨n⟩ n })

/-- Number `n`, which substitution has just built, as a node created now
(`Cache.number`). A term that is then in normal form already is not built again
by the rewriter. -/
def number (n : Node) : TriM Unit :=
  modify fun s =>
    let c := s.rwCache
    let s := { s with rwCache := {} }
    { s with rwCache := (c.number s.order n).2 }

/-- The reflexive justification of `n`. -/
def refl (n : Node) : TriM Nat := do
  if let some j := (← get).reflIdx.get? ⟨n⟩ then return j
  let j ← addJust ⟨n, n, noPos, .refl⟩
  modify fun s => { s with reflIdx := s.reflIdx.insert ⟨n⟩ j }
  return j

/-- Add `n` to the ground order, recursing into children for locally ground nodes. -/
partial def ground (n : Node) : TriM Nat := do
  if let some g := (← get).groundIdx.get? ⟨n⟩ then return g
  let kids ← if n.groundLocal then n.getChildren.mapM ground else pure #[]
  modifyGet fun s =>
    (s.ground.size, { s with ground := s.ground.push ⟨n, kids⟩,
                             groundIdx := s.groundIdx.insert ⟨n⟩ s.ground.size })

/-- The entry `lhs ↦ rhs`, read off the conjunct `conj` of the result at `pos`. -/
def entry (lhs rhs : Node) (pos : Nat) (conj : Node) : TriM Nat := do
  let g ← ground conj
  modifyGet fun s => (s.entries.size, { s with entries := s.entries.push ⟨lhs, rhs, pos, g⟩ })

/-- A certified rewrite, as a chain step. -/
def rw {a : Node} (r : Rw a) : TriM ChainStep :=
  modifyGet fun s => (.rw s.rws.size, { s with rws := s.rws.push ⟨a, r⟩ })

end TriM

/-- A substitution: the entry of each term. -/
abbrev TSubst := Std.HashMap Key Nat

/-- Results of `substJ`, kept while the substitution grows: an entry for a term
drops the results that depend on that term (`SubstCache.drop`), and no others. -/
structure SubstCache where
  /-- By term: the justification, or `none` (unchanged). -/
  results : Std.HashMap Key (Option Nat) := {}
  /-- By term, the terms whose result was computed from its result, or by looking
  it up in the substitution. -/
  users : Std.HashMap Key (Array Key) := {}
  /-- The quantifiers with patterns, whose terms are not in `users`. -/
  patterns : Array Key := #[]

namespace SubstCache

/-- The result of `n` depends on that of `t`. -/
def use (c : SubstCache) (t n : Node) : SubstCache :=
  let ⟨results, users, patterns⟩ := c
  ⟨results, users.alter ⟨t⟩ fun us => some ((us.getD #[]).push ⟨n⟩), patterns⟩

/-- Drop the results that depend on `t`, which gets an entry in the substitution. -/
def drop (c : SubstCache) (t : Node) : SubstCache := Id.run do
  let ⟨results, users, patterns⟩ := c
  let mut results := results.erase ⟨t⟩
  let mut users := users
  let mut todo := patterns.push ⟨t⟩
  for n in patterns do results := results.erase n
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    let some us := users.get? n | continue
    users := users.erase n
    for u in us do
      if results.contains u then
        results := results.erase u
        todo := todo.push u
  return ⟨results, users, #[]⟩

end SubstCache

abbrev SubstM := StateT SubstCache TriM

/-- `SubstitutionMap::apply` of `σ` to a pattern of a quantifier (a term of `σ`
is replaced by its value, substituted again), which needs no justification:
CPC terms have no patterns. -/
partial def substPatsT (σ : TSubst) (n : Node) : TriM Node := do
  match σ.get? ⟨n⟩ with
  | some e =>
    let some E := (← get).entries[e]? | throw "tri: no entry"
    substPatsT σ E.rhs
  | none => match n with
    | .app op cs =>
      let n' ← TriM.share (.app op (← cs.mapM (substPatsT σ)))
      if σ.contains ⟨n'⟩ then substPatsT σ n' else pure n'
    | _ => return n

/-- `SubstitutionMap::apply` of `σ` to `n`: the justification relating `n` to
the result, or `none` if `n` is unchanged. The children are visited from the
last to the first, as cvc5's traversal with a stack does, and each term built is
numbered (`TriM.number`). -/
partial def substJ (σ : TSubst) (n : Node) : SubstM (Option Nat) := do
  if let some r := (← get).results.get? ⟨n⟩ then return r
  let r ← match σ.get? ⟨n⟩ with
    | some e => some <$> entryJ n e
    | none =>
      match n with
      | .app op cs =>
        if op.substOk then do
          let ks := (← cs.reverse.mapM fun c => do modify (·.use c n); substJ σ c).reverse
          if ks.all (·.isNone) then pure none
          else
            let kids ← (cs.zip ks).mapM fun (c, k) => match k with
              | some j => pure j
              | none => liftM (TriM.refl c)
            let Js ← kids.mapM fun j => liftM (TriM.just j)
            let n' ← liftM (TriM.share (.app op (Js.map (·.b))))
            liftM (TriM.number n')
            let minPos := Js.foldl (fun m J => min m J.minPos) noPos
            some <$> rebuilt ⟨n, n', minPos, .congr kids⟩
        else if op == .kind .FORALL || op == .kind .EXISTS then do
          -- the body, and the patterns (which CPC terms do not have, so
          -- their substitution needs no justification); the variables are
          -- left as they are
          let some body := cs[1]? | pure none
          let pats ← liftM ((cs.extract 2).mapM (substPatsT σ))
          unless pats.isEmpty do modify fun s => { s with patterns := s.patterns.push ⟨n⟩ }
          modify (·.use body n)
          let jb ← substJ σ body
          if jb.isNone && pats == cs.extract 2 then pure none else do
          let j ← match jb with
            | some j => pure j
            | none => liftM (TriM.refl body)
          let J ← liftM (TriM.just j)
          let n' ← liftM (TriM.share (.app op (#[cs[0]!, J.b] ++ pats)))
          liftM (TriM.number n')
          some <$> rebuilt ⟨n, n', J.minPos, .body j⟩
        else do
          let ks ← cs.mapM fun c => do modify (·.use c n); substJ σ c
          if ks.any (·.isSome) then throw "tri: substitution below an operator"
          pure none
      | _ => pure none
  modify fun ⟨results, users, patterns⟩ => ⟨results.insert ⟨n⟩ r, users, patterns⟩
  return r
where
  /-- The value of the entry `e`, for the result of `n`. -/
  entryJ (n : Node) (e : Nat) : SubstM Nat := do
    let some E := (← liftM (get : TriM TriB)).entries[e]? | throw "tri: no entry"
    modify (·.use E.rhs n)
    let kj ← match ← substJ σ E.rhs with
      | some j => pure j
      | none => liftM (TriM.refl E.rhs)
    let K ← liftM (TriM.just kj)
    liftM (TriM.addJust ⟨E.lhs, K.b, min E.pos K.minPos, .entry e kj⟩)
  rebuilt (J : Just) : SubstM Nat := do
    let j ← liftM (TriM.addJust J)
    modify (·.use J.b J.a)
    let some e := σ.get? ⟨J.b⟩ | return j
    let k ← entryJ J.a e
    let K ← liftM (TriM.just k)
    liftM (TriM.addJust ⟨J.a, K.b, min J.minPos K.minPos, .trans j k⟩)

/-- `applyTrusted(n, rw)` of a substitution: its application to `n`, then the
rewrite; the result and the chain steps (none when the result is `n`). -/
def applyRwJ (σ : TSubst) (n : Node) : SubstM (Node × Array ChainStep) := do
  let some j ← substJ σ n | return (n, #[])
  let n₁ := (← liftM (TriM.just j)).b
  let r ← liftM (modifyGet fun s : TriB =>
    -- (the cache is taken out of the state, so that it is updated in place)
    let c := s.rwCache
    let s := { s with rwCache := {} }
    let (r, c) := rewriteCertCached c n₁ s.order s.strictUserPatterns
    (r, { s with rwCache := c }) : TriM (Rw n₁))
  if r.1 == n then return (n, #[])
  if r.1 == n₁ then return (n₁, #[.subst j])
  return (r.1, #[.subst j, ← liftM (TriM.rw r)])

/-- `processLearnedLit` (and the simplification of an assertion): the
substitution `σn`, then `σc` to a fixed point, each followed by the rewriter.
The caches are those of `σn` and `σc`. -/
def simplifyJ (σn σc : TSubst) (cn cc : SubstCache) (n : Node) :
    TriM ((Node × Array ChainStep) × SubstCache × SubstCache) := do
  let ((n₁, st₁), cn) ← (applyRwJ σn n).run cn
  let mut cur := n₁
  let mut steps := st₁
  let mut cc := cc
  for _ in [0:1000] do
    let ((n₂, st₂), cc') ← (applyRwJ σc cur).run cc
    cc := cc'
    if st₂.isEmpty then break
    steps := steps ++ st₂
    cur := n₂
  return ((cur, steps), cn, cc)

/-- The `Certified.tri` step from `n` to `k`, if its side condition holds. -/
def triRw (n k : Node) (B : TriB) (chains : Array (Array ChainStep)) : Option (Rw n) :=
  let P : TriPlan := { entries := B.entries, justs := B.justs, ground := B.ground,
                       rws := B.rws.map (fun r => (r.1, r.2.1)), chains }
  if h : P.Ok n k = true then
    some ⟨k, .tri P h (fun r hr =>
      have hr' : r < B.rws.size := by simpa [P] using hr
      cast (by simp [P]) (B.rws[r]'hr').2.2) (.refl k)⟩
  else none

end Telos.Preprocess
