import Std.Data.HashMap
import Telos.Core.Native.TermOrderGen
import Telos.Core.Node.TermMemo

/-! Logos's term order (`termCmp`, copied in `TermOrderGen.lean`) on shared
terms. There is no cvc5 counterpart: cvc5 orders nodes by their ids.

The order sorts the monomials of `arith_poly_norm`'s normal forms. It is
lexicographic, so a comparison goes into the arguments only through equal
ones: two copies of a shared term are compared as trees, in time exponential in
the depth of the sharing. `termCmpShared` compares each pair of applications
once, remembering the pairs it found equal by their addresses (keeping the
terms, so that an address names one term), and answers `eq` on a term and
itself at once. By `@[csimp]` it is the compiled `termCmp` and `native_tcmp`
of the modules that import this one, the programs of `ArithmeticGen.lean` among
them. -/

open Eo SmtEval Telos.Node

set_option linter.unusedSimpArgs false

namespace Telos.NativeArithmetic

theorem stringCmp_eq (a b : native_String) : stringCmp a b = Eo.stringCmp a b := by
  induction a generalizing b <;> cases b <;> simp only [stringCmp, Eo.stringCmp]
  case cons.cons c cs ih d ds =>
    rw [ih, show natCmp c d = Eo.natCmp c d from rfl]
    generalize Eo.natCmp c d = o
    cases o <;> rfl

mutual

theorem termCmp_eq (a b : Term) : termCmp a b = Eo.termCmp a b := by
  rw [termCmp.eq_def, Eo.termCmp.eq_def]
  cases a <;> cases b <;> simp only [termCmp_eq, declCmp_eq, dtCmp_eq, consCmp_eq, stringCmp_eq] <;> rfl
termination_by structural a

theorem declCmp_eq (a b : DatatypeDecl) : datatypeDeclCmp a b = Eo.datatypeDeclCmp a b := by
  rw [datatypeDeclCmp.eq_def, Eo.datatypeDeclCmp.eq_def]
  cases a <;> cases b <;> simp only [declCmp_eq, dtCmp_eq, stringCmp_eq] <;> rfl
termination_by structural a

theorem dtCmp_eq (a b : Datatype) : datatypeCmp a b = Eo.datatypeCmp a b := by
  rw [datatypeCmp.eq_def, Eo.datatypeCmp.eq_def]
  cases a <;> cases b <;> simp only [dtCmp_eq, consCmp_eq] <;> rfl
termination_by structural a

theorem consCmp_eq (a b : DatatypeCons) : datatypeConsCmp a b = Eo.datatypeConsCmp a b := by
  rw [datatypeConsCmp.eq_def, Eo.datatypeConsCmp.eq_def]
  cases a <;> cases b <;> simp only [termCmp_eq, consCmp_eq] <;> rfl
termination_by structural a

end

private theorem natCmp_refl (n : native_Nat) : natCmp n n = .eq := by simp [natCmp]

private theorem intCmp_refl (n : native_Int) : intCmp n n = .eq := by simp [intCmp]

private theorem boolCmp_refl (b : native_Bool) : boolCmp b b = .eq := by cases b <;> rfl

private theorem stringCmp_refl (s : native_String) : stringCmp s s = .eq := by
  induction s with
  | nil => rfl
  | cons c s ih => simp only [stringCmp, natCmp_refl, ih]

mutual

theorem termCmp_refl (a : Term) : termCmp a a = .eq := by
  rw [termCmp.eq_def]
  cases a <;> simp only [termCmp_refl, declCmp_refl, natCmp_refl, intCmp_refl, boolCmp_refl,
    stringCmp_refl, ratCmp, userOpCmp, userOp1Cmp, userOp2Cmp, userOp3Cmp]
termination_by structural a

theorem declCmp_refl (a : DatatypeDecl) : datatypeDeclCmp a a = .eq := by
  rw [datatypeDeclCmp.eq_def]
  cases a <;> simp only [declCmp_refl, dtCmp_refl, stringCmp_refl, natCmp_refl]
termination_by structural a

theorem dtCmp_refl (a : Datatype) : datatypeCmp a a = .eq := by
  rw [datatypeCmp.eq_def]
  cases a <;> simp only [dtCmp_refl, consCmp_refl, natCmp_refl]
termination_by structural a

theorem consCmp_refl (a : DatatypeCons) : datatypeConsCmp a a = .eq := by
  rw [datatypeConsCmp.eq_def]
  cases a <;> simp only [termCmp_refl, consCmp_refl, natCmp_refl]
termination_by structural a

end

private theorem termCmp_apply (f x g y : Term) :
    termCmp (.Apply f x) (.Apply g y) = match termCmp f g with
      | .eq => termCmp x y
      | o => o := by
  rw [termCmp.eq_def]; rfl

private def decEqPtr (t s : Term) : Decidable (t = s) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t s fun _ => inferInstance

/-- The pairs of applications compared equal, by address, with the terms. -/
private abbrev CmpMemo := Std.HashMap (USize × USize) ((a : Term) × { b : Term // termCmp a b = .eq })

private def remembered (memo : CmpMemo) (key : USize × USize) (a b : Term) :
    Option (PLift (termCmp a b = .eq)) := do
  let ⟨u, v, huv⟩ ← memo.get? key
  letI := decEqPtr u a
  if hua : u = a then
    letI := decEqPtr v b
    if hvb : v = b then some ⟨hua ▸ hvb ▸ huv⟩ else none
  else none

private instance (a b : Term) : Inhabited { o : Ordering // o = termCmp a b } := ⟨⟨_, rfl⟩⟩

private partial def cmpM (a b : Term) : StateM CmpMemo { o : Ordering // o = termCmp a b } := do
  match ha : a, hb : b with
  | .Apply f x, .Apply g y =>
    let key := (termAddr a, termAddr b)
    if key.1 == key.2 then
      if let isTrue h := decEqPtr a b then return ⟨.eq, by rw [h, termCmp_refl]⟩
    if let some h := remembered (← get) key a b then return ⟨.eq, h.down.symm⟩
    let ⟨o₁, h₁⟩ ← cmpM f g
    match o₁, h₁ with
    | .eq, h₁ =>
      let ⟨o₂, h₂⟩ ← cmpM x y
      have h : o₂ = termCmp a b := by rw [ha, hb, termCmp_apply, ← h₁, h₂]
      if ho : o₂ = .eq then modify (·.insert key ⟨a, b, ho ▸ h.symm⟩)
      return ⟨o₂, h⟩
    | .lt, h₁ => return ⟨.lt, by rw [ha, hb, termCmp_apply, ← h₁]⟩
    | .gt, h₁ => return ⟨.gt, by rw [ha, hb, termCmp_apply, ← h₁]⟩
  | _, _ => return ⟨termCmp a b, rfl⟩

/-- `termCmp`, comparing each pair of shared applications once. -/
def termCmpShared (a b : Term) : Ordering :=
  match a, b with
  | .Apply _ _, .Apply _ _ => ((cmpM a b).run' {}).1
  | _, _ => termCmp a b

theorem termCmpShared_eq (a b : Term) : termCmpShared a b = termCmp a b := by
  unfold termCmpShared
  split
  · exact ((cmpM _ _).run' {}).2
  · rfl

@[csimp] theorem termCmp_csimp : @termCmp = @termCmpShared :=
  funext fun a => funext fun b => (termCmpShared_eq a b).symm

/-- `native_tcmp`, by `termCmpShared` (`native_tcmp` itself is compiled before
`termCmp_csimp`). -/
def nativeTcmpShared (a b : Term) : native_Bool :=
  match termCmpShared a b with
  | .lt => true
  | _ => false

@[csimp] theorem native_tcmp_csimp : @native_tcmp = @nativeTcmpShared := by
  funext a b
  unfold native_tcmp nativeTcmpShared
  rw [termCmpShared_eq]
  split <;> simp_all

end Telos.NativeArithmetic
