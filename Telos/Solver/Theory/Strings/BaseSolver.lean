import Telos.Solver.Theory.Strings.InferenceManager

/-!
# The base solver of the theory of strings

cvc5's `BaseSolver` (`src/theory/strings/base_solver.cpp`): the congruence of
terms modulo empty strings (`checkInit`), and the constants that classes are
entailed to be equal to (`checkConstantEquivalenceClasses`).
-/

namespace Telos.Solver.Strings

open Uf.EE

/-! ## The base solver (`BaseSolver`) -/

def baseInfo? (n : Node) : EEM (Option BaseEqcInfo) := return (← chk).baseInfo.get? ⟨n⟩

def setBaseInfo (n : Node) (b : BaseEqcInfo) : EEM Unit :=
  modifyChk fun c => { c with baseInfo := c.baseInfo.insert ⟨n⟩ b }

def isCongruent (n : Node) : EEM Bool := return (← st).congruent.contains ⟨n⟩

def addCongruent (n : Node) : EEM Unit := modifyStrings fun s => s.addCongruent n

/-- The signature of `n` in the term index (`TermIndex::add`): its operator
applied to the representatives of its arguments, without the empty ones of a
concatenation; and those representatives. -/
def signature (n : Node) : EEM (Node × Array Node) := do
  let .app op cs := n | return (n, #[])
  let isConcat := n.getKind == .STRING_CONCAT
  let mut c : Array Node := #[]
  for a in cs do
    let r ← rep a
    if isConcat && isEmptyWord r then continue
    c := c.push r
  return (.app op c, c)

/-- `checkInit`: the term index, the congruent terms, the string classes, and
the classes equal to a constant. -/
def checkInit : EEM Unit := do
  modifyChk fun c => { c with baseInfo := {}, termIndex := {}, concatChildren := {}, stringLikeEqc := #[] }
  let rlv := (← chk).relevant
  let mut i := 0
  repeat
    let some (j, eqc) ← nextClass i | break
    i := j + 1
    if eqc.typeHint == some .regExp then continue
    let isString := isStringLike eqc
    if isString then modifyChk fun c => { c with stringLikeEqc := c.stringLikeEqc.push eqc }
    let mut var : Option Node := none
    let mut prevConstLike : Option Node := none
    for n in ← classTerms eqc do
      -- the constant-like terms
      if isConstLike n then
        if let some prev := prevConstLike then
          -- `processConstantLike`
          match prev, n with
          | .app (.kind .SEQ_UNIT) #[a], .app (.kind .SEQ_UNIT) #[b] =>
            if !(← areEq b a) then
              let _ ← sendInference #[Node.eqNode n prev] (Node.eqNode b a) "STRINGS_UNIT_INJ"
              return
          | _, _ =>
            let _ ← sendInference #[Node.eqNode n prev] Node.mkFalse "STRINGS_UNIT_CONST_CONFLICT"
            return
        if prevConstLike.isNone || n.isConst then
          setBaseInfo eqc { bestContent := some n, bestScore := 0, base := some n, exp := none }
        if prevConstLike.isNone || n.isConst then prevConstLike := some n
      if eqc.typeHint == some .integer then continue
      if ← isCongruent n then continue
      match n with
      | .app _ cs =>
        if cs.isEmpty then continue
        let k := n.getKind
        if k == .EQUAL then continue
        let (sig, c) ← signature n
        match (← chk).termIndex.get? ⟨sig⟩ with
        | some nc =>
          if nc == n then continue
          if k == .STRING_CONCAT && !(← areEq nc n) then
            -- `STRINGS_I_NORM`: equal modulo empty components
            let mut exp : Array Node := #[]
            let mut c0 := 0
            let mut c1 := 0
            let mut expRep : Std.HashMap Key Node := {}
            let ncs := nc.getChildren
            let nnc := n.getChildren
            let getRep (m : Std.HashMap Key Node) (x : Node) : Node := Id.run do
              let mut x := x
              for _ in [0:m.size + 1] do
                match m.get? ⟨x⟩ with
                | some y => x := y
                | none => break
              return x
            while c0 < ncs.size || c1 < nnc.size do
              for t in [0, 1] do
                let nn := if t == 0 then ncs else nnc
                let mut ct := if t == 0 then c0 else c1
                while ct < nn.size do
                  let x := nn[ct]!
                  if isEmptyWord x || (← areEq x (emptyOf x)) then
                    if !isEmptyWord x then exp := exp.push (Node.eqNode x (emptyOf x))
                    ct := ct + 1
                  else break
                if t == 0 then c0 := ct else c1 := ct
              if c0 < ncs.size then
                if ncs[c0]! != nnc[c1]! then
                  let a := ncs[c0]!
                  let b := nnc[c1]!
                  let ra := getRep expRep a
                  let rb := getRep expRep b
                  if ra != rb then
                    expRep := expRep.insert ⟨rb⟩ ra
                    exp := exp.push (Node.eqNode a b)
                c0 := c0 + 1
                c1 := c1 + 1
            let _ ← sendInference exp (Node.eqNode n nc) "STRINGS_I_NORM"
          -- the relevant one of two congruent terms is indexed
          let mut cong := n
          if rlv.contains ⟨n⟩ && !rlv.contains ⟨nc⟩ then
            modifyChk fun ch => { ch with termIndex := ch.termIndex.insert ⟨sig⟩ n }
            cong := nc
          addCongruent cong
        | none =>
          modifyChk fun ch => { ch with termIndex := ch.termIndex.insert ⟨sig⟩ n }
          if k == .STRING_CONCAT then
            -- the trie of concatenations: each prefix's children
            for l in [0:c.size] do
              let pre := Node.app (.kind .STRING_CONCAT) (c.extract 0 l)
              let ch := ((← chk).concatChildren.get? ⟨pre⟩).getD #[]
              if !ch.contains c[l]! then
                modifyChk fun x => { x with concatChildren := x.concatChildren.insert ⟨pre⟩ (ch.push c[l]!) }
            if c.size == 1 then
              -- `STRINGS_I_NORM_S`: a concatenation of one non-empty component
              if !(← areEq c[0]! n) then
                let mut exp : Array Node := #[]
                let mut ns := n
                for x in cs do
                  if ← areEq x (emptyOf x) then
                    if !isEmptyWord x then exp := exp.push (Node.eqNode x (emptyOf x))
                  else ns := x
                let _ ← sendInference exp (Node.eqNode n ns) "STRINGS_I_NORM_S"
              addCongruent n
      | _ =>
        if n.isConst then continue
        -- all variables but the oldest are congruent
        match var with
        | none => var := some n
        | some v =>
          if ← nodeLt n v then
            addCongruent v
            var := some n
          else addCongruent n

/-- `getConstantEqc`. -/
def getConstantEqc (eqc : Node) : EEM (Option Node) := do
  match ← baseInfo? eqc with
  | some { bestContent := some c, .. } => return if c.isConst then some c else none
  | _ => return none

/-- `explainConstantEqc`: the constant of the class of `n`, with its explanation
added to `exp`. -/
def explainConstantEqc (n eqc : Node) (exp : Array Node) : EEM (Option Node × Array Node) := do
  match ← baseInfo? eqc with
  | some bei =>
    let some c := bei.bestContent | return (none, exp)
    if !c.isConst then return (none, exp)
    let exp := match bei.exp with | some e => flattenAnd e exp | none => exp
    let exp := match bei.base with | some b => addToExplanation n b exp | none => exp
    return (some c, exp)
  | none => return (none, exp)

/-- `checkConstantEquivalenceClasses` on the trie of concatenations, below the
prefix `path`, with the constants `vecc` of its components. -/
partial def checkConstEqcIndex (path : Array Node) (vecc : Array (Option Node)) (ensureConst isConst : Bool) :
    EEM Unit := do
  let sig := Node.app (.kind .STRING_CONCAT) path
  if let some n := (← chk).termIndex.get? ⟨sig⟩ then
    let c ← if isConst then pure (some (← mkNConcat (vecc.map (·.getD (emptyOf n))) n)) else pure none
    let skip ← match c with
      | some c => areEq n c
      | none => pure false
    if !skip then
      let mut countc := 0
      let mut exp : Array Node := #[]
      let mut vecnc : Array Node := #[]
      let mut contentSize := 0
      for x in n.getChildren do
        if let some emps ← isEqualEmptyWord x then
          exp := addToExplanation x emps exp
          continue
        let some vc := vecc[countc]! | do
          vecnc := vecnc.push x
          continue
        if !isConst then
          vecnc := vecnc.push vc
          contentSize := contentSize + wordLen vc
        if !(← areEq x vc) then
          let nrr ← rep x
          let bei := (← baseInfo? nrr).getD {}
          if let some e := bei.exp then exp := flattenAnd e exp
          exp := addToExplanation x (bei.base.getD x) exp
        else exp := addToExplanation x vc exp
        countc := countc + 1
      if !isConst then
        if contentSize > 0 then
          let nr ← rep n
          let bei := (← baseInfo? nr).getD {}
          let bc := bei.bestContent
          if !(bc.map (·.isConst)).getD false && (bc.isNone || contentSize > bei.bestScore) then
            let nct ← mkNConcat vecnc n
            setBaseInfo nr { bestContent := some nct, bestScore := contentSize, base := some n,
                             exp := if exp.isEmpty then bei.exp else some (mkAndU exp) }
            -- `(= x (str.++ "A" x))` is a conflict
            for nctc in nct.getChildren do
              if ← areEq nctc nr then
                let _ ← sendInference exp (Node.notNode (Node.eqNode nctc n)) "STRINGS_I_CYCLE_CONFLICT"
                return
          else setBaseInfo nr bei
      else
        let c := c.getD (emptyOf n)
        if ← hasTerm c then
          let _ ← sendInference exp (Node.eqNode n c) "STRINGS_I_CONST_MERGE"
          return
        else if !(← hasProcessed) then
          let nr ← rep n
          let bei := (← baseInfo? nr).getD {}
          let bcConst := (bei.bestContent.map (·.isConst)).getD false
          if !bcConst then
            setBaseInfo nr { bei with bestContent := some c, base := some n, exp := some (mkAndU exp) }
          else if some c != bei.bestContent then
            exp := match bei.exp with
              | none => addToExplanation n (bei.bestContent.getD c) exp
              | some e => addToExplanation n (bei.base.getD n) (exp.push e)
            let _ ← sendInference exp Node.mkFalse "STRINGS_I_CONST_CONFLICT"
            return
          else setBaseInfo nr bei
  let children ← sortNodes (((← chk).concatChildren.get? ⟨sig⟩).getD #[])
  for p in children do
    match ← getConstantEqc p with
    | some bc => checkConstEqcIndex (path.push p) (vecc.push (some bc)) ensureConst isConst
    | none =>
      if !ensureConst then checkConstEqcIndex (path.push p) (vecc.push none) ensureConst false
    if ← hasProcessed then break

/-- `checkConstantEquivalenceClasses`: to a fixed point, the classes entailed
to be constants; then the classes' best content. -/
def checkConstantEquivalenceClasses : EEM Unit := do
  repeat
    let prev := (← chk).baseInfo.size
    checkConstEqcIndex #[] #[] true true
    if (← hasProcessed) || (← chk).baseInfo.size <= prev then break
  if !(← hasProcessed) then checkConstEqcIndex #[] #[] false true

end Telos.Solver.Strings
