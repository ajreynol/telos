import Telos.Solver.Theory.Strings.BaseSolver

/-!
# The core solver of the theory of strings

cvc5's `CoreSolver` (`src/theory/strings/core_solver.cpp`), with its normal
forms (`NormalForm`, `normal_form.cpp`): cycles of concatenations
(`checkCycles`), flat forms (`checkFlatForms`), normal forms and their
unification (`checkNormalFormsEq`), disequalities (`checkNormalFormsDeq`) and
length normalization (`checkLengthsEqc`). A looping word equation, which needs
regular expressions, makes the check incomplete (`State.incomplete`).
-/

namespace Telos.Solver.Strings

open Uf.EE

/-! ## Normal forms (`NormalForm`) -/

namespace NormalForm

/-- `init`. -/
def init (base : Node) : NormalForm :=
  { base, nf := if base.isConst && wordLen base == 0 then #[] else #[base] }

def reverse (nf : NormalForm) : NormalForm := { nf with nf := nf.nf.reverse, isRev := !nf.isRev }

/-- `addToExplanation`. -/
def addExp (nf : NormalForm) (exp : Node) (newVal newRevVal : Nat) : NormalForm :=
  let d := if nf.exp.contains exp then nf.exp else nf.exp.push exp
  let dep := match nf.expDep.get? ⟨exp⟩ with
    | none => (newVal, newRevVal)
    | some (f, r) => (if newVal > f then f else newVal, if newRevVal > r then newRevVal else r)
  { nf with exp := d, expDep := nf.expDep.insert ⟨exp⟩ dep }

/-- `getExplanation`. -/
def getExplanation (nf : NormalForm) (index : Int) (cur : Array Node) : Array Node :=
  if index < 0 then cur ++ nf.exp else
  nf.exp.foldl (fun acc e =>
    let (f, r) := (nf.expDep.get? ⟨e⟩).getD (0, 0)
    let dep := if nf.isRev then r else f
    if (dep : Int) <= index then acc.push e else acc) cur

/-- `getExplanationForPrefixEq`. -/
def explainPrefixEq (nfi nfj : NormalForm) (ii ij : Int) (cur : Array Node) : Array Node :=
  let cur := nfi.getExplanation ii cur
  let cur := nfj.getExplanation ij cur
  cur.push (Node.eqNode nfi.base nfj.base)

/-- `splitConstant`: the component at `index` split into `c1` and `c2`. -/
def splitConst (nf : NormalForm) (index : Nat) (c1 c2 : Node) : NormalForm :=
  let v := nf.nf
  let v := (v.extract 0 (index + 1)).set! index c1 ++ #[c2] ++ v.extract (index + 1) v.size
  let size := v.size
  let dep := nf.expDep.fold (fun m k (f, r) =>
    let inc (b : Bool) (x : Nat) : Nat :=
      let increment := if b == nf.isRev then x > index else (size - 1 - x) < index
      if increment then x + 1 else x
    m.insert k (inc false f, inc true r)) {}
  { nf with nf := v, expDep := dep }

/-- `collectConstantStringAt`: the constants from `index` on, concatenated (in
order), and the index after them. -/
def collectConstantStringAt (nf : NormalForm) (index : Nat) : Option Node × Nat := Id.run do
  let mut c : Array Node := #[]
  let mut i := index
  while i < nf.nf.size && nf.nf[i]!.isConst do
    c := c.push nf.nf[i]!
    i := i + 1
  if c.isEmpty then return (none, i)
  return (some (mkConcatA (if nf.isRev then c.reverse else c)), i)

end NormalForm

/-! ## The core solver (`CoreSolver`) -/

def normalForm (n : Node) : EEM NormalForm := do
  return ((← chk).normalForms.get? ⟨n⟩).getD default

def CoreInferInfo.upd (i : CoreInferInfo) (f : Inference → Inference) : CoreInferInfo :=
  { i with infer := f i.infer }

def pushPinfer (i : CoreInferInfo) : EEM Unit := modifyChk fun c => { c with pinfers := c.pinfers.push i }

/-- `checkCycles` from the class `eqc`: its concatenations' flat forms, and the
classes in an acyclic order; a cycle through `eqc` makes the other components
empty. The class closing a cycle, if any, and the explanation. -/
partial def checkCyclesRec (eqc : Node) (curr exp : Array Node) : EEM (Option Node × Array Node) := do
  if curr.contains eqc then return (some eqc, exp)
  if (← chk).stringsEqc.contains eqc then return (none, exp)
  let curr := curr.push eqc
  let mut exp := exp
  let rlv := (← chk).relevant
  let mut hasRlv := false
  for n in ← classTerms eqc do
    if !rlv.contains ⟨n⟩ then continue
    hasRlv := true
    if n.getKind != .STRING_CONCAT || (← isCongruent n) then continue
    if !isEmptyWord eqc then
      modifyChk fun c => { c with eqcConcats := c.eqcConcats.insert ⟨eqc⟩ (((c.eqcConcats.get? ⟨eqc⟩).getD #[]).push n) }
    let cs := n.getChildren
    for i in [0:cs.size] do
      let nc := cs[i]!
      let nr ← rep nc
      if isEmptyWord eqc then
        if !isEmptyWord nr then
          let _ ← sendInference #[Node.eqNode n (emptyOf n)] (Node.eqNode nc (emptyOf n)) "STRINGS_I_CYCLE_E"
          return (none, exp)
      else
        if !isEmptyWord nr then
          modifyChk fun c => { c with
            flatForm := c.flatForm.insert ⟨n⟩ (((c.flatForm.get? ⟨n⟩).getD #[]).push nr)
            flatFormIndex := c.flatFormIndex.insert ⟨n⟩ (((c.flatFormIndex.get? ⟨n⟩).getD #[]).push i) }
        let (ncy, exp') ← checkCyclesRec nr curr exp
        exp := exp'
        if let some ncy := ncy then
          exp := addToExplanation n eqc exp
          exp := addToExplanation nr nc exp
          if ncy == eqc then
            for j in [0:cs.size] do
              if j != i && !(← areEq cs[j]! (emptyOf n)) then
                let _ ← sendInference exp (Node.eqNode cs[j]! (emptyOf n)) "STRINGS_I_CYCLE"
                return (none, exp)
            return (none, exp)
          else return (some ncy, exp)
        else if ← hasProcessed then return (none, exp)
  if hasRlv then modifyChk fun c => { c with stringsEqc := c.stringsEqc.push eqc }
  return (none, exp)

/-- `checkCycles`. -/
def checkCycles : EEM Unit := do
  modifyChk fun c => { c with flatForm := {}, flatFormIndex := {}, eqcConcats := {}, stringsEqc := #[] }
  for r in (← chk).stringLikeEqc do
    let _ ← checkCyclesRec r #[] #[]
    if ← hasProcessed then return

def ff (n : Node) : EEM (Array Node) := return ((← chk).flatForm.get? ⟨n⟩).getD #[]
def ffi (n : Node) : EEM (Array Nat) := return ((← chk).flatFormIndex.get? ⟨n⟩).getD #[]

/-- `checkFlatForm`: the flat forms of the concatenations `eqc` of a class,
from the one at `start`, unified left to right (`isRev`: right to left). -/
def checkFlatForm (eqc : Array Node) (start : Nat) (isRev : Bool) : EEM Unit := do
  let mut count := 0
  let mut inelig : Array Node := eqc.extract 0 (start + 1)
  let mut a := eqc[start]!
  let mut b := a
  let mut lant : Option Node := none
  repeat
    let mut exp : Array Node := #[]
    let mut conc : Option Node := none
    let mut infType := ""
    let asize := (← ff a).size
    if count == asize then
      for i in [start + 1 : eqc.size] do
        b := eqc[i]!
        if inelig.contains b then continue
        let bsize := (← ff b).size
        if count < bsize then
          let fb ← ffi b
          let cc := (List.range (bsize - count)).toArray.map fun j =>
            Node.eqNode b.getChildren[fb[count + j]!]! (emptyOf b)
          conc := some (mkAndU cc)
          infType := "STRINGS_F_ENDPOINT_EMP"
          a := eqc[i]!
          b := eqc[start]!
          break
        inelig := inelig.push eqc[i]!
    else
      let curr := (← ff a)[count]!
      let currC ← getConstantEqc curr
      let ac := a.getChildren[(← ffi a)[count]!]!
      let (lcurr, lexp) ← getLength ac #[]
      for i in [start + 1 : eqc.size] do
        b := eqc[i]!
        if inelig.contains b then continue
        let ffb ← ff b
        if count == ffb.size then
          inelig := inelig.push b
          let fa ← ffi a
          let cc := (List.range (asize - count)).toArray.map fun j =>
            Node.eqNode a.getChildren[fa[count + j]!]! (emptyOf a)
          conc := some (mkAndU cc)
          infType := "STRINGS_F_ENDPOINT_EMP"
          break
        let cc := ffb[count]!
        if cc != curr then
          let bc := b.getChildren[(← ffi b)[count]!]!
          inelig := inelig.push b
          let ccC ← getConstantEqc cc
          if let (some cuc, some ccc) := (currC, ccC) then
            if (splitConstant ccc cuc isRev).isNone then
              let (_, e1) ← explainConstantEqc ac curr exp
              let (_, e2) ← explainConstantEqc bc cc e1
              exp := e2
              conc := some Node.mkFalse
              infType := "STRINGS_F_CONST"
              break
          else if asize - 1 == count && ffb.size - 1 == count then
            conc := some (Node.eqNode ac bc)
            infType := "STRINGS_F_ENDPOINT_EQ"
            break
          else
            let (lcc, lexp2) ← getLength bc #[]
            if ← areEq lcurr lcc then
              let lexpc := addToExplanation lcurr lcc (lexp ++ lexp2)
              lant := some (mkAndU lexpc)
              conc := some (Node.eqNode ac bc)
              infType := "STRINGS_F_UNIFY"
              break
    if let some cn := conc then
      let fa ← ffi a
      let fb ← ffi b
      for j in [0:count] do
        exp := addToExplanation a.getChildren[fa[j]!]! b.getChildren[fb[j]!]! exp
      for t in [0, 1] do
        let c := if t == 0 then a else b
        let nc := c.getNumChildren
        let jj : Int := if infType == "STRINGS_F_ENDPOINT_EQ" || (t == 1 && infType == "STRINGS_F_ENDPOINT_EMP") then
            (if isRev then -1 else nc)
          else (if t == 0 then fa[count]! else fb[count]!)
        let startj : Int := if isRev then jj + 1 else 0
        let endj : Int := if isRev then nc else jj
        let mut j := startj
        while j < endj do
          let x := c.getChildren[j.toNat]!
          if ← areEq x (emptyOf x) then exp := addToExplanation x (emptyOf x) exp
          j := j + 1
      exp := addToExplanation a b exp
      if let some l := lant then exp := exp.push l
      let _ ← sendInference exp cn infType isRev
      return
    count := count + 1
    if inelig.size >= eqc.size then break

/-- `checkFlatForms`. -/
def checkFlatForms : EEM Unit := do
  -- (1) the constant components of the flat forms of a constant class must
  -- occur in it, in order
  for eqc in (← chk).stringsEqc do
    let some c ← getConstantEqc eqc | continue
    for n in ((← chk).eqcConcats.get? ⟨eqc⟩).getD #[] do
      let f ← ff n
      if !canConstantContainList c f then
        let fi ← ffi n
        let firstc := f.findIdx? (·.isConst)
        let lastc := (f.reverse.findIdx? (·.isConst)).map (f.size - 1 - ·)
        let mut exp : Array Node := #[]
        if let (some fc, some lc) := (firstc, lastc) then
          for e in [fc : lc + 1] do
            if f[e]!.isConst then exp := addToExplanation n.getChildren[fi[e]!]! f[e]! exp
        let (_, exp') ← explainConstantEqc n eqc exp
        let _ ← sendInference exp' Node.mkFalse "STRINGS_F_NCTN"
        return
  -- (2) unification of the flat forms
  for eqc in (← chk).stringsEqc do
    let ns := ((← chk).eqcConcats.get? ⟨eqc⟩).getD #[]
    if ns.size <= 1 then continue
    for start in [0 : ns.size - 1] do
      for r in [0, 1] do
        checkFlatForm ns start (r == 1)
        if ← inConflict then return
        for n in ns do
          modifyChk fun c => { c with
            flatForm := c.flatForm.modify ⟨n⟩ (·.reverse)
            flatFormIndex := c.flatFormIndex.modify ⟨n⟩ (·.reverse) }

/-- `getNormalForms`: the normal forms of the relevant terms of the class, and
the index of each term's. -/
def getNormalForms (eqc : Node) : EEM (Array NormalForm × Std.HashMap Key Nat) := do
  let mut eqcNonC := eqc
  let mut nfs : Array NormalForm := #[]
  let mut idx : Std.HashMap Key Nat := {}
  let rlv := (← chk).relevant
  for n in ← classTerms eqc do
    if !(n.isConst || (!(← isCongruent n) && rlv.contains ⟨n⟩)) then continue
    let isCLike := isConstLike n
    if !(isCLike || n.getKind == .STRING_CONCAT) then
      eqcNonC := n
      continue
    let mut cur : NormalForm := NormalForm.init n
    if !isCLike then
      cur := { base := n }
      for x in n.getChildren do
        let nr ← rep x
        let nfr ← normalForm nr
        let origSize := cur.nf.size
        let addSize := nfr.nf.size
        cur := { cur with nf := cur.nf ++ nfr.nf }
        for e in nfr.exp do
          let (f, r) := (nfr.expDep.get? ⟨e⟩).getD (0, 0)
          cur := cur.addExp e (origSize + f) (origSize + (addSize - r))
        if nfr.base != x then
          cur := cur.addExp (Node.eqNode x nfr.base) origSize (origSize + addSize)
      let total := cur.nf.size
      cur := { cur with expDep := cur.expDep.fold (fun m k (f, r) => m.insert k (f, total - r)) {} }
    if cur.nf.size > 1 || (cur.nf.size == 1 && isConstLike cur.nf[0]!) then
      idx := idx.insert ⟨n⟩ nfs.size
      nfs := nfs.push cur
  if nfs.isEmpty then nfs := #[NormalForm.init eqcNonC]
  return (nfs, idx)

/-- `processLoop`, as far as it goes without regular expressions: the conflict
of constants, and the splits on emptiness; otherwise skipped, and the check is
incomplete. -/
def processLoop (nfi nfj : NormalForm) (loopIndex index : Nat) (info : CoreInferInfo) :
    EEM (Option (Option CoreInferInfo)) := do
  let veci := nfi.nf
  let vecoi := nfj.nf
  let tYz ← mkNConcat (veci.extract index loopIndex) nfi.base
  let sZy ← mkNConcat (vecoi.extract (index + 1) vecoi.size) nfi.base
  let r ← mkNConcat (veci.extract (loopIndex + 1) veci.size) nfi.base
  let mut info := info
  let mut sZy := sZy
  let mut r := r
  if sZy.isConst && r.isConst && !isEmptyWord r then
    -- `String::tailcmp`
    let x := (word? sZy).getD []
    let y := (word? r).getD []
    let tail : Option Int := Id.run do
      let mut i : Int := x.length - 1
      let mut j : Int := y.length - 1
      while i >= 0 && j >= 0 do
        if x[i.toNat]! != y[j.toNat]! then return none
        i := i - 1
        j := j - 1
      return some (if i == -1 then -(j + 1) else i + 1)
    match tail with
    | some c =>
      if c >= 0 then
        sZy := wordSubstr sZy 0 (some c.toNat)
        r := emptyWord
      else
        let _ ← sendInference info.infer.exp Node.mkFalse "STRINGS_FLOOP_CONFLICT" false true
        return some none
    | none =>
      let _ ← sendInference info.infer.exp Node.mkFalse "STRINGS_FLOOP_CONFLICT" false true
      return some none
  for i in [0, 1] do
    let t := if i == 0 then veci[loopIndex]! else tYz
    let splitEq := Node.eqNode t (emptyOf t)
    let splitEqr ← rw splitEq
    if !splitEqr.isConst then
      match ← explainNonEmpty t with
      | none =>
        info := (info.upd fun ii => { ii with exp := #[], id := "STRINGS_LEN_SPLIT_EMP", conc := Node.mkNode .OR #[splitEq, Node.notNode splitEq] })
        return some (some info)
      | some e => info := (info.upd fun ii => { ii with exp := info.infer.exp.push e })
  -- the conclusion needs regular expressions (stage 3)
  modifyChk fun c => { c with modelUnsound := true }
  return none

/-- `processSimpleNEq`: the normal forms `nfi` and `nfj` of equal terms,
unified from `index` (`isRev`: from the end), up to `rproc` components from
the end; an inference (sent or possible) if they differ. Whether they are the
same, and the normal forms and index after. -/
def processSimpleNEq (nfi nfj : NormalForm) (index : Nat) (isRev : Bool) (rproc : Nat) :
    EEM (Bool × NormalForm × NormalForm × Nat) := do
  let mut nfi := nfi
  let mut nfj := nfj
  let mut index := index
  repeat
    let nfiv := nfi.nf
    let nfjv := nfj.nf
    let lhsDone := index == nfiv.size - rproc
    let rhsDone := index == nfjv.size - rproc
    if lhsDone && rhsDone then return (true, nfi, nfj, index)
    if lhsDone || rhsDone then
      let nfkv := if lhsDone then nfjv else nfiv
      let currExp := NormalForm.explainPrefixEq nfi nfj (-1) (-1) #[]
      let mut k := index
      while !(← inConflict) && k < nfkv.size - rproc do
        let _ ← sendInference currExp (Node.eqNode nfkv[k]! (emptyOf nfi.base)) "STRINGS_N_ENDPOINT_EMP" isRev
        k := k + 1
      break
    let x := nfiv[index]!
    let y := nfjv[index]!
    if ← areEq x y then
      index := index + 1
      continue
    let (xLen, lenExp) ← getLength x #[]
    let (yLen, lenExp) ← getLength y lenExp
    if ← areEq xLen yLen then
      let ant := NormalForm.explainPrefixEq nfi nfj index index #[]
      if x.isConst && y.isConst then
        let _ ← sendInference ant Node.mkFalse "STRINGS_N_CONST" isRev true
        return (false, nfi, nfj, index)
      let lenExp := addToExplanation xLen yLen lenExp
      let _ ← sendInference (ant.push (mkAndU lenExp)) (Node.eqNode x y) "STRINGS_N_UNIFY" isRev
      break
    if (!x.isConst && index == nfiv.size - rproc - 1) || (!y.isConst && index == nfjv.size - rproc - 1) then
      let mut eqn : Array Node := #[]
      for v in [nfiv, nfjv] do
        let mut eqnc : Array Node := #[]
        for i in [index : v.size - rproc] do
          eqnc := if isRev then #[v[i]!] ++ eqnc else eqnc.push v[i]!
        eqn := eqn.push (← mkNConcat eqnc nfi.base)
      if !(← areEq eqn[0]! eqn[1]!) then
        let antec := NormalForm.explainPrefixEq nfi nfj (-1) (-1) #[]
        let _ ← sendInference antec (Node.eqNode eqn[0]! eqn[1]!) "STRINGS_N_ENDPOINT_EQ" isRev true
      else return (true, nfi, nfj, index)
      break
    if x.isConst && y.isConst then
      let xw := (word? x).getD []
      let yw := (word? y).getD []
      let minLen := min xw.length yw.length
      if wordNcmp xw yw minLen isRev then
        let xShorter := xw.length < yw.length
        let cl := if xShorter then y else x
        let ns := if xShorter then x else y
        let clw := (word? cl).getD []
        let rem := if isRev then mkWord (clw.take (clw.length - minLen)) else mkWord (clw.drop minLen)
        if xShorter then nfj := nfj.splitConst index ns rem else nfi := nfi.splitConst index ns rem
        index := index + 1
        continue
      else
        let antec := NormalForm.explainPrefixEq nfi nfj index index #[]
        let _ ← sendInference antec Node.mkFalse "STRINGS_N_CONST" isRev true
        break
    -- a possible inference
    let mut info : CoreInferInfo := { infer := { id := "UNKNOWN", conc := Node.mkTrue }, index, rev := isRev }
    if !(← areDiseq xLen yLen) && !(← areEq xLen yLen) && !x.isConst && !y.isConst then
      let lenEq ← rw (Node.eqNode xLen yLen)
      pushPinfer (info.upd fun ii => { ii with id := "STRINGS_LEN_SPLIT", conc := Node.mkNode .OR #[lenEq, negLit lenEq], phases := #[(lenEq, true)] })
      break
    -- `detectLoop`
    let mut loop : Option (Bool × Nat) := none
    for r in [0, 1] do
      let nfv := if r == 0 then nfiv else nfjv
      let nfov := if r == 0 then nfjv else nfiv
      if nfov[index]!.isConst then continue
      let mut found := false
      for lp in [index + 1 : nfv.size - rproc] do
        if nfv[lp]! == nfov[index]! then
          if r == 0 || loop.isNone then loop := some (r == 0, lp)
          found := true
          break
      if found && r == 0 then break
    if let some (inI, lp) := loop then
      if !isRev then
        let info0 := (info.upd fun ii => { ii with exp := NormalForm.explainPrefixEq nfi nfj (-1) (-1) #[] })
        let res ← if inI then processLoop nfi nfj lp index info0 else processLoop nfj nfi lp index info0
        match res with
        | some (some i) => pushPinfer i; break
        | some none => break
        | none => pure ()
    if x.isConst || y.isConst then
      let xc := x.isConst
      let nfc := if xc then nfi else nfj
      let nfnc := if xc then nfj else nfi
      let nc := nfnc.nf[index]!
      match ← explainNonEmpty nc with
      | none =>
        let eq ← rw (Node.eqNode nc (emptyOf nc))
        if eq.isConst then
          let p := Node.mkPurifySkolem nc
          note (.skolem p)
          let pEq := Node.eqNode p (emptyOf nc)
          let conc := Node.mkNode .AND #[Node.eqNode p nc, if eq != Node.mkTrue then Node.notNode pEq else pEq]
          pushPinfer (info.upd fun ii => { ii with id := "STRINGS_INFER_EMP", conc := conc })
        else
          pushPinfer (info.upd fun ii => { ii with id := "STRINGS_LEN_SPLIT_EMP", conc := Node.mkNode .OR #[eq, Node.notNode eq] })
        break
      | some expNonEmpty =>
        let (nextConstStr, ncIndex) := nfnc.collectConstantStringAt (index + 1)
        if let some ncs := nextConstStr then
          let (stra, cIndex) := nfc.collectConstantStringAt index
          let stra ← rw (stra.getD (emptyOf nc))
          let strb ← rw ncs
          let p := sufficientNonEmptyOverlap stra strb isRev
          if p > 1 then
            let ant := NormalForm.explainPrefixEq nfc nfnc cIndex ncIndex #[]
            let xcv := Node.mkNode .STRING_CONCAT (if isRev then #[strb, nc] else #[nc, strb])
            let _ := xcv
            let (conc, sk) ← concatCPropConclusion nc strb stra isRev
            pushPinfer (info.upd fun ii => { ii with id := "STRINGS_SSPLIT_CST_PROP", conc := conc, exp := ant.push expNonEmpty, skolems := #[(sk, .split)], idRev := isRev })
            break
        let (conc, sk) ← concatCSplitConclusion nc nfc.nf[index]! isRev
        let ant := NormalForm.explainPrefixEq nfi nfj index index #[]
        pushPinfer (info.upd fun ii => { ii with id := "STRINGS_SSPLIT_CST", conc := conc, exp := ant.push expNonEmpty, skolems := #[(sk, .split)], idRev := isRev })
        break
    -- two non-constants of different lengths
    let mut lentTest : Option Nat := none
    let mut lenConstraint : Option Node := none
    let mut noExplain : Array Node := #[]
    for e in [0, 1] do
      let (lt1, lt2) := if e == 0 then (xLen, yLen) else (yLen, xLen)
      let entLit ← rw (Node.mkNode .GT #[lt1, lt2])
      -- the arithmetic entailment (`entailmentCheck`), by the rewriter
      if entLit == Node.mkTrue then
        lentTest := some e
        lenConstraint := some entLit
        noExplain := noExplain.push entLit
        break
    let mut lcVec : Array Node := match lenConstraint with
      | none => #[Node.notNode (Node.eqNode xLen yLen)]
      | some l => flattenAnd l #[]
    let ant := NormalForm.explainPrefixEq nfi nfj index index #[]
    for t in [x, y] do
      match ← explainNonEmpty t with
      | some tnz => lcVec := lcVec.push tnz
      | none =>
        let tnz := Node.notNode (Node.eqNode x (emptyOf x))
        lcVec := lcVec.push tnz
        noExplain := noExplain.push tnz
    let (id, conc, sk) ← match lentTest with
      | none => do
        let (c, k) ← concatSplitConclusion x y isRev false
        pure ("STRINGS_SSPLIT_VAR", c, k)
      | some 0 => do
        let (c, k) ← concatSplitConclusion x y isRev true
        pure ("STRINGS_SSPLIT_VAR_PROP", c, k)
      | some _ => do
        let (c, k) ← concatSplitConclusion y x isRev true
        pure ("STRINGS_SSPLIT_VAR_PROP", c, k)
    let _ := sk
    pushPinfer (info.upd fun ii => { ii with id := id, conc := conc, exp := ant.push (mkAndU lcVec), noExplain := noExplain, idRev := isRev })
    break
  return (false, nfi, nfj, index)

/-- `isNormalFormPair`. -/
def isNormalFormPair (n1 n2 : Node) : EEM Bool := do
  let (n1, n2) := if ← nodeLt n2 n1 then (n2, n1) else (n1, n2)
  return (((← st).nfPairs.get? ⟨n1⟩).getD #[]).contains n2

/-- `addNormalFormPair`. -/
def addNormalFormPair (n1 n2 : Node) : EEM Unit := do
  if ← isNormalFormPair n1 n2 then return
  let (n1, n2) := if ← nodeLt n2 n1 then (n2, n1) else (n1, n2)
  let v := (((← st).nfPairs.get? ⟨n1⟩).getD #[]).push n2
  modifyStrings fun s => s.setNfPairs n1 v

/-- `processNEqc`: the normal forms of a class, unified pairwise. -/
def processNEqc (eqc : Node) (nfs : Array NormalForm) : EEM (Array NormalForm) := do
  if nfs.size <= 1 then return nfs
  let mut nfs := nfs
  let c ← getConstantEqc eqc
  let mut nfCache : Array (Node × Nat) := #[]
  let mut nfIndices : Array Nat := #[]
  let mut hasConstIndex := false
  for i in [0:nfs.size] do
    let nfi := nfs[i]!
    let ni ← mkNConcat nfi.nf nfi.base
    if nfCache.any (·.1 == ni) then continue
    if let some c := c then
      if !canConstantContainList c nfi.nf then
        let (_, exp) ← explainConstantEqc nfi.base eqc nfi.exp
        let _ ← sendInference exp Node.mkFalse "STRINGS_N_NCTN"
        return nfs
    nfCache := nfCache.push (ni, i)
    if ni.isConst then
      hasConstIndex := true
      nfIndices := #[i] ++ nfIndices
    else nfIndices := nfIndices.push i
  let nnfs := nfIndices.size
  for i in [0 : nnfs - 1] do
    for j in [i + 1 : nnfs] do
      let ii := nfIndices[i]!
      let jj := nfIndices[j]!
      if ← isNormalFormPair nfs[ii]!.base nfs[jj]!.base then continue
      -- the reverse direction first
      let (ret, ri, rj, rindex) ← processSimpleNEq nfs[ii]!.reverse nfs[jj]!.reverse 0 true 0
      nfs := (nfs.set! ii ri.reverse).set! jj rj.reverse
      if ret then break
      if ← hasProcessed then break
      let (ret, fi, fj, _) ← processSimpleNEq nfs[ii]! nfs[jj]! 0 false rindex
      nfs := (nfs.set! ii fi).set! jj fj
      if ret then break
      if ← hasProcessed then break
    if hasConstIndex || (← hasProcessed) then break
  if ← inConflict then return nfs
  -- conflicts of normal forms that rewrite to disequal terms
  for (ni, i) in nfCache do
    for (nj, j) in nfCache do
      if !(← nodeLt ni nj) then continue
      if (← rw (Node.eqNode ni nj)) == Node.mkFalse then
        let exp := nfs[i]!.exp ++ nfs[j]!.exp
        let exp := exp.push (Node.eqNode nfs[i]!.base nfs[j]!.base)
        let _ ← sendInference exp Node.mkFalse "STRINGS_N_EQ_CONF"
        return nfs
    if ← hasProcessed then break
  return nfs

/-- `normalizeEquivalenceClass`. -/
def normalizeEquivalenceClass (eqc : Node) : EEM Unit := do
  if ← areEq eqc (emptyOf eqc) then
    modifyChk fun c => { c with normalForms := c.normalForms.insert ⟨eqc⟩ (NormalForm.init (emptyOf eqc)) }
    return
  let (nfs, idx) ← getNormalForms eqc
  if ← hasProcessed then return
  let nfs ← processNEqc eqc nfs
  if (← hasProcessed) || !(← chk).pinfers.isEmpty then return
  let i := (idx.get? ⟨eqc⟩).getD 0
  modifyChk fun c => { c with normalForms := c.normalForms.insert ⟨eqc⟩ nfs[i]! }

/-- `checkNormalFormsEqProp`: the normal forms of the classes; two classes of
the same normal form are equal (`STRINGS_NORMAL_FORM`). -/
def checkNormalFormsEqProp : EEM Unit := do
  modifyChk fun c => { c with pinfers := #[], modelUnsound := false, normalForms := {} }
  let mut nfToEqc : Std.HashMap Key Node := {}
  for eqc in (← chk).stringsEqc do
    normalizeEquivalenceClass eqc
    if ← hasProcessed then return
    if !(← chk).pinfers.isEmpty then return
    let nfe ← normalForm eqc
    let nfTerm ← mkNConcat nfe.nf nfe.base
    match nfToEqc.get? ⟨nfTerm⟩ with
    | some e =>
      let nfeEq ← normalForm e
      let nfExp := if nfeEq.exp.isEmpty then nfe.exp else nfe.exp.push (mkAndU nfeEq.exp)
      let _ ← sendInference nfExp (Node.eqNode nfe.base nfeEq.base) "STRINGS_NORMAL_FORM"
      if ← hasProcessed then return
    | none => nfToEqc := nfToEqc.insert ⟨nfTerm⟩ eqc

/-- The order of the core solver's inferences (`InferenceId`). -/
def inferRank (id : String) : Nat :=
  match id with
  | "STRINGS_INFER_EMP" => 0
  | "STRINGS_SSPLIT_CST_PROP" => 1
  | "STRINGS_SSPLIT_VAR_PROP" => 2
  | "STRINGS_LEN_SPLIT" => 3
  | "STRINGS_LEN_SPLIT_EMP" => 4
  | "STRINGS_SSPLIT_CST" => 5
  | "STRINGS_SSPLIT_VAR" => 6
  | "STRINGS_FLOOP" => 7
  | _ => 8

/-- `checkNormalFormsEq`: the best possible inference (`pickInferInfo`), as a
lemma. -/
def checkNormalFormsEq : EEM Unit := do
  let ps := (← chk).pinfers
  if !ps.isEmpty then
    let mut use := 0
    for i in [1:ps.size] do
      let a := ps[i]!
      let b := ps[use]!
      if inferRank a.infer.id < inferRank b.infer.id ||
          (inferRank a.infer.id == inferRank b.infer.id && a.index > b.index) then use := i
    sendInferenceInfo ps[use]!.infer true
    return
  if (← chk).modelUnsound then
    modifyStrings fun s => { s with incomplete := true }
    modifyChk fun c => { c with modelUnsound := false }

/-- `processSimpleDeq`: the normal forms of disequal terms of equal length,
from `index`; whether the disequality is satisfied (or an inference made). -/
def processSimpleDeq (nfi nfj : Array Node) (ni nj : Node) (index : Nat) (isRev : Bool) :
    EEM (Bool × Array Node × Array Node × Nat) := do
  let mut nfi := nfi
  let mut nfj := nfj
  let mut index := index
  let nfni ← normalForm ni
  let nfnj ← normalForm nj
  while index < nfi.size || index < nfj.size do
    if index >= nfi.size || index >= nfj.size then
      let (niLen, ant) ← getLengthExp ni #[] nfni.base false
      let (njLen, ant) ← getLengthExp nj ant nfnj.base false
      let ant := (ant.push (Node.eqNode niLen njLen)) ++ nfni.exp ++ nfnj.exp
      let nfk := if index >= nfi.size then nfj else nfi
      let cc := (nfk.extract index nfk.size).map fun x => Node.eqNode x (emptyOf x)
      let _ ← sendInference ant (mkAndN cc) "STRINGS_DEQ_NORM_EMP" isRev true
      return (true, nfi, nfj, index)
    let x := nfi[index]!
    let y := nfj[index]!
    if ← areEq x y then
      index := index + 1
      continue
    if !x.isConst || !y.isConst then
      let (xLen, lenExp) ← getLength x #[]
      let (yLen, _) ← getLength y lenExp
      if (← areEq xLen yLen) && (← areDiseq x y) then return (true, nfi, nfj, index)
      return (false, nfi, nfj, index)
    let xw := (word? x).getD []
    let yw := (word? y).getD []
    let shortLen := min xw.length yw.length
    if !wordNcmp xw yw shortLen isRev then return (true, nfi, nfj, index)
    let nl := if xw.length < yw.length then yw else xw
    let rem := if isRev then mkWord (nl.take (nl.length - shortLen)) else mkWord (nl.drop shortLen)
    if xw.length < yw.length then
      nfj := ((nfj.extract 0 (index + 1)).set! index nfi[index]!) ++ #[rem] ++ nfj.extract (index + 1) nfj.size
    else
      nfi := ((nfi.extract 0 (index + 1)).set! index nfj[index]!) ++ #[rem] ++ nfi.extract (index + 1) nfi.size
    index := index + 1
  return (false, nfi, nfj, index)

/-- `processDeqExtensionality`, for sequences (`getExtensionalityConclusion`). -/
def processDeqExtensionality (n1 n2 : Node) : EEM Unit := do
  let (n1, n2) := if ← nodeLt n1 n2 then (n1, n2) else (n2, n1)
  let eq := Node.eqNode n1 n2
  if (← st).extDeq.contains ⟨eq⟩ then return
  modifyStrings fun s => { s with extDeq := s.extDeq.insert ⟨eq⟩ }
  let k := Node.skolem .STRINGS_DEQ_DIFF #[n1, n2]
  note (.skolem k)
  let deq := Node.notNode eq
  let _ ← sendInference #[deq] (extensionalityConclusion n1 n2 k) "STRINGS_DEQ_EXTENSIONALITY" false true #[deq]

/-- `processDeq`: the disequality of the classes `ni` and `nj`, of equal
lengths. -/
def processDeq (ni nj : Node) : EEM Unit := do
  let nfni ← normalForm ni
  let nfnj ← normalForm nj
  -- `str.unit` comes with sequences: a disequality of normal forms of one
  -- component is satisfied
  if nfni.nf.size <= 1 && nfnj.nf.size <= 1 then return
  for (eqcN, other) in [(ni, nfnj.nf), (nj, nfni.nf)] do
    if let some c ← getConstantEqc eqcN then
      if !canConstantContainList c other then return
  -- `processReverseDeq`
  let (ret, _, _, _) ← processSimpleDeq nfni.nf.reverse nfnj.nf.reverse ni nj 0 true
  if ret then return
  let mut nfi := nfni.nf
  let mut nfj := nfnj.nf
  let mut index := 0
  while index < nfi.size || index < nfj.size do
    let (ret, nfi', nfj', index') ← processSimpleDeq nfi nfj ni nj index false
    if ret then return
    nfi := nfi'
    nfj := nfj'
    index := index'
    if index >= nfi.size || index >= nfj.size then return
    let x := nfi[index]!
    let y := nfj[index]!
    if ← areEq x y then
      index := index + 1
      continue
    let (xLen, lenExp) ← getLength x #[]
    let (yLen, _) ← getLength y lenExp
    if ← areDiseq xLen yLen then
      if x.isConst || y.isConst then
        let ck := if x.isConst then x else y
        let nck := if x.isConst then y else x
        let nckLen := if x.isConst then yLen else xLen
        match ← explainNonEmpty nck with
        | none =>
          let _ ← sendSplit nck (emptyOf nck) "STRINGS_DEQ_DISL_EMP_SPLIT"
          return
        | some _ =>
          let ckw := (word? ck).getD []
          let firstChar := if ckw.length == 1 then ck else mkWord (ckw.take 1)
          if ← areEq nckLen (intConst 1) then
            if ← areDiseq firstChar nck then return
            else if !(← areEq firstChar nck) then
              if ← sendSplit firstChar nck "STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT" false then return
          else
            let (conc, sk1, sk2) ← decomposeConclusion nck (intConst 1) false
            let antecLen := #[Node.mkNode .GEQ #[nckLen, intConst 1]]
            let _ ← sendInference antecLen conc "STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT" false true antecLen
            let _ := (sk1, sk2)
            return
      else
        for r in [0, 1] do
          let ux := if r == 0 then x else y
          let uy := if r == 0 then y else x
          let uxLen := mkLen ux
          let uyLen := mkLen uy
          let (conc, _, _) ← decomposeConclusion ux uyLen false
          let lenConstraint := Node.mkNode .GEQ #[uxLen, uyLen]
          if (← rw lenConstraint) == Node.mkFalse then continue
          let _ ← sendInference #[lenConstraint] conc "STRINGS_DEQ_DISL_STRINGS_SPLIT" false true #[lenConstraint]
        return
    else if ← areEq xLen yLen then
      if ← sendSplit x y "STRINGS_DEQ_STRINGS_EQ" false then return
    else
      if ← sendSplit xLen yLen "STRINGS_DEQ_LENS_EQ" then return
    -- a split that rewrites to a constant: the next component
    index := index + 1

/-- `checkNormalFormsDeq`: the disequalities of strings, by length, then by
their normal forms. -/
def checkNormalFormsDeq : EEM Unit := do
  let deqs := (← st).disequalities
  let mut processed : Array (Node × Node) := #[]
  let mut rlvDeq : Array Node := #[]
  for eq in deqs do
    let .app (.kind .EQUAL) #[a, b] := eq | continue
    let n0 ← rep a
    let n1 ← rep b
    if processed.contains (n0, n1) then continue
    processed := processed.push (n0, n1)
    let (l0, _) ← getLength n0 #[] false
    let (l1, _) ← getLength n1 #[] false
    if ← areEq l0 l1 then rlvDeq := rlvDeq.push eq
    else if !(← areDiseq l0 l1) then
      let _ ← sendSplit l0 l1 "STRINGS_DEQ_LENGTH_SP"
  modifyChk fun c => { c with rlvDeq }
  if ← hasProcessed then return
  for eq in rlvDeq do
    let .app (.kind .EQUAL) #[a, b] := eq | continue
    if let some (.sequence _) := a.typeHint then
      processDeqExtensionality a b
      continue
    processDeq (← rep a) (← rep b)
    if ← hasProcessed then return

/-- `checkLengthsEqc`: the length of a class is that of its normal form
(`STRINGS_LEN_NORM`). -/
def checkLengthsEqc : EEM Unit := do
  for eqc in (← chk).stringsEqc do
    let nfi ← normalForm eqc
    let some ei := (← st).getEqcInfo? eqc | continue
    let some llt := ei.lengthTerm | continue
    if ei.normalizedLength.isSome then continue
    let nf ← mkNConcat nfi.nf nfi.base
    let .app (.kind .STRING_LENGTH) #[lltArg] := llt | continue
    let ant := nfi.exp.push (Node.eqNode lltArg nfi.base)
    let lc := mkLen nf
    let lcr ← rw lc
    if !(← areEq llt lcr) then
      let eq := Node.eqNode llt lc
      modifyStrings fun s => s.setEqcInfo eqc { ei with normalizedLength := some eq }
      let _ ← sendInference ant eq "STRINGS_LEN_NORM" false true

end Telos.Solver.Strings
