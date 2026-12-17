import Telos.Core.Theory.Quantifiers.Rewrite

/-! Node checks for renaming and scoped quantifier lemmas. -/

namespace Telos.QuantLemma

open Node QuantFreeVars

def bindings (vs ts : List Node) : QuantSubstitute.Bindings :=
  (vs.zip ts).map fun (v, t) => (binderKey v, t)

def validVars (vs : List Node) : Bool :=
  vs.all (fun v => isBoundVar v && v.smtTypeF != .None) &&
    QuantRewrite.distinctBinders (vs.map binderKey) {}

/-- Neither the old nor the new names may occur free. Other variables
can be free when a quantifier is pulled out of an enclosing body. -/
def alpha? (n : Node) (vs ts : List Node) : Option Node :=
  if validVars vs && validVars ts && vs.map QuantRewrite.boundSort == ts.map QuantRewrite.boundSort &&
      noFree (QuantRewrite.binderSet (vs ++ ts)) n then
    QuantSubstitute.runMany (bindings vs ts) n true
  else none

def instTypes : List Node → List Node → Bool
  | [], [] => true
  | .boundVar _ T :: vs, t :: ts =>
    t.smtTypeF != .None && varTy T == some t.smtTypeF && instTypes vs ts
  | _, _ => false

/-- The solver substitutes in trigger annotations too. CPC sees only the
binders and bodies, so compare those if the resulting nodes differ. -/
def substOk (vs ts : List Node) (body F : Node) : Bool :=
  (QuantSubstitute.runMany (bindings vs ts) body).any (QuantRewrite.sameModuloPatterns F)

def instantiateOk (q : Node) (ts : List Node) (F : Node) : Bool :=
  match q with
  | .app (.kind .FORALL) cs =>
    match QuantSubstitute.binderParts cs.toList with
    | some (vs, body, rest) =>
      rest.length ≤ 1 && q.smtTypeF == .Bool && F.smtTypeF == .Bool && closed q &&
        instTypes vs.toList ts && ts.all (check {}) &&
        substOk vs.toList ts body F
    | none => false
  | _ => false

def skolemAt (q : Node) (i : Nat) : Node :=
  .skolem .QUANTIFIERS_SKOLEMIZE #[q, .const (.integer i)]

def skolems (q : Node) (start count : Nat) : List Node :=
  (List.range' start count).map (skolemAt q)

def skolemizeOk (q F : Node) : Bool :=
  match q with
  | .app (.kind .FORALL) cs =>
    match QuantSubstitute.binderParts cs.toList with
    | some (vs, body, rest) =>
      let ts := skolems q 0 vs.size
      rest.length ≤ 1 && (notNode q).smtTypeF == .Bool && F.smtTypeF == .Bool &&
        closed q && vs.toList.all isBoundVar &&
        QuantRewrite.distinctBinders (vs.toList.map binderKey) {} &&
        substOk vs.toList ts (notNode body) F
    | none => false
  | _ => false

end Telos.QuantLemma
