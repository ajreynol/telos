import Telos.Core.Theory.Strings.ConcatEq
import Telos.Core.Theory.Strings.Ext
import Telos.Core.Theory.Strings.ReSigma

/-! The length split for strings and sequences, injectivity of character
codes and the eager reductions, shared by the strings solver, the strings
preprocessing and their static certificates. -/

namespace Telos.StringsLemma

open Node

def lengthPos (s e : Node) : Node :=
  let l := StringsExt.len s
  let z := Node.const (.integer 0)
  orNode (andNode (eqNode l z) (eqNode s e)) (mkNode .GT #[l, z])

def emptyOk (s e : Node) : Bool := ConcatEq.nilFor s == some e

def code (s : Node) : Node := mkNode .STRING_TO_CODE #[s]

def codeInj (s t : Node) : Node :=
  mkNode .OR #[eqNode (code s) (.const (.integer (-1))), notNode (eqNode (code s) (code t)), eqNode s t]

/-- One more than the largest code point (CPC's `$str_alpha_card`). -/
def alphaCard : Int := 196608

/-- The eager reduction of `t`, CPC's `string_eager_reduction`: the code of the
character of `(str.from_code n)` (`TheoryStrings::ppRewrite`), and the range of
a code, the bounds of an index and of the integer of a string, and the length of
a member of a regular expression of a fixed length (`utils::eagerReduce`). -/
def eager (t : Node) : Option Node :=
  let negOne := Node.const (.integer (-1))
  match t with
  | .app (.kind .STRING_FROM_CODE) ⟨[n]⟩ =>
    let k := mkPurifySkolem t
    some (mkNode .ITE #[andNode (mkNode .LEQ #[.const (.integer 0), n]) (mkNode .LT #[n, .const (.integer alphaCard)]),
      eqNode n (code k), eqNode k (.const (.string []))])
  | .app (.kind .STRING_TO_CODE) ⟨[s]⟩ =>
    some (mkNode .ITE #[eqNode (StringsExt.len s) (.const (.integer 1)),
      andNode (mkNode .GEQ #[t, .const (.integer 0)]) (mkNode .LT #[t, .const (.integer alphaCard)]),
      eqNode t negOne])
  | .app (.kind .STRING_INDEXOF) ⟨[x, _, n]⟩ | .app (.kind .STRING_INDEXOF_RE) ⟨[x, _, n]⟩ =>
    some (andNode (orNode (eqNode t negOne) (mkNode .GEQ #[t, n])) (mkNode .LEQ #[t, StringsExt.len x]))
  | .app (.kind .STRING_STOI) ⟨[_]⟩ => some (mkNode .GEQ #[t, negOne])
  | .app (.kind .STRING_IN_REGEXP) ⟨[s, r]⟩ =>
    (ReSigma.fixedLength? r).map fun (k : Nat) =>
      mkNode .IMPLIES #[t, eqNode (StringsExt.len s) (.const (.integer k))]
  | _ => none

/-- The premise of `string_length_non_empty`: `(not (= s t))`. -/
def nonEmptyHyp (s t : Node) : Node := notNode (eqNode s t)

/-- The conclusion of `string_length_non_empty`: `(not (= (str.len s) 0))`. -/
def nonEmpty (s : Node) : Node := notNode (eqNode (StringsExt.len s) (.const (.integer 0)))

/-- What `string_length_non_empty` asks: `t` is the empty word, the premise and
the conclusion are well typed, and the premise is closed. -/
def nonEmptyOk (s t : Node) : Bool :=
  (match t with
    | .const (.string []) | .const (.emptySeq _) => true
    | _ => false) &&
  (nonEmptyHyp s t).checkedBool && (nonEmpty s).checkedBool &&
  QuantFreeVars.closed (nonEmptyHyp s t)

end Telos.StringsLemma
