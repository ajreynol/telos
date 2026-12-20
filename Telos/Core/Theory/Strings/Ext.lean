import Telos.Core.Node.CheckedType
import Telos.Core.Theory.Quantifiers.FreeVars

/-!
# String extensionality

The lemma of CPC's `string_ext`, built on nodes: from `(not (= s t))`,
`(or (not (= (str.len s) (str.len t))) (and D (<= 0 k) (< k (str.len s))))` for
`k` the skolem `(@strings_deq_diff s t)` and `D` the disequality of the
characters of `s` and `t` at `k`, `(not (= (str.substr s k 1) (str.substr t k
1)))`, or for sequences of other elements of their elements,
`(not (= (seq.nth s k) (seq.nth t k)))`.

A static step proves it (`StaticProc.stringExt`): the side conditions below are
decided on the nodes, and Logos's checker does not run;
`verification/TelosProofs/Core/Theory/Strings/Ext.lean` proves that the CPC
commands the step stands for are accepted.
-/

namespace Telos.StringsExt

open Node

def len (s : Node) : Node := mkNode .STRING_LENGTH #[s]

/-- `(@strings_deq_diff s t)`. -/
def diff (s t : Node) : Node := .skolem .STRINGS_DEQ_DIFF #[s, t]

/-- The element of `x` at `k`: a substring of length one for strings (`str`),
`seq.nth` for other sequences. -/
def at_ (str : Bool) (x k : Node) : Node :=
  if str then mkNode .STRING_SUBSTR #[x, k, .const (.integer 1)] else mkNode .SEQ_NTH #[x, k]

def hyp (s t : Node) : Node := notNode (eqNode s t)

def conc (str : Bool) (s t : Node) : Node :=
  let k := diff s t
  mkNode .OR #[notNode (eqNode (len s) (len t)),
    mkNode .AND #[notNode (eqNode (at_ str s k) (at_ str t k)), mkNode .LEQ #[.const (.integer 0), k],
      mkNode .LT #[k, len s]]]

def lemma (str : Bool) (s t : Node) : Node := mkNode .IMPLIES #[hyp s t, conc str s t]

/-- The checked sort of a word, including the element sort used by
the empty sequence at the end of a concatenation. -/
def seqSort? (x : Node) : Option TypeNode :=
  match x.checkedType with
  | some .string => some .string
  | some t@(.sequence _) => if t.valid then some t else none
  | _ => none

def elemOk (str : Bool) (s : Node) : Bool :=
  (seqSort? s).any fun t => (t == .string) == str

/-- What the proof of `lemma` needs of its terms. -/
def ok (str : Bool) (s t : Node) : Bool :=
  (hyp s t).checkedBool && (conc str s t).checkedBool &&
    t.checkedType.isSome && elemOk str s && QuantFreeVars.closed (hyp s t)

end Telos.StringsExt
