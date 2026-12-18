import Cpc.Logos
import Telos.Core.Node.SmtTypeFast
import Telos.Core.Theory.Strings.ConcatEq

/-!
# The length of a string or sequence concatenation

`str-len-concat-rec` takes `(str.len (str.++ a b c …))` to
`(+ (str.len a) (str.len (str.++ b c …)))`. The RARE matcher binds its list
variable to a list term, so it is not a template rule (`TRule`), and the step is
its own static procedure, `StaticProc.lenConcat` (`Telos/Core/Step/Static.lean`).
-/

open Eo
open Smtm

namespace Telos.LenConcat

/-- `(str.++ b cs…)`, or `b` alone. -/
def concatOf (b : Node) (cs : List Node) : Node :=
  if cs.isEmpty then b else .app (.kind .STRING_CONCAT) ⟨b :: cs⟩

def lenNode (a : Node) : Node := .app (.kind .STRING_LENGTH) #[a]

/-- `(str.len (str.++ a b cs…))`. -/
def lhs (a b : Node) (cs : List Node) : Node := lenNode (.app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩)

/-- `(+ (str.len a) (str.len (str.++ b cs…)))`. -/
def rhs (a b : Node) (cs : List Node) : Node :=
  .app (.kind .ADD) #[lenNode a, lenNode (concatOf b cs)]

/-- The components have the same simple sequence type. -/
def check (a b : Node) (cs : List Node) : Bool :=
  match a.smtTypeF with
  | .Seq E => simpleTy (.Seq E) && (b :: cs).all (fun c => c.smtTypeF == .Seq E)
  | _ => false

/-- Check the actual empty sequence so datatype elements are supported too. -/
def checkTyped (a b : Node) (cs : List Node) : Bool :=
  match a.smtTypeF with
  | .Seq e =>
    (ConcatEq.nilOf (.Seq e)).any (fun t => t.smtTypeF == .Seq e) &&
      (b :: cs).all (fun t => t.smtTypeF == .Seq e)
  | _ => false

/-- The side condition of a step from `n` to `m`. -/
def Ok (a b : Node) (cs : List Node) (n m : Node) : Prop :=
  n = lhs a b cs ∧ m = rhs a b cs ∧ checkTyped a b cs = true

/-- The list variable's term, including the empty sequence of its type. -/
def tail (cs : List Node) (T : SmtType := .Seq .Char) : Term :=
  eoRightAssocNil UserOp.str_concat (typedNilOfType .str_concat T) (cs.map Node.toEo)

/-- The rewrite step, with the tail ending in the concatenation's typed nil. -/
def cmds (a b : Node) (cs : List Node) : CCmdList :=
  .cons (.step .str_len_concat_rec (.cons a.toEo (.cons b.toEo (.cons (tail cs a.smtTypeF) .nil))) .nil) .nil

end Telos.LenConcat
