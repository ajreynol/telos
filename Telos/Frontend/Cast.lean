import Telos.Core.Node.CheckedType

/-!
# Mixed arithmetic

SMT-LIB's implicit casts, for one application: `Elab.mkApp` makes them as it
builds a term, when the types of its arguments are known.

An integer is cast with `to_real` as an argument of `/`, next to a real argument of
an arithmetic operation, a comparison or an equality, and as a branch of an `ite`
whose other branch is a real. `to_real` of a real is dropped. cvc5's parser does so
for equalities (`Smt2State::applyParseOp`), and leaves the arithmetic operators as
they are, which its types allow and CPC's do not. Where a declared function or an
array takes a real, telos casts an integer too, which cvc5 refuses.

The casts are not part of the theorems, which are about the terms with them
(`TRUSTED.md`).
-/

namespace Telos.Frontend

variable {m : Type → Type} [Monad m]

/-- `n`, cast to a real if it is an integer: a constant becomes the rational.
`intern` shares the nodes built. -/
@[inline] def toReal (intern : Node → m Node) (n : Node) : m Node :=
  if n.checkedType != some .integer then pure n else
  match n with
  | .const (.integer i) => intern (.const (.rational i))
  | n => intern (.app (.kind .TO_REAL) #[n])

/-- The sorts of the arguments of a function. -/
def argSorts : TypeNode → List TypeNode
  | .function a r => a :: argSorts r
  | _ => []

/-- The arguments `cs`, cast where the sort in `Ts` is `Real`. -/
def castArgs (intern : Node → m Node) (Ts : List TypeNode) (cs : Array Node) : m (Array Node) :=
  cs.zipIdx.mapM fun (c, i) => if Ts[i]? == some .real then toReal intern c else pure c

/-- The application of `op` to `cs`, with the casts of mixed arithmetic. -/
@[specialize] def castApp (intern : Node → m Node) (op : Op) (cs : Array Node) : m Node := do
  let isR (c : Node) : Bool := c.checkedType == some .real
  let isI (c : Node) : Bool := c.checkedType == some .integer
  match op with
  | .kind k => match k with
    | .TO_REAL => if h : cs.size = 1 then if isR cs[0] then return cs[0]
    | .DIVISION => if cs.any isI then return ← intern (.app op (← cs.mapM (toReal intern)))
    | .ADD | .SUB | .MULT | .LT | .LEQ | .GT | .GEQ | .EQUAL | .DISTINCT =>
      if cs.any isI && cs.any isR then return ← intern (.app op (← cs.mapM (toReal intern)))
    | .ITE => if let #[c, t, e] := cs then
        if (isR t && isI e) || (isI t && isR e) then
          return ← intern (.app op #[c, ← toReal intern t, ← toReal intern e])
    | .SELECT | .STORE => if h : 0 < cs.size then if cs.any isI then
        if let some (.array i e) := cs[0].checkedType then
          return ← intern (.app op (← castArgs intern [.array i e, i, e] cs))
    | _ => pure ()
  | .node .APPLY_UF f => if cs.any isI then
      if let some T := f.checkedType then return ← intern (.app op (← castArgs intern (argSorts T) cs))
  | _ => pure ()
  intern (.app op cs)

end Telos.Frontend
