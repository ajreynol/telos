import Telos.Core.Sexp

/-! Text shared by the SMT-LIB reader and theory trace replay. -/

namespace Telos.Frontend

open Logos

/-- `s` as text, as `Sexp.serialize` writes it, in linear time: `serialize`
copies the text of a term into that of its parent, which is quadratic in the
depth of nested `let`s. -/
partial def sexpText (s : Sexp) : String := go "" s
where
  go (out : String) : Sexp → String
    | .atom a => out ++ a
    | .expr [] => out ++ "()"
    | .expr (s :: ss) => (ss.foldl (fun out s => go (out.push ' ') s) (go (out.push '(') s)).push ')'

end Telos.Frontend
