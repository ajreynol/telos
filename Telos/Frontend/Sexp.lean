import Telos.Core.Sexp

/-! Text shared by the SMT-LIB reader and theory trace replay. -/

namespace Telos.Frontend

/-- Print in linear time by appending to a single string across nested lists. -/
def sexpText (s : Sexp) : String := go "" s
where
  go (out : String) : Sexp → String
    | .atom a => out ++ a
    | .expr [] => out ++ "()"
    | .expr (s :: ss) =>
      (ss.attach.foldl (fun out ⟨s, _⟩ => go (out.push ' ') s) (go (out.push '(') s)).push ')'

end Telos.Frontend
