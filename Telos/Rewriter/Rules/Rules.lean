import Std.Data.HashMap
import Telos.Rewriter.Rules.Generated
import Telos.Rewriter.Rules.Match

/-!
# The rule database

Lookup of the generated rules by their Eunoia name, for the theory strategies.
-/

namespace Telos

/-- The generated rules, by Eunoia name. -/
def ruleTable : Std.HashMap String RuleSpec :=
  generatedRules.foldl (init := {}) fun m r => if m.contains r.name then m else m.insert r.name r

/-- The generated rule with this Eunoia name. -/
def findRule? (name : String) : Option RuleSpec :=
  ruleTable.get? name

/-- Rewriting during solving uses the node matcher, including for premises. -/
def rewriteByNodes (name : String) (n : Node) (prove : Option PremiseProver := none) : Option (Rw n) :=
  (findRule? name).bind (·.applyNodes n prove)

end Telos
