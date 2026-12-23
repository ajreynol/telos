/-!
# Updates of large records in place

The states of the solvers are records with up to 90 fields. Lean updates one in
place (`{ s with x := v }`) if nothing else refers to it, but only when the
compiler sees that the old record ends where the new one is made. It does not if
a field was read before a branch and the update comes after it, as in

    if s.done then .. else modify fun s => { s with x := v }

The code then takes the record apart before the branch: it raises the reference
count of every field, frees the record, and makes a new one. The same holds for a
branch inside of the update (`{ s with x := if .. then .. else .. }`).

With `inPlace`, the update is a function of its own, which receives the record
whole. (`~90` counts are not worth a thought in code that runs rarely.)

Two more rules for updates in place:
- the fields of `{ s with .. }` are computed in the order of the structure, not
  as written: what an update reads of a field that it changes must be read
  before, in a `let`, or the whole array or table is copied;
- `xs.modify i fun e => { e with .. }` makes a new element; pass a `@[noinline]`
  function instead.
-/

namespace Telos

/-- `f s`, with `f` compiled as a function of its own. -/
@[noinline, nospecialize] def inPlace (f : σ → σ) (s : σ) : σ := f s

/-- `modify f`, with `f` compiled as a function of its own (`inPlace`). -/
@[always_inline, inline] def modifyInPlace [MonadState σ m] (f : σ → σ) : m PUnit :=
  modify (inPlace f)

end Telos
