import Telos.Solver.Util.DenseMap
import Telos.Core.RatFast

/-!
# The sparse matrix and the tableau

cvc5's `Matrix<Rational>` (`src/theory/arith/linear/matrix.h`) and `Tableau`
(`tableau.{h,cpp}`). The entries are in one array, each in two doubly linked
lists, its row's and its column's. A new entry goes at the head of both lists,
and a freed entry is reused first in, first out, so the order in which rows and
columns are traversed, which decides the simplex's choices, is cvc5's.

A row of the tableau, with basic variable `x`, is `Σ aᵢ·xᵢ - x = 0` (`addRow`
adds `x` with coefficient `-1`).

The coefficient-change callback (`CoefficientChangeCallback`, which the linear
equality module uses to track the signs of rows' entries) is a structure of
functions on the caller's state `σ`.
-/

namespace Telos.Solver.Arith

/-- No entry (`ENTRYID_SENTINEL`). -/
def noEntry : Nat := 0xFFFFFFFF

/-- `MatrixEntry<Rational>`. A blank entry has `row = noEntry`. -/
structure Entry where
  row : Nat := noEntry
  col : Nat := noEntry
  nextRow : Nat := noEntry
  nextCol : Nat := noEntry
  prevRow : Nat := noEntry
  prevCol : Nat := noEntry
  coeff : Rat := 0
  deriving Inhabited, Repr

/-! The updates of an entry are functions of their own, not inlined, so that they
change it in place. Lean compiles `xs.modify i fun e => { e with f := x }` to code
that tests whether the element is shared before it takes the element out of the
array; so it always finds it shared, and allocates a new one. -/

@[noinline] def Entry.setNextRow (x : Nat) (e : Entry) : Entry := { e with nextRow := x }
@[noinline] def Entry.setNextCol (x : Nat) (e : Entry) : Entry := { e with nextCol := x }
@[noinline] def Entry.setPrevRow (x : Nat) (e : Entry) : Entry := { e with prevRow := x }
@[noinline] def Entry.setPrevCol (x : Nat) (e : Entry) : Entry := { e with prevCol := x }
@[noinline] def Entry.setCoeff (x : Rat) (e : Entry) : Entry := { e with coeff := x }
@[noinline] def Entry.clear (e : Entry) : Entry := { e with row := noEntry, col := noEntry }

def Entry.blank (e : Entry) : Bool := e.row == noEntry

/-- `MatrixVector`: the head of a list, and its length. -/
structure Vec where
  head : Nat := noEntry
  size : Nat := 0
  deriving Inhabited, Repr

/-- `CoefficientChangeCallback`, on the caller's state. -/
structure CoeffCallback (σ : Type) where
  /-- The coefficient of `col` in row `row` changed sign. -/
  update : σ → (row col : Nat) → (oldSgn newSgn : Int) → σ
  /-- Row `row` was multiplied by a number of this sign. -/
  multiplyRow : σ → (row : Nat) → (sgn : Int) → σ
  /-- Whether the row's signs are tracked (`canUseRow`). -/
  canUseRow : σ → (row : Nat) → Bool

/-- `NoEffectCCCB`. -/
def CoeffCallback.none : CoeffCallback Unit :=
  ⟨fun s _ _ _ _ => s, fun s _ _ => s, fun _ _ => false⟩

def ratSgn (q : Rat) : Int := if q < 0 then -1 else if q == 0 then 0 else 1

/-- `Matrix<Rational>`, with the `Tableau`'s maps between basic variables and
rows. -/
structure Tableau where
  rows : Array Vec := #[]
  cols : Array Vec := #[]
  entries : Array Entry := #[]
  /-- The freed entries, reused first in, first out (`std::queue`): `freed`
  from `freedHead` on. -/
  freed : Array Nat := #[]
  freedHead : Nat := 0
  /-- `d_mergeBuffer`: for each column, its entry in the buffered row
  (`noEntry` if none), and whether it was used. Flat arrays, indexed by
  column, and the columns loaded, to clear them. -/
  bufEntry : Array Nat := #[]
  bufUsed : Array Bool := #[]
  bufCols : Array Nat := #[]
  rowInMergeBuffer : Nat := noEntry
  entriesInUse : Nat := 0
  /-- The released row indices (`d_pool`, a stack). -/
  pool : Array Nat := #[]
  basic2Row : DenseMap Nat := {}
  row2Basic : DenseMap Nat := {}
  deriving Inhabited

namespace Tableau

@[inline] def entry (m : Tableau) (id : Nat) : Entry := m.entries[id]!

/-- `MatrixEntryVector::newEntry`. -/
private def newEntryId (m : Tableau) : Tableau × Nat :=
  if m.freedHead < m.freed.size then
    let id := m.freed[m.freedHead]!
    -- compact the queue once it is all used
    let m := if m.freedHead + 1 == m.freed.size then { m with freed := #[], freedHead := 0 }
      else { m with freedHead := m.freedHead + 1 }
    (m, id)
  else
    -- (the id first: `m` is then not used after the push, which is in place)
    let id := m.entries.size
    ({ m with entries := m.entries.push {} }, id)

/-! The updates below take the arrays out of the tableau before changing them,
so that they are not shared with it and are changed in place (a shared array is
copied by its first change: the whole of `entries`, for each entry). -/

/-- Insert entry `id` at the head of row `r` (`MatrixVector<_, true>::insert`). -/
private def rowInsert (m : Tableau) (r id : Nat) : Tableau :=
  let entries := m.entries
  let rows := m.rows
  let m := { m with entries := #[], rows := #[] }
  let v := rows[r]!
  let entries := entries.modify id (Entry.setNextRow v.head)
  let entries := if v.head != noEntry then entries.modify v.head (Entry.setPrevRow id) else entries
  { m with entries, rows := rows.set! r { head := id, size := v.size + 1 } }

private def colInsert (m : Tableau) (c id : Nat) : Tableau :=
  let entries := m.entries
  let cols := m.cols
  let m := { m with entries := #[], cols := #[] }
  let v := cols[c]!
  let entries := entries.modify id (Entry.setNextCol v.head)
  let entries := if v.head != noEntry then entries.modify v.head (Entry.setPrevCol id) else entries
  { m with entries, cols := cols.set! c { head := id, size := v.size + 1 } }

private def rowRemove (m : Tableau) (r id : Nat) : Tableau :=
  let entries := m.entries
  let rows := m.rows
  let m := { m with entries := #[], rows := #[] }
  let v := rows[r]!
  let e := entries[id]!
  let head := if v.head == id then e.nextRow else v.head
  let entries := if e.prevRow != noEntry then entries.modify e.prevRow (Entry.setNextRow e.nextRow) else entries
  let entries := if e.nextRow != noEntry then entries.modify e.nextRow (Entry.setPrevRow e.prevRow) else entries
  { m with entries, rows := rows.set! r { head, size := v.size - 1 } }

private def colRemove (m : Tableau) (c id : Nat) : Tableau :=
  let entries := m.entries
  let cols := m.cols
  let m := { m with entries := #[], cols := #[] }
  let v := cols[c]!
  let e := entries[id]!
  let head := if v.head == id then e.nextCol else v.head
  let entries := if e.prevCol != noEntry then entries.modify e.prevCol (Entry.setNextCol e.nextCol) else entries
  let entries := if e.nextCol != noEntry then entries.modify e.nextCol (Entry.setPrevCol e.prevCol) else entries
  { m with entries, cols := cols.set! c { head, size := v.size - 1 } }

/-- `addEntry`: a new entry at the head of its row and of its column. -/
def addEntry (m : Tableau) (row col : Nat) (coeff : Rat) : Tableau :=
  let (m, id) := m.newEntryId
  let entries := m.entries
  let n := m.entriesInUse
  let m := { m with entries := #[] }
  let m := { m with entries := entries.set! id { row, col, coeff }, entriesInUse := n + 1 }
  let m := m.rowInsert row id
  m.colInsert col id

/-- `removeEntry`: unlinked, marked blank (its links are kept, as cvc5's, so
that an iterator on it can go on), and freed. -/
def removeEntry (m : Tableau) (id : Nat) : Tableau :=
  let e := m.entry id
  let m := { m with entriesInUse := m.entriesInUse - 1 }
  let m := m.rowRemove e.row id
  let m := m.colRemove e.col id
  let entries := m.entries
  let freed := m.freed
  let m := { m with entries := #[], freed := #[] }
  { m with entries := entries.modify id Entry.clear,
           freed := freed.push id }

/-- A fold over the entries of row `r`, from its head (`RowIterator`), by
their links. -/
@[inline] def foldRow {β : Type} (m : Tableau) (r : Nat) (init : β) (f : β → Nat → Entry → β) : β := Id.run do
  let mut b := init
  let mut cur := m.rows[r]!.head
  while cur != noEntry do
    let e := m.entries[cur]!
    b := f b cur e
    cur := e.nextRow
  return b

/-- A fold over the entries of column `c`, from its head (`ColIterator`). -/
@[inline] def foldCol {β : Type} (m : Tableau) (c : Nat) (init : β) (f : β → Nat → Entry → β) : β := Id.run do
  let mut b := init
  let mut cur := m.cols[c]!.head
  while cur != noEntry do
    let e := m.entries[cur]!
    b := f b cur e
    cur := e.nextCol
  return b

/-- The entries of a row, from its head (`RowIterator`). -/
def rowEntries (m : Tableau) (r : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur := m.rows[r]!.head
  while cur != noEntry do
    out := out.push cur
    cur := (m.entry cur).nextRow
  return out

/-- The entries of a column, from its head (`ColIterator`). -/
def colEntries (m : Tableau) (c : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur := m.cols[c]!.head
  while cur != noEntry do
    out := out.push cur
    cur := (m.entry cur).nextCol
  return out

def numRows (m : Tableau) : Nat := m.rows.size
def numColumns (m : Tableau) : Nat := m.cols.size
@[inline] def rowLength (m : Tableau) (r : Nat) : Nat := m.rows[r]!.size
@[inline] def colLength (m : Tableau) (c : Nat) : Nat := m.cols[c]!.size

/-- `increaseSize`: a new column. -/
def increaseSize (m : Tableau) : Tableau := { m with cols := m.cols.push {} }

def increaseSizeTo (m : Tableau) (s : Nat) : Tableau :=
  if m.cols.size ≥ s then m else { m with cols := m.cols ++ Array.replicate (s - m.cols.size) {} }

/-- `requestRowIndex`. -/
private def requestRowIndex (m : Tableau) : Tableau × Nat :=
  if m.pool.isEmpty then
    let r := m.rows.size
    ({ m with rows := m.rows.push {} }, r)
  else
    let r := m.pool.back!
    ({ m with pool := m.pool.pop }, r)

/-- `loadRowIntoBuffer`. -/
def loadRowIntoBuffer (m : Tableau) (r : Nat) : Tableau :=
  let buf := m.bufEntry
  let used := m.bufUsed
  let cols := m.bufCols
  let m := { m with bufEntry := #[], bufUsed := #[], bufCols := #[], rowInMergeBuffer := r }
  let n := m.cols.size
  let buf := if buf.size < n then buf ++ Array.replicate (n - buf.size) noEntry else buf
  let used := if used.size < n then used ++ Array.replicate (n - used.size) false else used
  let (buf, cols) := m.foldRow r (buf, cols) fun (buf, cols) id e => (buf.set! e.col id, cols.push e.col)
  { m with bufEntry := buf, bufUsed := used, bufCols := cols }

def clearBuffer (m : Tableau) : Tableau := Id.run do
  let mut buf := m.bufEntry
  let mut cols := m.bufCols
  let m := { m with bufEntry := #[], bufCols := #[], rowInMergeBuffer := noEntry }
  while !cols.isEmpty do
    buf := buf.set! cols.back! noEntry
    cols := cols.pop
  return { m with bufEntry := buf, bufCols := cols }

/-- The entry of the buffered row in column `c`, if any. -/
@[inline] private def bufferedAt (m : Tableau) (c : Nat) : Nat := m.bufEntry[c]?.getD noEntry

/-- Set the coefficient of an entry. (Not inlined, so that the tableau is changed in place.) -/
@[noinline] private def setCoeff (m : Tableau) (id : Nat) (c : Rat) : Tableau :=
  { m with entries := m.entries.modify id (Entry.setCoeff c) }

/-- Multiply the coefficient of an entry by `q`. -/
@[noinline] private def scaleEntry (m : Tableau) (id : Nat) (q : Rat) : Tableau :=
  let c := (m.entry id).coeff * q
  m.setCoeff id c

/-- The first walk of `rowPlusBufferTimesConstant`, along the row `to` from the
entry `cur`. The rows are walked by their links, each next entry read before the
current one changes (as cvc5's iterators: a removed entry keeps its links, and no
entry is added to `to` during this walk, nor to the buffered row during the
second); each entry's fields are read before it is changed, so that it is changed
in place. (The walks are recursive functions, not loops, which would build a
tuple of their variables at each entry.) -/
private partial def addToShared {σ : Type} (cb : Option (CoeffCallback σ)) (to : Nat) (mult : Rat)
    (cur : Nat) (used : Array Bool) (m : Tableau) (s : σ) : Array Bool × Tableau × σ :=
  if cur == noEntry then (used, m, s) else
  let ⟨coeff, col, next⟩ : Rat × Nat × Nat := let e := m.entries[cur]!; (e.coeff, e.col, e.nextRow)
  let bid := m.bufferedAt col
  if bid == noEntry then addToShared cb to mult next used m s else
  let used := used.set! col true
  let c := coeff + mult * m.entries[bid]!.coeff
  let old := ratSgn coeff
  let new := ratSgn c
  let m := m.setCoeff cur c
  let s := match cb with
    | some cb => if old != new then cb.update s to col old new else s
    | none => s
  addToShared cb to mult next used (if new == 0 then m.removeEntry cur else m) s

/-- The second walk, along the buffered row: its entries that `to` lacks. -/
private partial def addMissing {σ : Type} (cb : Option (CoeffCallback σ)) (to : Nat) (mult : Rat)
    (cur : Nat) (used : Array Bool) (m : Tableau) (s : σ) : Array Bool × Tableau × σ :=
  if cur == noEntry then (used, m, s) else
  let ⟨coeff, col, next⟩ : Rat × Nat × Nat := let e := m.entries[cur]!; (e.coeff, e.col, e.nextRow)
  if used[col]! then addMissing cb to mult next (used.set! col false) m s else
  let c := mult * coeff
  let s := match cb with
    | some cb => cb.update s to col 0 (ratSgn c)
    | none => s
  addMissing cb to mult next used (m.addEntry to col c) s

/-- `rowPlusBufferTimesConstant`: `to += mult · buffered row`, with the
callback when one is given (cvc5 has two versions; without a callback, an
entry is removed whenever its coefficient becomes zero, with one, when its
sign changes to zero, which is the same). -/
def rowPlusBufferTimesConstant {σ : Type} (cb : Option (CoeffCallback σ)) (m : Tableau) (s : σ)
    (to : Nat) (mult : Rat) : Tableau × σ :=
  -- the flags, out of the tableau, so that they are changed in place
  let used := m.bufUsed
  let m := { m with bufUsed := #[] }
  let (used, m, s) := addToShared cb to mult m.rows[to]!.head used m s
  let (used, m, s) := addMissing cb to mult m.rows[m.rowInMergeBuffer]!.head used m s
  ({ m with bufUsed := used }, s)

/-- `findOnRow`. -/
def findOnRow (m : Tableau) (r col : Nat) : Nat :=
  Id.run do
  let mut cur := m.rows[r]!.head
  while cur != noEntry do
    let e := m.entries[cur]!
    if e.col == col then return cur
    cur := e.nextRow
  return noEntry

/-- `findOnCol`. -/
def findOnCol (m : Tableau) (r col : Nat) : Nat :=
  Id.run do
  let mut cur := m.cols[col]!.head
  while cur != noEntry do
    let e := m.entries[cur]!
    if e.row == r then return cur
    cur := e.nextCol
  return noEntry

/-- `findEntryID`: along the shorter of the row and the column. -/
def findEntryId (m : Tableau) (r col : Nat) : Nat :=
  if m.colLength col < m.rowLength r then m.findOnCol r col else m.findOnRow r col

/-- The coefficient of `col` in row `r` (`findEntry`; zero if none). -/
def coeffAt (m : Tableau) (r col : Nat) : Rat :=
  let id := m.findEntryId r col
  if id == noEntry then 0 else (m.entry id).coeff

/-- `manipulateRowEntry`: add `c` to the coefficient of `col` in row `r`. -/
def manipulateRowEntry {σ : Type} (cb : CoeffCallback σ) (m : Tableau) (s : σ) (r col : Nat) (c : Rat) :
    Tableau × σ :=
  let id := m.findEntryId r col
  let (m, id, old, new) :=
    if id == noEntry then
      let m := m.addEntry r col c
      -- the new entry is at the head of the row
      (m, m.rows[r]!.head, (0 : Int), ratSgn c)
    else
      let e := m.entry id
      let t := e.coeff + c
      (m.setCoeff id t, id, ratSgn e.coeff, ratSgn t)
  let s := if old != new then cb.update s r col old new else s
  let m := if new == 0 then m.removeEntry id else m
  (m, s)

/-- `removeRow`. -/
def removeRow (m : Tableau) (r : Nat) : Tableau :=
  let m := (m.rowEntries r).foldl (fun m id => m.removeEntry id) m
  { m with pool := m.pool.push r }

/-! ## The tableau -/

@[inline] def isBasic (m : Tableau) (v : Nat) : Bool := m.basic2Row.isKey v
@[inline] def basicToRowIndex (m : Tableau) (x : Nat) : Nat := m.basic2Row.get x
@[inline] def rowIndexToBasic (m : Tableau) (r : Nat) : Nat := m.row2Basic.get r
/-- The basic variables, in `d_basic2RowIndex`'s order (`beginBasic`). -/
def basics (m : Tableau) : Array Nat := m.basic2Row.keys
def basicRowEntries (m : Tableau) (x : Nat) : Array Nat := m.rowEntries (m.basicToRowIndex x)
def basicRowLength (m : Tableau) (x : Nat) : Nat := m.rowLength (m.basicToRowIndex x)
def basicFindCoeff (m : Tableau) (basic col : Nat) : Rat := m.coeffAt (m.basicToRowIndex basic) col

/-- `Tableau::addRow`: the row `Σ coeffs[i]·vars[i] - basic = 0`, with the rows
of the basic variables among `vars` substituted in. -/
def addRow (m : Tableau) (basic : Nat) (coeffs : Array Rat) (vars : Array Nat) : Tableau := Id.run do
  let (m, r) := m.requestRowIndex
  let mut m := (coeffs.zip vars).foldl (fun m (c, v) => m.addEntry r v c) m
  m := m.addEntry r basic (-1)
  m := { m with basic2Row := m.basic2Row.set basic r, row2Basic := m.row2Basic.set r basic }
  for (c, v) in coeffs.zip vars do
    if m.isBasic v then
      let ri := m.basicToRowIndex v
      m := m.loadRowIntoBuffer ri
      m := (m.rowPlusBufferTimesConstant (some CoeffCallback.none) () r c).1
      m := m.clearBuffer
  return m

/-- `rowPivot`: the row of `basicOld` is scaled by `-1/a`, for `a` the
coefficient of `basicNew`, which becomes its basic variable. -/
private def rowPivot {σ : Type} (cb : CoeffCallback σ) (m : Tableau) (s : σ) (basicOld basicNew : Nat) :
    Tableau × σ :=
  let r := m.basicToRowIndex basicOld
  let a := (m.entry (m.findOnRow r basicNew)).coeff
  let negInv := -(1 / a)
  let m := (m.rowEntries r).foldl (fun m id => m.scaleEntry id negInv) m
  let m := { m with basic2Row := (m.basic2Row.remove basicOld).set basicNew r,
                    row2Basic := m.row2Basic.set r basicNew }
  (m, cb.multiplyRow s r (-(ratSgn a)))

/-- `Tableau::pivot`: `basicNew` replaces `basicOld`, and is eliminated from the
other rows, in the order of its column. -/
def pivot {σ : Type} (cb : CoeffCallback σ) (m : Tableau) (s : σ) (basicOld basicNew : Nat) :
    Tableau × σ := Id.run do
  let r := m.basicToRowIndex basicOld
  let (m₁, s₁) := m.rowPivot cb s basicOld basicNew
  let mut m := m₁.loadRowIntoBuffer r
  let mut s := s₁
  -- the column's entries, as the iterator meets them: each next entry is read
  -- before the current one's row changes
  let mut cur := m.cols[basicNew]!.head
  while cur != noEntry do
    let e := m.entry cur
    cur := e.nextCol
    if e.row == r then continue
    let (m', s') := m.rowPlusBufferTimesConstant (if cb.canUseRow s e.row then some cb else none) s e.row e.coeff
    m := m'; s := s'
  return (m.clearBuffer, s)

/-- `removeBasicRow`. -/
def removeBasicRow (m : Tableau) (basic : Nat) : Tableau :=
  let r := m.basicToRowIndex basic
  let m := m.removeRow r
  { m with basic2Row := m.basic2Row.remove basic, row2Basic := m.row2Basic.remove r }

/-- `substitutePlusTimesConstant`: `to += mult · (row of from)`, with an entry
for `from` added first, to be cancelled. -/
def substitutePlusTimesConstant {σ : Type} (cb : CoeffCallback σ) (m : Tableau) (s : σ) (to from_ : Nat)
    (mult : Rat) : Tableau × σ :=
  if mult == 0 then (m, s) else
  let ti := m.basicToRowIndex to
  let m := m.addEntry ti from_ mult
  let fi := m.basicToRowIndex from_
  let s := cb.update s ti from_ 0 (ratSgn mult)
  let m := m.loadRowIntoBuffer fi
  let (m, s) := m.rowPlusBufferTimesConstant (some cb) s ti mult
  (m.clearBuffer, s)

/-- `directlyAddToCoefficient`. -/
def directlyAddToCoefficient {σ : Type} (cb : CoeffCallback σ) (m : Tableau) (s : σ) (rowVar col : Nat)
    (mult : Rat) : Tableau × σ :=
  m.manipulateRowEntry cb s (m.basicToRowIndex rowVar) col mult

end Tableau

end Telos.Solver.Arith
