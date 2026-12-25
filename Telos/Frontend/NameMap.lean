import Std.Data.TreeMap

/-!
# Persistent maps from names

The scopes of the reader: an input may nest thousands of `let`s, whose scopes
share all but their own bindings. A balanced tree, ordered by the hash of the
names, then by the names.

Not `Lean.PersistentHashMap`: a program with any module of `Lean` runs the
initialization of all of it, about 20 ms, each time it starts
(`scripts/check/hygiene.sh` checks the imports).
-/

namespace Telos.Frontend

/-- A name with its hash. -/
structure NameKey where
  name : String
  hash : UInt64

def NameKey.of (name : String) : NameKey := ⟨name, name.hash⟩

def NameKey.cmp (a b : NameKey) : Ordering :=
  if a.hash < b.hash then .lt else if b.hash < a.hash then .gt else compare a.name b.name

structure NameMap (α : Type) where
  map : Std.TreeMap NameKey α NameKey.cmp := {}

namespace NameMap

variable {α : Type}

instance : Inhabited (NameMap α) := ⟨{ map := {} }⟩

@[inline] def find? (m : NameMap α) (x : String) : Option α := m.map.get? (.of x)
@[inline] def insert (m : NameMap α) (x : String) (a : α) : NameMap α := ⟨m.map.insert (.of x) a⟩
@[inline] def erase (m : NameMap α) (x : String) : NameMap α := ⟨m.map.erase (.of x)⟩
@[inline] def values (m : NameMap α) : List α := m.map.values

end NameMap

end Telos.Frontend
