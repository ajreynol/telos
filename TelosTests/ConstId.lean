import Telos.Core.Node.OfEo
open Telos Telos.Node

/-! `constName` inverts `constId`, whose ASCII names of up to 8 characters
have numbers below `2^64` (Logos prints them fast), and names of both kinds
have different numbers. -/

def names : List String :=
  ["", "x", "pow2", "top.usr.onOff", "|a b|", "αβγ", "x→y", "abcdefgh", "@purify", "skoX", "!", "z9_Z",
   String.ofList [Char.ofNat 127], String.ofList [Char.ofNat 128], String.ofList ['a', Char.ofNat 0x10FFFF]]

/-- ASCII names of `0` to `40` characters whose codes cycle through `0` to `127`
from `start`, so that the smallest and the largest code fall at each position
of a chunk of eight (`constName.asciiName`). -/
def longNames (start : Nat) : List String :=
  (List.range 41).map fun k => String.ofList ((List.range k).map fun i => Char.ofNat ((start + 37 * i) % 128))

def verusName : String :=
  "lib!vstd.seq_lib.impl&%0.lemma_flatten_one_element.%%lambda%%0%%%%snp.ghcb.proto_page"

#guard names.all fun s => constName (constId s) == s
#guard (names.map constId).Nodup
#guard (names.filter fun s => s.length ≤ 8 && s.toList.all (·.toNat < 128)).all (constId · < 2 ^ 64)
#guard ([0, 1, 127] ++ List.range' 2 20).all fun start => (longNames start).all fun s => constName (constId s) == s
#guard constName (constId verusName) == verusName
#guard constName (constId (String.ofList (List.replicate 409 (Char.ofNat 127)))) ==
  String.ofList (List.replicate 409 (Char.ofNat 127))

/-! The ASCII names, eight characters at a time, are those of the bijective
base `128` read one character at a time (`constName.go`), on every number below
`2 ^ 15` and on the numbers around each `R k = (128 ^ k - 1) / 127`, where the
names lengthen. -/

#guard (List.range (2 ^ 15)).all fun n => constName (2 * n) == constName.go 128 n []
#guard (List.range 60).all fun k =>
  let r := (128 ^ k - 1) / 127
  (List.range 300).all fun i => let n := r + i - min r 150
    constName (2 * n) == constName.go 128 n []
