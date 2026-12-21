import ReaderCheck.Node.OfEo
open Telos Telos.Node

/-! `constName` inverts `constId`, whose ASCII names of up to 8 characters
have numbers below `2^64` (Logos prints them fast), and names of both kinds
have different numbers. -/

def names : List String :=
  ["", "x", "pow2", "top.usr.onOff", "|a b|", "αβγ", "x→y", "abcdefgh", "@purify", "skoX", "!", "z9_Z",
   String.ofList [Char.ofNat 127], String.ofList [Char.ofNat 128], String.ofList ['a', Char.ofNat 0x10FFFF]]

#guard names.all fun s => constName (constId s) == s
#guard (names.map constId).Nodup
#guard (names.filter fun s => s.length ≤ 8 && s.toList.all (·.toNat < 128)).all (constId · < 2 ^ 64)
