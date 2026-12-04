module
import Std.Data.Iterators
import Utils.Input

open Std
open Utils

def parse (s : String) : Except String (Array Nat) :=
    let nums := s.lines.mapM λ line =>
        match line.trimAscii.toNat? with
            | none => throw s!"Not a number: {line}"
            | some x => pure x
    nums.toArray

def counts (ns : Array Nat) : HashMap Nat Nat :=
    ns.foldl (λ hm n => hm.alter n add1) ∅
  where
    add1 optN := some (optN.getD 0 + 1)

def sortByFreq (hm : HashMap Nat Nat) : Array Nat :=
    have : Ord (Nat × Nat) := ⟨compareOn Prod.snd⟩
    hm.toArray.qsortOrd |>.map Prod.fst

def product : Subarray Nat → Nat :=
    Slice.foldl (· * ·) 1

def part1 (ns : Array Nat) : Nat :=
    product ns[ns.size - 3 ...*]

def part2 (ns : Array Nat) : Nat :=
    product ns[0...3]

public def main : IO Unit := do
    let input ← Input.fromFiles "01" TestSpec.simple parse
    let sorted := (sortByFreq ∘ counts) <$> input
    sorted.solve .part1 part1
    sorted.solve .part2 part2
