module

import Std.Data.Iterators
import Utils.Input

open Utils

abbrev Positive := { n : Nat // n > 0 }

def parse (s : String) : Array (Array Char) :=
    s.lines.map (fun line => line.chars.toArray) |>.toArray

def unify : Char → Char → Option Char
  | '?', ch => some ch
  | ch, '?' => some ch
  | ch1, ch2 => if ch1 == ch2 then some ch1 else none

def skipUnifies (code : Array Char)
                (skip : Positive)
                (i : Nat)
                (ch : Char) : Bool :=
    if h_i : i >= code.size then
        true
    else
        match unify ch code[i] with
            | none => false
            | some ch' => skipUnifies code skip (i + skip) ch'

def skipUnifiesAll (code : Array Char) (skip : Positive) : Bool :=
    (0...↑skip).iter.all fun i => skipUnifies code skip i '?'

def minSkip (code : Array Char) (skip : Positive := ⟨1, by decide⟩) : Nat :=
    if h_found : skip >= code.size || skipUnifiesAll code skip then
        skip
    else
        minSkip code ⟨skip + 1, by simp⟩
termination_by code.size - skip
decreasing_by
    apply Nat.sub_lt_sub_left
    · simp at h_found
      exact h_found.left
    · simp

def minSkipTotal (codes : Array (Array Char)) : Nat :=
    codes.iter.map minSkip |>.fold Nat.add 0

public def main : IO Unit := do
    let input ← Input.fromFiles "04" TestSpec.split (pure (f := Except String) ∘ parse)
    input.solve .part1 minSkipTotal
    input.solve .part2 (minSkip ∘ Array.flatten)
