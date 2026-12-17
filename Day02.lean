module
import Std.Data.HashMap
import Utils.Input

open Std
open Utils

def charMod6 : Char → Except String (Fin 6)
  | 'r' => pure 0
  | 'o' => pure 1
  | 'y' => pure 2
  | 'g' => pure 3
  | 'b' => pure 4
  | 'v' => pure 5
  | ch => throw s!"Unknown char {ch}"

def parse (s : String) : Except String (Array (Array (Fin 6))) :=
    s.lines.mapM (λ l => l.chars.mapM charMod6 |>.toArray) |>.toArray

def robotMove (pos : Nat) (instr : Fin 6) : Nat :=
    let delta := instr - Fin.ofNat 6 pos
    if delta = 0 then pos + 6 else pos + delta

section robotMove_props
variable (p : Nat) (i : Fin 6)

example : robotMove p i > p := by
    simp [robotMove]
    split
    case isTrue => simp
    case isFalse => omega

example : robotMove p i % 6 = i.val := by
    simp [robotMove]
    split <;> rename_i h
    case isTrue =>
        rw [Nat.add_mod]
        simp
        rw [Fin.ext_iff, Fin.val_sub, Fin.val_ofNat, Fin.val_zero] at h
        omega
    case isFalse =>
        rw [Fin.val_sub, Fin.val_ofNat]
        omega

end robotMove_props

def robotMoves (program : Array (Fin 6)) : Nat :=
    program.foldl robotMove 0

def farSort (program : Array (Fin 6)) : Array (Fin 6) :=
    program.qsort lt
  where
    lt : Fin 6 → Fin 6 → Bool
      | _, 0 => false
      | 0, _ => true
      | x, y => x > y

public def main : IO Unit := do
    let input ← Input.fromFiles "02" TestSpec.split parse
    input.solve .part1 (Array.map robotMoves)
    input.solve .part2 (Array.map (robotMoves ∘ farSort))
