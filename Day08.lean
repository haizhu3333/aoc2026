module

import Std.Data.Iterators
import Utils.Input.Parser

open Std
open ParseIt
open ParseIt.Char (char string eol)
open ParseIt.Char.ASCII (parseNat lowercase)
open Utils

structure Generator where
    seed : Array Char
    instNeZeroSeedSize : NeZero seed.size
    start : Nat  -- number in the input - 1 so we index from 0
    length : Nat
    deriving Repr

def Generator.parser : CParser Generator := do
    let seed ← string "Seed: " *> takeMany1 lowercase <* eol
    if h_size : seed.size = 0 then
        throwUnexpected
    else
    let start ← string "Password start: " *> (Nat.pred <$> parseNat) <* eol
    let length ← string "Password length: " *> parseNat <* eol
    endOfInput
    pure {seed, instNeZeroSeedSize := NeZero.mk h_size, start, length}

def extend (step : Nat) (arr : Array Char) : Array Char :=
    -- step number starts from 0 instead of 1 as in the example
    arr ++ Array.reverse arr[step ...= step * 2]

theorem extend_size_step (step : Nat) (arr : Array Char) (h_arr : arr.size > step)
        : (extend step arr).size > step + 1 := by
    simp [extend]
    grind

theorem extend_size_inc (step : Nat) (arr : Array Char) (h_arr : arr.size > step)
        : (extend step arr).size > arr.size := by
    simp [extend]
    grind

def extendUntil (step : Nat) (arr : Array Char) (limit : Nat) (h_arr : arr.size > step) :=
    if h_sizelimit : arr.size < limit then
        have : (extend step arr).size > step + 1 := by
            apply extend_size_step
            assumption
        extendUntil (step + 1) (extend step arr) limit this
    else
        arr
termination_by limit - arr.size
decreasing_by
    apply Nat.sub_lt_sub_left
    · exact h_sizelimit
    · apply extend_size_inc
      exact h_arr

def Generator.generate (g : Generator) : String :=
    if h_seed : g.seed.size > 0 then
        let limit := g.start + g.length
        let arr := extendUntil 0 g.seed limit h_seed
        arr[g.start ... limit].iter.fold String.push ""
    else
        ""

/-
Part 2 -
Let A = infinite generated string, N = seed length
A[0 ... N] = seed[0 ... N]
Define T(k) = k(k + 1)/2
For A[i] where i ≥ N, find unique k ∈ ℕ s.t.
    b := N + T(k) ≤ i < N + T(k + 1).
A[i] is generated during step k, which produces
    A[N + T(k) ... N + T(k+1)] := reverse A[k ... 2k+1]
Then A[i] = A[2k - (i - b)].
-/

def triangular (n : Nat) : Nat :=
    n * (n + 1) / 2

-- Solving k(k + 1)/2 = n for k:
-- Positive root = ( -1 + √(1 + 8n) ) / 2
def triangularInvFloor (n : Nat) : Nat :=
    (Nat.sqrt (1 + 8 * n) - 1) / 2

-- Proving that this terminates seems quite hard
partial def reduceIndex (n i : Nat) [NeZero n] : Fin n :=
    if h : i < n then
        ⟨i, h⟩
    else
        let k := triangularInvFloor (i - n)
        let b := n + triangular k
        reduceIndex n (2 * k - (i - b))

def passwordStartAdd : Nat := 100000000000000

def Generator.generateLarge (g : Generator) : String :=
    let start := passwordStartAdd + g.start
    let limit := start + g.length
    (start ... limit).iter
        |>.map (fun i =>
            have : NeZero g.seed.size := g.instNeZeroSeedSize
            g.seed[reduceIndex g.seed.size i])
        |>.fold String.push ""

public def main : IO Unit := do
    let gen ← Input.parseFromFiles "08" .simple Generator.parser
    gen.solve .part1 Generator.generate
    gen.solve .part2 Generator.generateLarge
