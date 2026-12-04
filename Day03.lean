module
import Std.Data.HashSet
import Std.Data.Iterators
import Utils.Input

open Std
open Utils

abbrev Point := Int × Int
abbrev Grid := HashSet Point

def parseGrid (s : String) : Except String (Array Grid) :=
    go #[] ∅ 0 s.lines
  where
    go (doneGrids : Array Grid) (grid : Grid) (i : Nat) (it : Iter String.Slice) :=
        match it.step with
          | .done .. => pure (doneGrids.push grid)
          | .skip it' .. => go doneGrids grid i it'
          | .yield it' line .. =>
            if line.isEmpty then do
                go (doneGrids.push grid) ∅ 0 it'
            else do
                go doneGrids (← addLine grid i line) (i + 1) it'
    termination_by it.finitelyManySteps

    parseChar (i : Nat) : Nat × Char → Except String (Option Point)
      | (_, '.') => pure none
      | (j, '#') => pure (some (i, j))
      | (_, ch) => throw s!"Unexpected char {ch.repr}"

    addLine (grid : Grid) (i : Nat) (line : String.Slice) : Except String Grid := do
        let points ← (0...*).iter.zip line.chars
            |>.filterMapM (parseChar i)
            |>.toHashSet
        pure (grid ∪ points)

def gridBounds (grid : Grid) : Int × Int :=
    grid.iter.fold (fun (imax, jmax) (i, j) => (max imax i, max jmax j)) (0, 0)

def countSquaresAligned (grid : Grid) : Nat :=
    let bounds := gridBounds grid
    grid.iter.map (count bounds) |>.fold (· + ·) 0
  where
    count : Int × Int → Point → Nat
      | (imax, jmax), (i, j) =>
        let sizeLimit := min (imax - i) (jmax - j)
        (1...=sizeLimit).iter
            |>.filter (fun size => (i, j + size) ∈ grid
                                && (i + size, j) ∈ grid
                                && (i + size, j + size) ∈ grid)
            |>.length

def countSquaresGeneral (grid : Grid) :=
    let cornersOk : Point → Point → Bool
      | (i1, j1), (i2, j2) =>
        let di := i2 - i1
        let dj := j2 - j1
        let other1 := (i1 + dj, j1 - di)
        let other2 := (i2 + dj, j2 - di)
        other1 ∈ grid && other2 ∈ grid

    let aboveLeft : Point → Point → Bool
      | (i1, j1), (i2, j2) => i1 ≤ i2 && j1 < j2

    let count (p1 : Point) : Nat :=
        grid.iter
            |>.filter (fun p2 => aboveLeft p1 p2 && cornersOk p1 p2)
            |>.length

    grid.iter.map count |>.fold Nat.add 0

public def main : IO Unit := do
    let input ← Input.fromFiles "03" TestSpec.split parseGrid
    input.solve .part1 (Array.map countSquaresAligned)
    input.solve .part2 (Array.map countSquaresGeneral)
