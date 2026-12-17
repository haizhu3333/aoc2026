module

import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.Iterators
import Std.Data.TreeSet
import Utils.Input

open Std
open Utils

abbrev Pos := Int × Int

structure Grid where
  spaces : HashSet Pos
  starts : HashSet Pos
  goals : HashSet Pos
deriving Repr, Inhabited

def parseGrid (lines : List String.Slice) : Except String Grid := do
  let mut spaces := ∅
  let mut starts := ∅
  let mut goals := ∅
  for (line, i) in lines.iter.zip ((0 : Int) ...*).iter do
    for (char, j) in line.chars.zip ((0 : Int) ...*).iter do
      match char with
      | '#' => pure ()
      | '.' =>
        spaces := spaces.insert (i, j)
      | '@' =>
        spaces := spaces.insert (i, j)
        starts := starts.insert (i, j)
      | 'S' =>
        spaces := spaces.insert (i, j)
        goals := goals.insert (i, j)
      | _ =>
        throw s!"Unexpect character {repr char}"
  pure {spaces, starts, goals}

def parseGrids (s : String) : Except String (List Grid) :=
  s.lines.toList.splitOn ("" : String.Slice) |>.mapM parseGrid

def neighbours : Pos → List Pos
  | (i, j) => [(i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)]

partial def Grid.searchGoal (grid : Grid) (seen front : HashSet Pos) (steps : Nat) : Nat :=
  if (front ∩ grid.goals).size > 0 then
    steps
  else
    let front' := front.iter
      |>.flatMap (fun p => (neighbours p).iter)
      |>.filter (fun p => p ∈ grid.spaces && p ∉ seen)
      |>.toHashSet
    searchGoal grid (seen ∪ front) front' (steps + 1)

def Grid.searchGoalAll (grid : Grid) : Nat :=
  grid.starts.iter
    |>.map (fun start => grid.searchGoal ∅ {start} 0)
    |>.fold Nat.add 0

def solvePart1 (grids : List Grid) : Nat :=
  grids.map Grid.searchGoalAll |>.foldl Nat.mul 1

def main : IO Unit := do
  let input ← Input.fromFiles "10" TestSpec.simple parseGrids
  input.solve .part1 solvePart1
