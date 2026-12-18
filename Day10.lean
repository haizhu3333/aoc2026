module

import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.Iterators
import Batteries.Data.BinaryHeap
import Utils.Input

open Std
open Batteries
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

def moves : List (Pos → Pos) := [
  fun (r, c) => (r - 1, c),
  fun (r, c) => (r + 1, c),
  fun (r, c) => (r, c - 1),
  fun (r, c) => (r, c + 1),
]

partial def Grid.buildDistanceMap (grid : Grid) (goal : Pos) : HashMap Pos Nat :=
  go grid ∅ {goal} 0
where
  go (grid : Grid) (seen : HashMap Pos Nat) (front : HashSet Pos) (steps : Nat)
      : HashMap Pos Nat :=
    if front.isEmpty then
      seen
    else
      let seen' := front.iter.fold (HashMap.insert · · steps) seen
      let front' := front.iter
        |>.flatMap (fun p => moves.map (· p) |>.iter)
        |>.filter (fun p => p ∈ grid.spaces && p ∉ seen')
        |>.toHashSet
      go grid seen' front' (steps + 1)

def findStart (dm : HashMap Pos Nat) (starts : HashSet Pos) : Option (Pos × Nat) :=
  let reachable := starts.toList.filter (· ∈ dm)
  have h_mem : ∀ p, p ∈ reachable → p ∈ dm := by simp [reachable, List.mem_filter]
  match h : reachable with
  | [p] => some (p, dm[p]'(by simp [h_mem]))
  | _ => none

def Grid.searchGoal (grid : Grid) (goal : Pos) : Option Nat := do
  let dm := grid.buildDistanceMap goal
  Prod.snd <$> findStart dm grid.starts

def Grid.searchGoalAll (grid : Grid) : Nat :=
  grid.goals.iter
    |>.filterMap grid.searchGoal
    |>.fold Nat.add 0

def solvePart1 (grids : List Grid) : Nat :=
  grids.map Grid.searchGoalAll |>.foldl Nat.mul 1

-- Part 2

structure GridPartition where
  size : Nat
  starts : Vector Pos size
  goals : Vector Pos size
  distMap : HashMap Pos Nat

def Grid.partition (grid : Grid) : GridPartition :=
  let v := grid.goals.iter
    |>.filterMap (fun goal => do
      let dm := grid.buildDistanceMap goal
      let (start, _) ← findStart dm grid.starts
      pure (start, goal, dm))
    |>.toArray |> Array.toVector
  let (starts, v') := v.unzip
  let (goals, distMaps) := v'.unzip
  {size := v.size, starts, goals, distMap := distMaps.foldl HashMap.union ∅}

def heuristic (part : GridPartition) (posVec : Vector Pos part.size) : Nat :=
  posVec.iter
    |>.map (fun p => part.distMap[p]!)
    |>.fold max 0

structure SearchState (size : Nat) where
  priority : Nat
  cost : Nat
  posVec : Vector Pos size
deriving Repr

instance {n} : Ord (SearchState n) where
  compare x y := (compare x.priority y.priority).swap

def broadcastMove {α n}
    (dm : HashMap Pos α) (move : Pos → Pos) (posVec : Vector Pos n)
    : Vector Pos n :=
  posVec.map fun p =>
      let p' := move p
      if p' ∈ dm then p' else p

local instance {α n} [Hashable α] : Hashable (Vector α n) where
  hash v := hash v.toArray

partial def searchLoop
    (part : GridPartition)
    (seen : HashSet (Vector Pos part.size))
    (pq : BinaryHeap (SearchState part.size))
    : Nat :=
  match pq.extractMax with
  | (none, _) => panic! "No solution found"
  | (some s, pq) =>
    if s.posVec == part.goals then
      s.cost
    else
      let seen := seen.insert s.posVec
      let pq := moves.iter
        |>.map (broadcastMove part.distMap · s.posVec)
        |>.filter (· ∉ seen)
        |>.map (fun pv => {
          priority := s.cost + 1 + heuristic part pv,
          cost := s.cost + 1,
          posVec := pv,
        })
        |>.fold BinaryHeap.insert pq
      searchLoop part seen pq

def searchAStar (grid : Grid) : Nat :=
  let part := grid.partition
  let initState : SearchState part.size :=
    {priority := 0, cost := 0, posVec := part.starts}
  let pq := BinaryHeap.singleton initState
  searchLoop part ∅ pq

def solvePart2 (grids : List Grid) : Nat :=
  grids.map searchAStar |>.foldl Nat.mul 1

public def main : IO Unit := do
  let input ← Input.fromFiles "10" TestSpec.simple parseGrids
  input.solve .part1 solvePart1
  input.solve .part2 solvePart2
