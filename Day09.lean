module

import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.Iterators
import Utils.Input

open Std
open Utils

inductive Dir where
  | up
  | down
  | left
  | right
  deriving BEq, Ord

instance : ToString Dir where
    toString | .up => "↑"
             | .down => "↓"
             | .left => "←"
             | .right => "→"

instance : LawfulBEq Dir where
    rfl := by
        intro d
        cases d <;> rfl
    eq_of_beq := by
        intro a b
        cases a <;> cases b <;> simp <;> rfl

instance : OrientedOrd Dir where
    eq_swap := by
        intro a b
        cases a <;> cases b <;> rfl

instance : LawfulEqOrd Dir where
    eq_of_compare := by
        intro a b
        cases a <;> cases b <;> simp [compare] <;> decide

structure Trace where
    dir1 : Dir
    dir2 : Dir
    ordered : compare dir1 dir2 = .lt := by decide
    deriving BEq

instance : ToString Trace where
    toString | ⟨dir1, dir2, _⟩ => toString dir1 ++ toString dir2

abbrev Pos := Int × Int
-- Obstructions are represented as missing entries
-- Unknown cells are `none`, known cells are `some (t : Trace)`
abbrev Board := HashMap Pos (Option Trace)

def Dir.move : Dir → Pos → Pos
  | .up, (i, j) => (i - 1, j)
  | .down, (i, j) => (i + 1, j)
  | .left, (i, j) => (i, j - 1)
  | .right, (i, j) => (i, j + 1)

abbrev DirSet := { ds : List Dir // ds.Nodup }

def Dir.enumerate : DirSet :=
    ⟨[.up, .down, .left, .right], by simp⟩

def Dir.reverse : Dir → Dir
  | .up => .down
  | .down => .up
  | .left => .right
  | .right => .left

def parseChar : Char → Except String (Option (Option Trace))
  | '#' => pure none
  | '.' => pure <| some none
  | '|' => pure <| some <| some <| .mk .up .down
  | '-' => pure <| some <| some <| .mk .left .right
  | 'F' => pure <| some <| some <| .mk .down .right
  | '7' => pure <| some <| some <| .mk .down .left
  | 'L' => pure <| some <| some <| .mk .up .right
  | 'J' => pure <| some <| some <| .mk .up .left
  | c => throw s!"Unknown char {repr c}"

def parseBoard (s : String) : Except String Board := do
    let mut board := ∅
    for line in s.lines, i in (0...*) do
        for c in line.chars, j in (0...*) do
            if let some t := ← parseChar c then
                board := board.insert (i, j) t
    pure board

def Trace.ofDirSet (ds : DirSet) (hPair : ds.val.length = 2) : Trace :=
    match h_ds : ds, hPair with
      | ⟨[x, y], nodup⟩, _ => match h_comp : compare x y with
          | .lt => ⟨x, y, h_comp⟩
          | .eq => by
            false_or_by_contra
            simp [List.Nodup] at nodup
            rw [LawfulEqOrd.compare_eq_iff_eq] at h_comp
            contradiction
          | .gt => ⟨y, x, by rw [OrientedOrd.eq_swap]; simp [h_comp]⟩

def connectable (board : Board) (p : Pos) (includeUnknown : Bool := false) : DirSet :=
    let conns := Dir.enumerate.val.filter fun dir =>
        match board[dir.move p]? with
          | none => false
          | some none => includeUnknown
          | some (some t) => dir.reverse == t.dir1 || dir.reverse == t.dir2
    have conns_nodup : conns.Nodup := by
        apply List.Pairwise.filter
        exact Dir.enumerate.property
    ⟨conns, conns_nodup⟩

def inferTile (board : Board) (p : Pos) : Option Trace :=
    let reqs := connectable board p
    if h_reqs : reqs.val.length = 2 then
        some (Trace.ofDirSet reqs h_reqs)
    else
        let maybes := connectable board p (includeUnknown := true)
        if h_maybes : maybes.val.length = 2 then
            some (Trace.ofDirSet maybes h_maybes)
        else
            none

def inferTilesStep (board : Board) : Board :=
    board.map fun p tile => tile <|> inferTile board p

partial def inferTiles (board : Board) : Board :=
    let next := inferTilesStep board
    if board == next then next else inferTiles next

def baseScore : Trace → Int
  | ⟨.up, .down, _⟩ => 2
  | ⟨.left, .right, _⟩ => 3
  | ⟨.down, .right, _⟩ => 5
  | ⟨.down, .left, _⟩ => 7
  | ⟨.up, .right, _⟩ => 11
  | ⟨.up, .left, _⟩ => 13

def posScore : Pos × Option Trace → Int
  | (_, none) => 0
  | ((i, j), some t) => (i + 1 + 1000 * j) * baseScore t

def solveBoard (board : Board) : Int :=
    inferTiles board |>.iter |>.map posScore |>.fold Int.add 0

public def main : IO Unit := do
    let ts : TestSpec := {keys1 := ["test1", "test2", "test3", ""], keys2 := []}
    let input ← Input.fromFiles "09" ts parseBoard
    input.solve .part1 solveBoard
