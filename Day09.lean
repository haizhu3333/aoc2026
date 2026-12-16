module

import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.Iterators
import Utils.Input

open Std
open IO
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
    toString
      | ⟨.up, .down, _⟩ => "│"
      | ⟨.left, .right, _⟩ => "─"
      | ⟨.up, .left, _⟩ => "┘"
      | ⟨.up, .right, _⟩ => "└"
      | ⟨.down, .left, _⟩ => "┐"
      | ⟨.down, .right, _⟩ => "┌"

abbrev Pos := Int × Int
-- Obstructions are represented as missing entries
-- Unknown cells are `none`, known cells are `some (t : Trace)`
abbrev Board := HashMap Pos (Option Trace)

def Dir.move : Dir → Pos → Pos
  | .up, (i, j) => (i - 1, j)
  | .down, (i, j) => (i + 1, j)
  | .left, (i, j) => (i, j - 1)
  | .right, (i, j) => (i, j + 1)

abbrev DirSet := { ds : List Dir // ds.Pairwise (fun x y => compare x y = .lt) }

def Dir.enumerate : DirSet :=
    ⟨[.up, .down, .left, .right], by simp [compare] ; decide⟩

def Dir.reverse : Dir → Dir
  | .up => .down
  | .down => .up
  | .left => .right
  | .right => .left

def Trace.contains (t : Trace) (d : Dir) : Bool :=
    t.dir1 == d || t.dir2 == d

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

def renderTile : Option (Option Trace) → String
  | none => "#"
  | some none => "."
  | some (some t) => toString t

def renderBoard (b : Board) : String :=
    let (imax, jmax) := b.keysIter.fold (
        fun | (imax, jmax), (i, j) => (max imax i, max jmax j)) (0, 0)
    let renderLine i :=
        (0...=jmax).iter.map (fun j => renderTile (b.get? (i, j)))
            |>.toList |> String.join
    (0...=imax).iter.map renderLine |>.toList |> String.intercalate "\n"

def Trace.ofDirSet (ds : DirSet) (hPair : ds.val.length = 2) : Trace :=
    match h_ds : ds, hPair with
      | ⟨[x, y], sorted⟩, _ => match h_comp : compare x y with
          | .lt => ⟨x, y, h_comp⟩
          | .eq => by
            false_or_by_contra
            rw [List.pairwise_pair] at sorted
            rw [sorted] at h_comp
            contradiction
          | .gt => ⟨y, x, by rw [OrientedOrd.eq_swap]; simp [h_comp]⟩

def connectable (board : Board) (p : Pos) (includeUnknown : Bool := false) : DirSet :=
    let conns := Dir.enumerate.val.filter fun dir =>
        match board[dir.move p]? with
          | none => false
          | some none => includeUnknown
          | some (some t) => dir.reverse == t.dir1 || dir.reverse == t.dir2
    have conns_nodup : conns.Pairwise (fun x y => compare x y = .lt) := by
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

def scoreBoard (board : Board) : Int :=
    board |>.iter |>.map posScore |>.fold Int.add 0

def solveBoard (board : Board) : Int :=
    scoreBoard (inferTiles board)

-- Part 2

inductive Edge where
  | horiz (i j : Int) -- from (i, j) to (i, j + 1)
  | vert (i j : Int)  -- from (i, j) to (i + 1, j)
    deriving Repr, BEq, Ord, Hashable

inductive DirectedEdge where
  | fw (e : Edge)
  | bk (e : Edge)
    deriving Repr, BEq

def Edge.varName : Edge → String
  | .horiz i j => s!"eh_{i}_{j}"
  | .vert i j => s!"ev_{i}_{j}"

instance : ToString Edge where
    toString := Edge.varName

def collectEdges (board : Board) : Array Edge := Id.run do
    let mut arr := #[]
    for (i, j) in board.keysIter do
        if (i, j + 1) ∈ board then
            arr := arr.push (.horiz i j)
        if (i + 1, j) ∈ board then
            arr := arr.push (.vert i j)
    pure arr.qsortOrd

def Dir.edgeFrom : Dir → Pos → Edge
  | .up, (i, j) => .vert (i - 1) j
  | .down, (i, j) => .vert i j
  | .left, (i, j) => .horiz i (j - 1)
  | .right, (i, j) => .horiz i j

def getEdges (board : Board) (pos : Pos) : List (Dir × Edge) :=
    Dir.enumerate.val.filterMap fun dir =>
        let pos' := dir.move pos
        if pos' ∈ board then some (dir, dir.edgeFrom pos) else none

def DirectedEdge.edge : DirectedEdge → Edge
  | .fw e => e
  | .bk e => e

def DirectedEdge.nextCandidates : DirectedEdge → List DirectedEdge
  | .fw (.horiz i j) => [
    .fw (.horiz i (j + 1)),
    .fw (.vert i (j + 1)),
    .bk (.vert (i - 1) (j + 1)),
  ]
  | .bk (.horiz i j) => [
    .bk (.horiz i (j - 1)),
    .fw (.vert i j),
    .bk (.vert (i - 1) j),
  ]
  | .fw (.vert i j) => [
    .fw (.vert (i + 1) j),
    .fw (.horiz (i + 1) j),
    .bk (.horiz (i + 1) (j - 1)),
  ]
  | .bk (.vert i j) => [
    .bk (.vert (i - 1) j),
    .fw (.horiz i j),
    .bk (.horiz i (j - 1)),
  ]

def DirectedEdge.findNext? (de : DirectedEdge) (edges : HashSet Edge)
        : Except String DirectedEdge :=
    let candidates := de.nextCandidates.filter (fun c => c.edge ∈ edges)
    match candidates with
      | [c] => pure c
      | [] => throw "No next edge found"
      | _ => throw "Multiple next edges found"

def getCycle (edges : HashSet Edge) (start : DirectedEdge)
        : Except String (Array Edge × HashSet Edge) := do
    let mut edges := edges
    let mut cycle := #[]
    let mut e := start
    repeat do
        e ← e.findNext? edges
        cycle := cycle.push e.edge
        edges := edges.erase e.edge
        if e == start then break
    pure (cycle, edges)

def getCycles (edges : HashSet Edge) : Except String (Array (Array Edge)) := do
    let mut edges := edges
    let mut cycles := #[]
    repeat do
        match edges.iter.first? with
          | none => return cycles
          | some e =>
            let (cycle, edges') ← getCycle edges (.fw e)
            cycles := cycles.push cycle
            edges := edges'

def findMinCycles (cycles : Array (Array Edge)) : Array (Array Edge) :=
    let minSize := cycles.map Array.size |>.min? |>.getD 0
    cycles.filter fun c => c.size == minSize

def rebuildTrace (edges : HashSet Edge) (pos : Pos) : Except String Trace :=
    let dirs := Dir.enumerate.val.filter (fun d => d.edgeFrom pos ∈ edges)
    have dirsSorted : dirs.Pairwise (fun x y => compare x y = .lt) := by
        apply List.pairwise_filter.mpr
        apply List.Pairwise.imp
        exact fun r _ _ => r
        exact Dir.enumerate.property
    match dirs with
      | [x, y] =>
        have h : compare x y = .lt := by
            rw [List.pairwise_pair] at dirsSorted
            assumption
        pure ⟨x, y, h⟩
      | _ => throw s!"Expected 2 dirs for vertex {pos}, found {dirs}"

def rebuildBoard (board : Board) (edges : HashSet Edge) : Except String Board :=
    let rebuild1 (pos : Pos) := do
        let t ← rebuildTrace edges pos
        pure (pos, some t)
    board.keysIter.mapM rebuild1 |>.toArray |>.map HashMap.ofArray

section smt_driver
    variable (writer reader : FS.Stream)

    def declEdgeVars (edges : Array Edge) : IO Unit := do
        for edge in edges do
            writer.putStrLn s!"(declare-const {edge.varName} Bool)"

    def assertVertex (board : Board) (pos : Pos) : Option Trace → IO Unit
    | none =>
        let vars := getEdges board pos
            |>.map (Edge.varName ∘ Prod.snd)
            |> String.intercalate " "
        writer.putStrLn s!"(assert (and ((_ at-least 2) {vars}) ((_ at-most 2) {vars})))"
    | some t =>
        let edgeClause (dir : Dir) (edge : Edge) :=
            if t.contains dir then edge.varName else s!"(not {edge.varName})"
        let vars := getEdges board pos
            |>.map edgeClause.uncurry
            |> String.intercalate " "
        writer.putStrLn s!"(assert (and {vars}))"

    def readLine : IO String := do
        let mut line := ""
        repeat do
            let s ← reader.getLine
            if s.isEmpty then
                throw (IO.userError "Unexpected end of file")
            line := line ++ s
            if let some line' := line.dropSuffix? "\n" then
                return line'.copy

    def writeSMTProgram (board : Board) : IO (Array Edge) := do
        let edges := collectEdges board
        declEdgeVars writer edges
        for (pos, tile) in board do
            assertVertex writer board pos tile
        pure edges

    def queryModel (edges : Array Edge) : IO (HashSet Edge) := do
        writer.putStrLn "(check-sat)"
        writer.flush
        let sat ← readLine reader
        println! sat
        unless sat == "sat" do
            throw (IO.userError s!"Expected sat, got {sat}")
        let trues ← edges.filterM fun edge => do
            writer.putStrLn s!"(eval {edge.varName})"
            writer.flush
            let line ← readLine reader
            match line with
            | "true" => pure true
            | "false" => pure false
            | _ => throw (IO.userError s!"Expected true or false, got {line}")
        pure <| HashSet.ofArray trues

    def assertBreakCycle (cycle : Array Edge) := do
        let edgeStr := cycle.map Edge.varName |>.toList |> String.intercalate " "
        writer.putStrLn s!"(assert (not (and {edgeStr})))"

    def toIOE {α} : Except String α → IO α
      | .ok x => pure x
      | .error e => throw (IO.userError e)

    partial def iterBreakCycle (edges : Array Edge) : IO (HashSet Edge) := do
        let activeEdges ← queryModel writer reader edges
        let cycles ← getCycles activeEdges |> toIOE
        let minCycles := findMinCycles cycles
        if h : minCycles.size > 0 then
            let cycle := minCycles[0]
            println! "Found {minCycles.size} min cycles with size {cycle.size}"
            if cycles.size == 1 then
                return activeEdges
        minCycles.forM (assertBreakCycle writer)
        iterBreakCycle edges

end smt_driver

def runSMT (board : Board) : IO Int := do
    let z3 ← Process.spawn {
        cmd := "z3",
        args := #["-smt2", "-in"],
        stdin := Process.Stdio.piped,
        stdout := Process.Stdio.piped,
    }
    let writer := FS.Stream.ofHandle z3.stdin
    let reader := FS.Stream.ofHandle z3.stdout

    let edges ← writeSMTProgram writer board
    println! "Program written ({board.size} vertices, {edges.size} edges)"
    let finalEdges ← iterBreakCycle writer reader edges
    let repaired ← rebuildBoard board finalEdges |> toIOE
    println! renderBoard repaired
    let (_, z3) ← z3.takeStdin
    let exitCode ← z3.wait
    unless exitCode == 0 do
        throw (IO.userError s!"z3 exited with code {exitCode}")
    pure (scoreBoard repaired)

public def main : IO Unit := do
    let ts : TestSpec := {
        keys1 := ["test1", "test2", "test3", ""],
        keys2 := ["test1", "test2", "test3", ""]}
    let input ← Input.fromFiles "09" ts parseBoard
    input.solve .part1 solveBoard
    -- The puzzle solution for part 2 takes quite a while
    -- (in my run, about 4 min with 50+ SMT iterations)
    input.solveIO .part2 (fun _ b => runSMT b)
