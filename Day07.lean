module

import Std.Data.HashMap
import ParseIt
import Utils.Input

open Std
open IO
open ParseIt
open ParseIt.Char (char string eol)
open ParseIt.Char.ASCII (parseNat parseInt uppercase)
open Utils

abbrev CParser := ParseIt.Parser (Error.Simple CharIterator) CharIterator Char
abbrev Location := String
abbrev Coord := Int × Int

inductive Instr where
  | absolute (x y : Int)
  | relative (dx dy : Int) (ref : Location)
  | between (ref1 ref2 : Location)
    deriving Repr

def locationP : CParser Location :=
    Array.foldl String.push "" <$> takeMany1 uppercase

def instrP : CParser Instr := abs <|> rel <|> btw
  where
    natInt : CParser Int := Int.ofNat <$> parseNat
    offset : CParser Int := (char '+' *> natInt) <|> (char '-' *> Int.neg <$> natInt)

    abs := .absolute <$> (string "at " *> natInt)
                     <*> (char ',' *> natInt)
    rel := .relative <$> offset
                     <*> (char ',' *> offset)
                     <*> (string " from " *> locationP)
    btw := .between <$> (string "between " *> locationP)
                    <*> (string " and " *> locationP)

def inputP : CParser (Array (Location × Instr)) :=
    sepEndBy eol lineP <* endOfInput
  where
    lineP := Prod.mk <$> locationP <*> (string " is " *> instrP)

abbrev LocTable := HashMap Location (Thunk (Except String Coord))

def lookupRef (tbl : LocTable) (ref : Location) : Except String Coord :=
    match tbl[ref]? with
        | none => throw s!"Undefined location: {ref}"
        | some th => th.get

def interpret (tbl : LocTable) : Instr → Except String Coord
  | .absolute x y => pure (x, y)
  | .relative dx dy ref => do
    let (x, y) ← lookupRef tbl ref
    pure (x + dx, y + dy)
  | .between ref1 ref2 => do
    let (x1, y1) ← lookupRef tbl ref1
    let (x2, y2) ← lookupRef tbl ref2
    unless (x1 + x2) % 2 == 0 && (y1 + y2) % 2 == 0 do
        throw s!"Unexpected fractional coordinate between ({x1}, {y1}) and ({x2}, {y2})"
    pure ((x1 + x2) / 2, (y1 + y2) / 2)

partial def buildTable (locInstrs : Array (Location × Instr)) : LocTable :=
    let rec tbl : LocTable :=
        HashMap.ofArray <| locInstrs.map fun
          | (loc, instr) =>
            (loc, Thunk.mk fun () => interpret tbl instr)
    tbl

def findShovel (locInstrs : Array (Location × Instr)) : String :=
    match lookupRef (buildTable locInstrs) "SHOVEL" with
      | .error e => s!"Failed: {e}"
      | .ok (x, y) => s!"{x},{y}"

-- Part 2

def getLocations : Location × Instr → Array Location
  | (loc, .absolute ..) => #[loc]
  | (loc, .relative _ _ ref) => #[loc, ref]
  | (loc, .between ref1 ref2) => #[loc, ref1, ref2]

def allLocations (locInstrs : Array (Location × Instr)) : Array Location :=
    locInstrs.iter.flatMap (fun p => getLocations p |>.iter) |>.toHashSet.toArray.qsort

def declareVars (s : FS.Stream) (loc : Location) : IO Unit := do
    s.putStrLn s!"(declare-const {loc}.x Real)"
    s.putStrLn s!"(declare-const {loc}.y Real)"

def assertInstr (s : FS.Stream) (loc : Location) : Instr → IO Unit
  | .absolute x y => do
    s.putStrLn s!"(assert (= {loc}.x {x}))"
    s.putStrLn s!"(assert (= {loc}.y {y}))"
  | .relative dx dy ref => do
    s.putStrLn s!"(assert (= {loc}.x (+ {ref}.x {dx})))"
    s.putStrLn s!"(assert (= {loc}.y (+ {ref}.y {dy})))"
  | .between ref1 ref2 => do
    s.putStrLn s!"(assert (= (* 2 {loc}.x) (+ {ref1}.x {ref2}.x)))"
    s.putStrLn s!"(assert (= (* 2 {loc}.y) (+ {ref1}.y {ref2}.y)))"

def writeSMTProgram (s : FS.Stream) (locInstrs : Array (Location × Instr)) (goal : Location)
        : IO Unit := do
    allLocations locInstrs |>.forM (declareVars s)
    s.putStrLn ""
    locInstrs.forM (assertInstr s).uncurry
    s.putStrLn "(check-sat)"
    s.putStrLn s!"(eval (to_int {goal}.x))"
    s.putStrLn s!"(eval (to_int {goal}.y))"

def runSMTProgram (locInstrs : Array (Location × Instr)) (goal : Location) : IO String := do
    let child ← Process.spawn {
        cmd := "z3",
        args := #["-smt2", "-in"],
        stdin := Process.Stdio.piped,
        stdout := Process.Stdio.piped,
        stderr := Process.Stdio.inherit,
    }
    let (stdin, child) ← child.takeStdin
    writeSMTProgram (FS.Stream.ofHandle stdin) locInstrs goal
    let exitCode ← child.wait
    if exitCode != 0 then
        throw (IO.userError s!"z3 exited with code {exitCode}")
    child.stdout.readToEnd

def smtOutputP : CParser String := do
    _ ← string "sat" <* eol
    let x ← parseInt <* eol
    let y ← parseInt <* eol
    pure s!"{x},{y}"

def solveSMT (locInstrs : Array (Location × Instr)) (goal : Location) : IO String := do
    let output ← runSMTProgram locInstrs goal
    match smtOutputP.parseString output with
      | .error e => throw (IO.userError e.toString)
      | .ok s => pure s

public def main : IO Unit := do
    let testSpec : TestSpec := {keys1 := ["test", ""], keys2 := [""]}
    let input ← Input.fromFiles "07" testSpec inputP.parseString
    input.solve .part1 findShovel
    input.solveIO .part2 fun _ locInstrs => solveSMT locInstrs "X"
