module

import Std.Data.HashMap
import ParseIt
import Utils.Input

open Std
open ParseIt
open ParseIt.Char (char string eol)
open ParseIt.Char.ASCII (parseNat uppercase)
open Utils

abbrev CParser := ParseIt.Parser (Error.Simple CharIterator) CharIterator Char

def Location := String
    deriving BEq, Hashable, Repr, ToString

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

    abs := .absolute <$> (string "at " *> Int.ofNat <$> parseNat)
                     <*> (char ',' *> Int.ofNat <$> parseNat)
    rel := .relative <$> offset
                     <*> (char ',' *> offset)
                     <*> (string " from " *> locationP)
    btw := .between <$> (string "between " *> locationP)
                    <*> (string " and " *> locationP)

def inputP : CParser (Array (Location × Instr)) :=
    sepEndBy eol lineP <* endOfInput
  where
    lineP := Prod.mk <$> locationP <*> (string " is " *> instrP)

abbrev LocTable := HashMap Location (Thunk (Except String (Int × Int)))

def lookupRef (tbl : LocTable) (ref : Location) : Except String (Int × Int) :=
    match tbl[ref]? with
        | none => throw s!"Undefined location: {ref}"
        | some th => th.get

def interpret (tbl : LocTable) : Instr → Except String (Int × Int)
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

def findShovel (tbl : LocTable) : String :=
    match lookupRef tbl "SHOVEL" with
      | .error e => s!"Failed: {e}"
      | .ok (x, y) => s!"{x},{y}"

public def main : IO Unit := do
    let input ← Input.fromFiles "07" .simple inputP.parseString
    let inputTbl := buildTable <$> input
    inputTbl.solve .part1 findShovel
