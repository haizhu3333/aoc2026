module

import Std.Data.HashSet
import ParseIt
import Utils.Input

open Std
open ParseIt
open ParseIt.Char (char string)
open ParseIt.Char.ASCII (parseNat whitespace)
open Utils

abbrev CParser := ParseIt.Parser (Error.Simple CharIterator) CharIterator Char

public inductive Button where
  | append (n : Nat)
  | multiply (n : Nat)
  | divide (n : Nat)
  | replace (dFrom : Nat) (dTo : Nat)
  | octal
  | backspace
  deriving Repr

def buttonP : CParser Button := char '[' *> ps <* char ']'
  where
    ps := replaceP <|> appendP <|> multiplyP <|> divideP <|> octalP <|> backspaceP
    appendP := .append <$> parseNat
    multiplyP := .multiply <$> (char '*' *> parseNat)
    divideP := .divide <$> (char '/' *> parseNat)
    replaceP := .replace <$> parseNat <*> (string "->" *> parseNat)
    octalP := pure .octal <* string "oct"
    backspaceP := pure .backspace <* string "bksp"

def buttonsP : CParser (Array Button) :=
    sepBy (char ' ') buttonP <* dropMany whitespace <* endOfInput

def foldrDivMod {α : Type}
        (divisor : Nat)
        (h_divisor : divisor > 1)
        (onDiv : Nat → α → α)
        (onZero : α)
        (n : Nat) : α :=
    if _ : n = 0 then
        onZero
    else
        let q := n / divisor
        let r := n % divisor
        onDiv r (foldrDivMod divisor h_divisor onDiv onZero q)
decreasing_by
    apply Nat.div_lt_self
    · apply Nat.zero_lt_of_ne_zero
      assumption
    · exact h_divisor

def replaceDigit (dFrom dTo d : Nat) : Nat :=
    if d = dFrom then dTo else d

def Button.replaceImpl (dFrom dTo x : Nat) : Nat :=
    -- Special case when x starts at 0 - something like [0->8] applies to it.
    if x = 0 then
        replaceDigit dFrom dTo x
    else
        foldrDivMod 10 (by decide) (fun d r => r * 10 + replaceDigit dFrom dTo d) 0 x

def Button.octalImpl : Nat → Nat :=
    foldrDivMod 8 (by decide) (fun d r => r * 10 + d) 0

def Button.press : Button → Nat → Nat
  | .append n, x => x * 10 + n
  | .multiply n, x => x * n
  | .divide n, x => x / n
  | .replace dFrom dTo, x => replaceImpl dFrom dTo x
  | .octal, x => octalImpl x
  | .backspace, x => x / 10

def displayLimit : Nat := 10000

-- Couldn't fully use iterators because of typing issues with Iter's implicit argument.
def reachable1Step (buttons : Array Button) (seen : HashSet Nat) (ns : HashSet Nat) : HashSet Nat :=
    let safePress (n : Nat) (b : Button) : Option Nat :=
        let n' := b.press n
        if n' >= displayLimit ∨ n' ∈ seen then none else some n'
    ns.toArray.flatMap (fun n => buttons.filterMap (safePress n)) |> HashSet.ofArray

def reachableNumbers (buttons : Array Button) (seen : HashSet Nat) (ns : HashSet Nat)
                     (maxSteps : Nat) : HashSet Nat :=
    let seen' := seen ∪ ns
    if h_end : ns.isEmpty || maxSteps == 0 then
        seen'
    else
        reachableNumbers buttons seen' (reachable1Step buttons seen ns) (maxSteps - 1)
termination_by maxSteps
decreasing_by
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at h_end
    apply Nat.sub_lt
    · apply Nat.zero_lt_of_ne_zero
      exact h_end.right
    · decide

def sumDisplayable (maxSteps : Nat) (buttons : Array Button) : Nat :=
    reachableNumbers buttons ∅ {0} maxSteps |>.fold Nat.add 0

public def main : IO Unit := do
    let input ← Input.fromFiles "05" .simple buttonsP.parseString
    input.solve .part1 (sumDisplayable 3)
    -- Each iteration finds at least one new number or it stops early.
    -- Since there are 10000 displayable numbers, it can never go more than 10000 iterations.
    input.solve .part2 (sumDisplayable displayLimit)
