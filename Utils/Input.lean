module
import Std

namespace Utils
open Std
open System (FilePath)
open IO.FS (readFile)

public structure Input α where
    testing : α
    problem : α

public instance Input.instFunctor : Functor Input where
    map f | {testing := t, problem := p} => {testing := f t, problem := f p}

public def Input.parse (day : String) (parser : String → Except String α) : IO (Input α) := do
    let testing ← parse1 ("input" / s!"{day}test.txt")
    let problem ← parse1 ("input" / s!"{day}.txt")
    pure {testing, problem}
  where
    parse1 (path : FilePath) := do
        match parser (← readFile path) with
          | .ok v => pure v
          | .error e => throw <| IO.userError s!"Failed to parse {path}: {e}"

public def Input.solve {α β : Type} [ToString β]
        (input : Input α) (label : String) (solve : α → β) : IO Unit := do
    println! label
    println! "    Testing solution: {solve input.testing}"
    println! "    Problem solution: {solve input.problem}"
