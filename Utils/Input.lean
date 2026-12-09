module
import Std
import Std.Data.HashMap
import Std.Data.HashSet

namespace Utils
open Std
open System (FilePath)
open IO.FS (readFile)

public inductive Part where
  | part1
  | part2

instance : ToString Part where
    toString | .part1 => "Part 1"
             | .part2 => "Part 2"

public structure TestSpec where
    private keys : Part → List String
    private runTestsOnly : Bool
    -- Actual puzzle input always has key ""

public def TestSpec.simple : TestSpec := {
    keys := fun _ => ["test"],
    runTestsOnly := false,
}

public def TestSpec.split : TestSpec := {
    keys := fun | .part1 => ["test1"] | .part2 => ["test2"],
    runTestsOnly := false,
}

public def TestSpec.testsOnly (ts : TestSpec) : TestSpec :=
    {ts with runTestsOnly := true}

public structure Input (α : Type) where
    private mk ::
    private ts : TestSpec
    private values : HashMap String α
    private hKeysValid : ∀ (p : Part) (k : String), k ∈ ts.keys p → k ∈ values
    private hPuzzleValid : (ts.runTestsOnly = false) → "" ∈ values

public def Input.map {α β} (f : α → β) : Input α → Input β
  | {ts, values, hKeysValid, hPuzzleValid} => {
    ts,
    values := values.map (fun _ => f),
    hKeysValid := by simp only [HashMap.mem_map]; assumption,
    hPuzzleValid := by simp only [HashMap.mem_map]; assumption,
  }

public instance Input.instFunctorImpl : Functor Input where
    map := Input.map

public def parseInputFile
        {ε α : Type} [ToString ε] (name : String) (parser : String → Except ε α)
        : IO α := do
    match parser (← readFile <| "input" / s!"{name}.txt") with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"Failed to parse {name}: {e}"

def buildValues {α : Type} (f : String → IO α) :
    (ks : List String) → IO { m : HashMap String α // ∀ k, k ∈ ks → k ∈ m }
  | [] =>
    have h_mem : ∀ k : String, k ∈ [] → k ∈ ∅ := by intros; contradiction
    pure ⟨∅, h_mem⟩
  | k :: ks => do
    let ⟨vs, h_mem'⟩ ← buildValues f ks
    if h_dup : k ∈ vs then
        have h_mem (k' : String) : k' ∈ k :: ks → k' ∈ vs := by
            intro h_k'
            cases h_k' with
            | head => exact h_dup
            | tail _ h_k'_ks => exact h_mem' k' h_k'_ks
        pure ⟨vs, h_mem⟩
    else
        let v ← f k
        have h_mem (k' : String) : k' ∈ k :: ks → k' ∈ vs.insert k v := by
            intro h_k'
            cases h_k' with
            | head => apply HashMap.mem_insert_self
            | tail _ h_k'_ks =>
                rw [HashMap.mem_insert]
                right
                exact h_mem' k' h_k'_ks
        pure ⟨vs.insert k v, h_mem⟩

public def Input.fromFiles {ε α : Type} [ToString ε]
        (day : String) (testSpec : TestSpec) (parser : String → Except ε α)
        : IO (Input α) := do
    let puzzleSuf := if testSpec.runTestsOnly then [] else [""]
    let keys := puzzleSuf ++ testSpec.keys .part1 ++ testSpec.keys .part2
    let ⟨values, h_values⟩ ← buildValues (fun k => parseInputFile (day ++ k) parser) keys
    have hKeysValid (p : Part) (k : String) (h : k ∈ testSpec.keys p) : k ∈ values := by
        apply h_values
        simp only [List.append_assoc, List.mem_append, keys]
        right
        cases p with
        | part1 => left; exact h
        | part2 => right; exact h
    have hPuzzleValid : testSpec.runTestsOnly = false → "" ∈ values := by
        intro h_testsOnly
        apply h_values
        simp [keys, puzzleSuf, h_testsOnly]
    pure {ts := testSpec, values, hKeysValid, hPuzzleValid}

@[nospecialize] -- avoids an error about needing public import of internal modules.
public def Input.solveWithKey {α β : Type} [ToString β]
        (input : Input α) (part : Part) (solve : String → α → β) : IO Unit := do
    println! part
    for h : k in input.ts.keys part do
        let v := input.values[k]'(input.hKeysValid part k h)
        println! "    {k} ==> {solve k v}"
    if h : input.ts.runTestsOnly = false then do
        let v := input.values[""]'(input.hPuzzleValid h)
        println! "    Solution: {solve "" v}"

public def Input.solve {α β : Type} [ToString β]
        (input : Input α) (part : Part) (solve : α → β) : IO Unit :=
    solveWithKey input part (fun _ => solve)
