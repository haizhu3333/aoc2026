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
    keys1 : List String
    keys2 : List String
    -- "" is the key for the actual puzzle

public def TestSpec.simple : TestSpec :=
    {keys1 := ["test", ""], keys2 := ["test", ""]}

public def TestSpec.split : TestSpec :=
    {keys1 := ["test1", ""], keys2 := ["test2", ""]}

public def TestSpec.testsOnly (ts : TestSpec) : TestSpec :=
    {keys1 := ts.keys1.erase "", keys2 := ts.keys2.erase ""}

public structure Input (α : Type) where
    private mk ::
    private ts : TestSpec
    private values : HashMap String α
    private hKeysValid : ∀ (k : String), k ∈ ts.keys1 ∨ k ∈ ts.keys2 → k ∈ values

public def Input.map {α β} (f : α → β) : Input α → Input β
  | {ts, values, hKeysValid} => {
    ts,
    values := values.map (fun _ => f),
    hKeysValid := by simp only [HashMap.mem_map]; assumption,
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
    let keys := testSpec.keys1 ++ testSpec.keys2
    let ⟨values, h_values⟩ ← buildValues (fun k => parseInputFile (day ++ k) parser) keys
    have hKeysValid (k : String) (h : k ∈ testSpec.keys1 ∨ k ∈ testSpec.keys2) : k ∈ values := by
        apply h_values
        simp only [List.mem_append, keys, h]
    pure {ts := testSpec, values, hKeysValid}

@[nospecialize] -- avoids an error about needing public import of internal modules.
public def Input.solveIO {α β} [ToString β]
        (input : Input α) (part : Part) (solve : String → α → IO β) : IO Unit := do
    println! part
    let keys := match part with
      | .part1 => input.ts.keys1
      | .part2 => input.ts.keys2
    for h : k in keys do
        have : k ∈ input.values := by
            apply input.hKeysValid
            cases part <;> simp only [keys] at h
            case part1 => exact Or.inl h
            case part2 => exact Or.inr h
        let v := input.values[k]
        if k == "" then
            println! "    Solution: {← solve k v}"
        else
            println! "    Test [{k}]: {← solve k v}"

public def Input.solveWithKey {α β} [ToString β]
        (input : Input α) (part : Part) (solve : String → α → β) : IO Unit :=
    solveIO input part (fun k a => pure (solve k a))

public def Input.solve {α β} [ToString β]
        (input : Input α) (part : Part) (solve : α → β) : IO Unit :=
    solveWithKey input part (fun _ => solve)
