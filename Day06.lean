module

import Std.Data.HashMap
import Std.Data.HashSet
import ParseIt
import Utils.Input

open Std
open ParseIt
open ParseIt.Char (char string eol)
open ParseIt.Char.ASCII (parseNat)
open Utils

abbrev CParser := ParseIt.Parser (Error.Simple CharIterator) CharIterator Char

def Node := Nat
    deriving Inhabited, BEq, LawfulBEq, Hashable, Repr, ToString, OfNat

abbrev Graph := HashMap Node (HashSet Node)

def adjacencyP : CParser (Node × Array Node) := do
    let node ← parseNat
    _ ← char '-'
    let adjs ← sepBy (char ',') parseNat
    pure (node, adjs)

def addEdge (g : Graph) (x : Node) (y : Node) : Graph :=
    g.alter x (fun adjSet => adjSet.getD ∅ |>.insert y)

def buildGraph (spec : Array (Node × Array Node)) : Graph := Id.run do
    let mut graph : Graph := ∅
    for (vertexId, adjs) in spec do
        for adj in adjs do
            graph := addEdge graph vertexId adj
            graph := addEdge graph adj vertexId
    return graph

def Graph.parser : CParser Graph :=
    buildGraph <$> sepEndBy eol adjacencyP <* endOfInput

def Graph.corners (g : Graph) : HashSet Node :=
    g.filter (fun _ adjSet => adjSet.size == 2) |>.keysIter.toHashSet

def Graph.neighbours (g : Graph) (seen ns : HashSet Node) : HashSet Node :=
    let all_nbrs := ns.iter.flatMap (fun n => g[n]?.getD ∅ |>.iter) |>.toHashSet
    all_nbrs.filter (fun n => n ∈ g ∧ n ∉ seen ∧ n ∉ ns)

abbrev Graph.Contains (g : Graph) (ns : HashSet Node) : Prop := ∀ n, n ∈ ns → n ∈ g

theorem Graph.containsEmpty (g : Graph) : g.Contains ∅ := by
    intro _ h
    simp only [HashSet.not_mem_empty] at h

theorem mem_keysIter_toHashSet {α β} [BEq α] [Hashable α] [LawfulBEq α]
        {m : HashMap α β} {k : α} : k ∈ m.keysIter.toHashSet → k ∈ m := by
    intro h
    have h_mem_iff : ∀ k : α, k ∈ m.keysIter.toHashSet ↔
                              k ∈ HashSet.ofList m.keysIter.toList := by
        apply HashSet.equiv_iff_forall_mem_iff.mp
        exact Iter.toHashSet_equiv_ofList
    specialize h_mem_iff k
    simp [HashMap.toList_keysIter, HashSet.mem_ofList] at h_mem_iff
    exact h_mem_iff.mp h

theorem Graph.corners_contained (g : Graph) : g.Contains g.corners := by
    intro n hn
    simp [Graph.corners] at hn
    replace hn := mem_keysIter_toHashSet hn
    exact HashMap.mem_of_mem_filter hn

theorem Graph.neighbours_contained (g : Graph) (seen ns : HashSet Node)
        : g.Contains (g.neighbours seen ns) := by
    intro n hn
    simp [Graph.neighbours] at hn
    simp [hn]

theorem Graph.neighbours_not_seen (g : Graph) (seen ns : HashSet Node)
        : ∀ n, n ∈ g.neighbours seen ns → n ∉ seen := by
    intro n hn
    simp [Graph.neighbours] at hn
    simp [hn]

theorem Graph.neighbours_not_self (g : Graph) (seen ns : HashSet Node)
        : ∀ n, n ∈ g.neighbours seen ns → n ∉ ns := by
    intro n hn
    simp [Graph.neighbours] at hn
    simp [hn]

theorem Graph.subset_lt_size (g : Graph) (ns : HashSet Node)
        (h_subset : g.Contains ns) : ns.size ≤ g.size := by
    cases h_ns_size : ns.size with
      | zero => simp
      | succ k =>
        have ⟨n0, h_n0_mem_ns⟩ : ∃ n, n ∈ ns := by
            apply HashSet.isEmpty_eq_false_iff_exists_mem.mp
            rw [HashSet.isEmpty_eq_size_eq_zero]
            simp [h_ns_size]
        have h_n0_mem_g : n0 ∈ g := h_subset n0 h_n0_mem_ns
        let ns' := ns.erase n0
        let g' := g.erase n0
        have h_subset' : ∀ n, n ∈ ns' → n ∈ g' := by
            intro n' h_n'
            simp only [HashSet.mem_erase, beq_eq_false_iff_ne, ne_eq, ns'] at h_n'
            obtain ⟨h_n'_ne_n0, h_n'_mem_ns⟩ := h_n'
            simp only [HashMap.mem_erase, beq_eq_false_iff_ne, ne_eq, g']
            exact ⟨h_n'_ne_n0, h_subset n' h_n'_mem_ns⟩
        have h_size_ind : ns'.size ≤ g'.size := subset_lt_size g' ns' h_subset'
        have h_ns'_size : ns'.size + 1 = ns.size := by
            simp only [HashSet.size_erase, h_n0_mem_ns, ↓reduceIte, ns']
            apply Nat.sub_add_cancel
            simp [h_ns_size]
        have h_g'_size : g'.size + 1 = g.size := by
            simp only [HashMap.size_erase, h_n0_mem_g, ↓reduceIte, g']
            apply Nat.sub_add_cancel
            apply Nat.le_of_pred_lt
            apply Nat.zero_lt_of_ne_zero
            apply ne_of_beq_false
            rw [← HashMap.isEmpty_eq_size_eq_zero]
            apply HashMap.isEmpty_eq_false_iff_exists_mem.mpr
            exists n0
        simp [← h_ns_size, ← h_g'_size, ← h_ns'_size, h_size_ind]
termination_by ns.size
decreasing_by
    simp only [HashSet.size_erase, h_n0_mem_ns, ↓reduceIte]
    apply Nat.pred_lt
    simp only [Nat.sub_eq, Nat.sub_zero, ne_eq]
    apply ne_of_beq_false
    rw [← HashSet.isEmpty_eq_size_eq_zero]
    apply HashSet.isEmpty_eq_false_iff_exists_mem.mpr
    exists n0

structure BFSState (g : Graph) where
    seen : HashSet Node
    front : HashSet Node
    hFrontNonEmpty : front.size > 0
    hContainsSeen : g.Contains seen
    hContainsFront : g.Contains front
    hDisjoint : ∀ n, n ∈ front → n ∉ seen

def BFSState.start (g : Graph) (ns : HashSet Node) (h_ns : ns.size > 0 ∧ g.Contains ns)
        : BFSState g where
    seen := ∅
    front := ns
    hFrontNonEmpty := h_ns.left
    hContainsSeen := Graph.containsEmpty g
    hContainsFront := h_ns.right
    hDisjoint := by simp

def Graph.farthest (g : Graph) (bfs : BFSState g) : HashSet Node :=
    let nbrs := g.neighbours bfs.seen bfs.front
    if h_nbrs_empty : nbrs.isEmpty then
        bfs.front
    else
        let seen := bfs.seen ∪ bfs.front
        let front := nbrs
        have hFrontNonEmpty := by
            simp only [HashSet.isEmpty_eq_size_eq_zero, beq_iff_eq] at h_nbrs_empty
            simp only [front]
            omega
        have hContainsSeen := by
            intro n hn
            unfold seen at hn
            rw [← HashSet.contains_iff_mem, HashSet.mem_union_iff] at hn
            cases hn with
            | inl hn_seen =>
              rw [HashSet.contains_iff_mem] at hn_seen
              exact bfs.hContainsSeen n hn_seen
            | inr hn_front =>
              rw [HashSet.contains_iff_mem] at hn_front
              exact bfs.hContainsFront n hn_front
        have hContainsFront := by
            apply Graph.neighbours_contained
        have hDisjoint := by
            simp only [front, nbrs, seen]
            intro n hn
            rw [← HashSet.contains_iff_mem, HashSet.mem_union_iff]
            simp only [HashSet.contains_iff_mem, not_or]
            apply And.intro
            · exact g.neighbours_not_seen bfs.seen bfs.front n hn
            · exact g.neighbours_not_self bfs.seen bfs.front n hn
        farthest g {seen, front, hFrontNonEmpty, hContainsSeen, hContainsFront, hDisjoint}
termination_by g.size + 1 - bfs.seen.size
decreasing_by
    apply Nat.sub_lt_sub_left
    · apply Nat.lt_add_one_of_le
      apply Graph.subset_lt_size
      exact bfs.hContainsSeen
    · rw [HashSet.size_union_of_not_mem]
      · simp [bfs.hFrontNonEmpty]
      · intro n hn h_front
        exact bfs.hDisjoint n h_front hn

def cornersBFS (g : Graph) : String :=
    let ns := g.corners
    if h_ns_size : ns.size > 0 then
        let bfs := BFSState.start g ns ⟨h_ns_size, Graph.corners_contained g⟩
        let result := Graph.farthest g bfs
        match result.toList with
          | [x] => x.repr
          | _ => "Non unique solutions found"
    else
        "No corners"

-- Part 2, we will simply do runtime checks instead of proving things

def uniqueElement {α} [BEq α] [Hashable α] : List α → Except String α
  | [] => throw "Expected one item, got none"
  | [x] => pure x
  | _ => throw "Expected one item, got more than one"

def Graph.getM (g : Graph) (n : Node) : Except String (HashSet Node) :=
    g[n]?.elim (throw s!"No such node {n}") pure

def Graph.degree (g : Graph) (n : Node) : Except String Nat :=
    HashSet.size <$> g.getM n

def Graph.findAdj (g : Graph) (n : Node) (pred : Node → Except String Bool)
        : Except String Node := do
    let adjs ← g.getM n
    adjs.toList.filterM pred >>= uniqueElement

def Graph.getOneCorner (g : Graph) : Except String (Node × Node × Node) := do
    let corner ← g.corners.iter.first?.elim (throw "No corners") pure
    let adjs ← g.getM corner
    match adjs.toList with
      | [adj1, adj2] => pure (corner, adj1, adj2)
      | _ => throw s!"Corner {corner} had unexpected number of edges"

def Graph.walkGridEdge (g : Graph) (corner edge : Node) : Except String (Array Node) := do
    let mut arr := #[corner, edge]
    repeat do
        let n := arr[arr.size - 1]!
        match (← g.degree n) with
          | 2 => return arr
          | 3 =>
            let prev := arr[arr.size - 2]!
            let next ← g.findAdj n fun adj => do
                let d ← g.degree adj
                pure (adj != prev && d <= 3)
            arr := arr.push next
          | _ => throw s!"Node {n} has unexpected degree"

def Graph.findAdjInter (g : Graph) (known n1 n2 : Node) : Except String Node := do
    let adj1 ← g.getM n1
    let adj2 ← g.getM n2
    (adj1 ∩ adj2).erase known |>.toList |> uniqueElement

def Graph.walkGridRow (g : Graph) (prevRow : Array Node) (start : Node)
        : Except String (Array Node) := do
    let mut row := #[start]
    let mut n := start
    for hi : i in 1...prevRow.size do
        let known := prevRow[i - 1]
        let above := prevRow[i]
        n ← g.findAdjInter known above n
        row := row.push n
    pure row

abbrev Grid := Array (Array Node)

def Graph.toGrid (g : Graph) : Except String Grid := do
    let (corner, cornerAdj1, cornerAdj2) ← g.getOneCorner
    let mut row ← g.walkGridEdge corner cornerAdj1
    let leftCol ← g.walkGridEdge corner cornerAdj2
    let mut grid := #[row]
    for hi : i in 1...leftCol.size do
        row ← g.walkGridRow row leftCol[i]
        grid := grid.push row
    pure grid

def searchGrid (grid : Grid) (n : Node) : Except String (Nat × Nat) := do
    for hi : i in 0...grid.size do
        for hj : j in 0...grid[i].size do
            if grid[i][j] == n then
                return (i, j)
    throw s!"Node not found: {n}"

structure Mat2 where
    (a b c d : Rat)
    deriving Repr

structure Vec2 where
    (x y : Rat)
    deriving Repr

def Mat2.det : Mat2 → Rat
  | {a, b, c, d} => a * d - b * c

def Mat2.inv : Mat2 → Mat2
  | m@{a, b, c, d} =>
    let f := m.det
    .mk (d / f) (-b / f) (-c / f) (a / f)

instance : HMul Mat2 Vec2 Vec2 where
    hMul | {a, b, c, d}, {x, y} =>
           .mk (a * x + b * y) (c * x + d * y)

instance : HMul Mat2 Mat2 Mat2 where
   hMul | m, {a, b, c, d} =>
          let .mk x1 y1 := m * Vec2.mk a c
          let .mk x2 y2 := m * Vec2.mk b d
          .mk x1 x2 y1 y2

structure GridSetup where
    (x1 y1 x2 y2 x3 y3 : Nat)
    goalId : Node

def GridSetup.test : GridSetup :=
    .mk 11 20 10 22 12 20 7

def GridSetup.puzzle : GridSetup :=
    .mk 47 30 29 59 56 35 2026

def solveGrid (g : Graph) (s : GridSetup) : Except String (Rat × Rat) := do
    let grid ← g.toGrid
    let (i1, j1) ← searchGrid grid 1
    let (i2, j2) ← searchGrid grid 2
    let (i3, j3) ← searchGrid grid 3
    let (iGoal, jGoal) ← searchGrid grid s.goalId
    let indicesMat := Mat2.mk (i1 - i2) (i1 - i3) (j1 - j2) (j1 - j3)
    let coordsMat := Mat2.mk (s.x1 - s.x2) (s.x1 - s.x3) (s.y1 - s.y2) (s.y1 - s.y3)
    let m := coordsMat * indicesMat.inv
    let goalV := m * Vec2.mk (iGoal - i1) (jGoal - j1)
    pure (s.x1 + goalV.x, s.y1 + goalV.y)

def solveGridWithKey (key : String) (g : Graph) : String :=
    let s : GridSetup := if key == "test" then .test else .puzzle
    match solveGrid g s with
      | .error e => s!"Solve failed: {e}"
      | .ok (x, y) => s!"{x},{y}"

public def main : IO Unit := do
    let input ← Input.fromFiles "06" .simple Graph.parser.parseString
    input.solve .part1 cornersBFS
    input.solveWithKey .part2 solveGridWithKey
