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
    deriving BEq, LawfulBEq, Hashable, Repr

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

public def main : IO Unit := do
    let input ← Input.fromFiles "06" .simple Graph.parser.parseString
    input.solve .part1 cornersBFS
