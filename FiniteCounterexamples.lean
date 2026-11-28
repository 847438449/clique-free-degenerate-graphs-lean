import StrategyTree

/-!
# A finite obstruction to merging equal unboundaried terminal subtrees

The five vertices below are the graph C5 produced by the standard
two-color, four-round online strategy.  Vertices 2 and 4 correspond to
the two terminal histories.  They are nonadjacent, and both terminal
future trees consist of one node.  Identifying them creates a triangle.

This file proves only the explicitly stated finite graph facts.  It
does not claim that every strategy-tree compression is impossible.
All finite checks use kernel-reduced `decide`, not `native_decide`.
-/

namespace FiniteCounterexamples

def C5Adj (u v : Fin 5) : Prop :=
  (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val

instance (u v : Fin 5) : Decidable (C5Adj u v) := by
  unfold C5Adj
  infer_instance

def mergedVertex (u : Fin 5) : Fin 4 :=
  if u.val = 4 then 2 else ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩

def FoldedAdj (u v : Fin 4) : Prop :=
  ((u.val, v.val) ∈ ([(0, 1), (1, 2), (2, 0), (2, 3)] : List (Nat × Nat))) ∨
  ((v.val, u.val) ∈ ([(0, 1), (1, 2), (2, 0), (2, 3)] : List (Nat × Nat)))

instance (u v : Fin 4) : Decidable (FoldedAdj u v) := by
  unfold FoldedAdj
  infer_instance

theorem c5_loopless : ∀ u : Fin 5, ¬ C5Adj u u := by decide

theorem c5_symmetric : ∀ u v : Fin 5, C5Adj u v → C5Adj v u := by decide

theorem c5_triangle_free :
    ∀ u v w : Fin 5, ¬ (C5Adj u v ∧ C5Adj v w ∧ C5Adj w u) := by
  decide

theorem merged_vertices_are_distinct_and_nonadjacent :
    (2 : Fin 5) ≠ 4 ∧ ¬ C5Adj 2 4 := by decide

theorem identified_vertices :
    mergedVertex (2 : Fin 5) = mergedVertex (4 : Fin 5) := by decide

theorem quotient_edges_are_exact :
    ∀ a b : Fin 4,
      FoldedAdj a b ↔
        a ≠ b ∧ ∃ u v : Fin 5,
          mergedVertex u = a ∧ mergedVertex v = b ∧ C5Adj u v := by
  decide

theorem folded_triangle :
    FoldedAdj (0 : Fin 4) 1 ∧ FoldedAdj (1 : Fin 4) 2 ∧
      FoldedAdj (2 : Fin 4) 0 := by
  decide

theorem folded_triangle_has_distinct_vertices :
    (0 : Fin 4) ≠ 1 ∧ (1 : Fin 4) ≠ 2 ∧ (2 : Fin 4) ≠ 0 := by
  decide

#print axioms c5_triangle_free
#print axioms quotient_edges_are_exact
#print axioms folded_triangle

end FiniteCounterexamples
