import PoolInstantiation
import OrderedPoolGraph

/-!
# A finite triangle-free d-degenerate graph of chromatic number d+1

The main theorem has no covering-family, strategy, density or coloring
hypotheses.  Its only parameter hypothesis is `0 < d`.

The vertex type is explicit and finite.  The chromatic number is Mathlib's
standard `SimpleGraph.chromaticNumber`, not a surrogate predicate.
-/
namespace PoolResearch

open PoolGraph

def OrderedDegenerate {V : Type*} (G : SimpleGraph V) (d : Nat) : Prop :=
  ∃ label : V → Nat, Function.Injective label ∧
    ∀ v, ∃ D : Finset V,
      (∀ u, u ∈ D ↔ label u < label v ∧ G.Adj u v) ∧ D.card ≤ d

theorem small_triangle_free_degenerate_graph (d : Nat) (hd : 0 < d) :
    ∃ G : SimpleGraph (Vertex d (PoolSize.branching d) (4 * d)),
      Fintype.card (Vertex d (PoolSize.branching d) (4 * d)) ≤ 2 ^ (40 * d ^ 2) ∧
      (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
      StrategyTree.Strategy.Degenerate G d ∧
      OrderedDegenerate G d ∧
      G.chromaticNumber = (d : ENat) + 1 := by
  classical
  obtain ⟨S, hcover⟩ := PoolInstantiation.exists_selection d hd (4 * d)
  refine ⟨S.graph, ?_, S.triangle_free, S.degenerate, ?_,
    S.chromaticNumber_eq hd (Nat.le_refl _) hcover⟩
  · have hcard := vertex_card_le d (PoolSize.branching d) (4 * d)
    rw [Fin.sum_univ_eq_sum_range (fun i => PoolSize.branching d ^ (i + 1)) (4 * d)] at hcard
    exact hcard.trans (PoolSize.construction_size_le d hd)
  · obtain ⟨label, hinj, hbound⟩ := S.ordered_degeneracy_witness
    refine ⟨label, hinj, ?_⟩
    intro v
    refine ⟨Finset.univ.filter (fun u => label u < label v ∧ S.graph.Adj u v), ?_, hbound v⟩
    intro u
    simp

#print axioms small_triangle_free_degenerate_graph

end PoolResearch
