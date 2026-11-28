import GeneralMain

/-! An independent interface audit.  This theorem only unpacks the already
proved record into a finite, nonempty simple graph with an explicit ordering
condition.  No covering, coloring, or asymptotic property is assumed. -/

namespace GeneralResearch

theorem unpacked_bound (k : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ d : Nat,
      ∃ (V : Type) (fV : Fintype V) (G : SimpleGraph V)
        (label : V → Nat) (m : Nat),
        Nonempty V ∧ Function.Injective label ∧
        (∀ v, ∃ D : Finset V,
          (∀ u, u ∈ D ↔ label u < label v ∧ G.Adj u v) ∧ D.card ≤ d) ∧
        G.CliqueFree (k+3) ∧ @Fintype.card V fV ≤ 2^m ∧
        m^(k+1) ≤ C*d^(k+2) ∧ G.chromaticNumber = (d : ENat)+1 := by
  classical
  obtain ⟨C, hC, h⟩ := all_clique_parameters k
  refine ⟨C, hC, ?_⟩
  intro d
  obtain ⟨H, m, hV, hm, hχ⟩ := h d
  have hnonempty : Nonempty H.V := by
    by_contra hn
    haveI : IsEmpty H.V := not_nonempty_iff.mp hn
    have hz := H.graph.chromaticNumber_eq_zero_of_isEmpty
    rw [hχ] at hz
    simp at hz
  exact ⟨H.V, H.finiteV, H.graph, H.label, m, hnonempty,
    H.label_injective, H.backBound, H.cliqueFree, hV, hm, hχ⟩

#check all_clique_parameters
#check unpacked_bound
#print axioms all_clique_parameters
#print axioms unpacked_bound

end GeneralResearch
