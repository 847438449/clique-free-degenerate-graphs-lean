import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Finite color-count invariants for the independent-pool construction. -/
namespace PoolColorCounts

open scoped BigOperators

theorem pool_card_le {V : Type*} [DecidableEq V] {d : Nat}
    (U : Finset V) (c : V → Fin d)
    (hcap : ∀ i : Fin d, (U.filter (fun v => c v = i)).card ≤ 4 * d) :
    U.card ≤ 4 * d ^ 2 := by
  classical
  have heq : U.card = ∑ i : Fin d, (U.filter (fun v => c v = i)).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [heq]
  calc
    (∑ i : Fin d, (U.filter (fun v => c v = i)).card) ≤ ∑ _i : Fin d, 4 * d :=
      Finset.sum_le_sum (fun i _ => hcap i)
    _ = 4 * d ^ 2 := by simp; ring

theorem pool_step_cap {V : Type*} [DecidableEq V] {d : Nat}
    (U S W : Finset V) (c : V → Fin d)
    (hcap : ∀ i : Fin d, (U.filter (fun v => c v = i)).card ≤ 4 * d)
    (hbatch : W.card ≤ 2 * d)
    (hblocked : ∀ i : Fin d,
      2 * d ≤ (U.filter (fun v => c v = i)).card → ∀ w ∈ W, c w ≠ i) :
    ∀ i : Fin d, (((U \ S) ∪ W).filter (fun v => c v = i)).card ≤ 4 * d := by
  classical
  intro i
  by_cases hheavy : 2 * d ≤ (U.filter (fun v => c v = i)).card
  · apply (Finset.card_le_card ?_).trans (hcap i)
    intro v hv
    obtain ⟨hv, hcolor⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_union.mp hv with hu | hw
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hcolor⟩
    · exact False.elim (hblocked i hheavy v hw hcolor)
  · have hsub : (((U \ S) ∪ W).filter (fun v => c v = i)) ⊆
        (U.filter (fun v => c v = i)) ∪ W := by
      intro v hv
      obtain ⟨hv, hcolor⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hv with hu | hw
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hcolor⟩))
      · exact Finset.mem_union.mpr (Or.inr hw)
    have hh := (Finset.card_le_card hsub).trans
      (Finset.card_union_le (U.filter (fun v => c v = i)) W)
    omega

#print axioms pool_card_le
#print axioms pool_step_cap

end PoolColorCounts
