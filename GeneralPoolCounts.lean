import PoolColorCounts

/-! Palette-independent counting invariants.  These are elementary auxiliary
lemmas, not a claim that the recursive graph construction is formalized. -/

namespace GeneralPoolCounts

open scoped BigOperators

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

def ColorCap (U : Finset V) (c : V → C) (bound : Nat) : Prop :=
  ∀ i : C, (U.filter (fun v => c v = i)).card ≤ bound

theorem pool_step_cap (U S W : Finset V) (c : V → C)
    (threshold batchCap cap : Nat)
    (hbudget : threshold + batchCap ≤ cap + 1)
    (hcap : ColorCap U c cap) (hbatch : ColorCap W c batchCap)
    (hblocked : ∀ i : C,
      threshold ≤ (U.filter (fun v => c v = i)).card →
        ∀ w ∈ W, c w ≠ i) :
    ColorCap ((U \ S) ∪ W) c cap := by
  classical
  intro i
  by_cases hheavy : threshold ≤ (U.filter (fun v => c v = i)).card
  · apply (Finset.card_le_card ?_).trans (hcap i)
    intro v hv
    obtain ⟨hv, hcolor⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_union.mp hv with hu | hw
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hcolor⟩
    · exact False.elim (hblocked i hheavy v hw hcolor)
  · have hsub : (((U \ S) ∪ W).filter (fun v => c v = i)) ⊆
        (U.filter (fun v => c v = i)) ∪ (W.filter (fun v => c v = i)) := by
      intro v hv
      obtain ⟨hv, hcolor⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hv with hu | hw
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hcolor⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw, hcolor⟩))
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hb := hbatch i
    omega

theorem pool_card_le {d : Nat} (U : Finset V) (c : V → Fin d) (bound : Nat)
    (hcap : ColorCap U c bound) : U.card ≤ d * bound := by
  classical
  have heq : U.card = ∑ i : Fin d, (U.filter (fun v => c v = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [heq]
  calc
    _ ≤ ∑ _i : Fin d, bound := Finset.sum_le_sum (fun i _ => hcap i)
    _ = d*bound := by simp

theorem palette_capacity_contradiction {d : Nat} (U : Finset V)
    (c : V → Fin d) (bound : Nat) (hcap : ColorCap U c bound)
    (hlarge : d * bound < U.card) : False :=
  (Nat.not_lt_of_le (pool_card_le U c bound hcap)) hlarge

#print axioms pool_step_cap
#print axioms pool_card_le
#print axioms palette_capacity_contradiction

end GeneralPoolCounts
