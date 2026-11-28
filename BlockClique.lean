import BlockAttachment
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Clique preservation for actual parallel attachments.
No graph is identified with a quotient and no clique bound is assumed
for the output.  All external neighborhoods are independent. -/

namespace BlockAttachment

private theorem clique_card_lt {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (n : Nat) (hG : G.CliqueFree n)
    (A : Finset V) (hA : G.IsClique (A : Set V)) : A.card < n := by
  by_contra hn
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt hn)
  exact hG B ⟨hA.subset hBA, hBcard⟩

theorem attach_cliqueFree {V W K : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableEq K]
    (G : SimpleGraph V) (H : K → SimpleGraph W) (S : K → Finset V)
    (r : Nat) (hG : G.CliqueFree (r+1))
    (hH : ∀ i, (H i).CliqueFree r)
    (hS : ∀ i, Independent G (S i)) :
    (attach G H S).CliqueFree (r+1) := by
  classical
  intro C hC
  let A : Finset V := Finset.univ.filter (fun u => old u ∈ C)
  have hA : G.IsClique (A : Set V) := by
    intro u hu v hv huv
    have huC : old u ∈ C := (Finset.mem_filter.mp hu).2
    have hvC : old v ∈ C := (Finset.mem_filter.mp hv).2
    exact hC.isClique huC hvC (old_injective.ne huv)
  by_cases hfresh : ∃ i : K, ∃ w : W, fresh i w ∈ C
  · obtain ⟨i, w, hw⟩ := hfresh
    let B : Finset W := Finset.univ.filter (fun v => fresh i v ∈ C)
    have hB : (H i).IsClique (B : Set W) := by
      intro u hu v hv huv
      have huC : fresh i u ∈ C := (Finset.mem_filter.mp hu).2
      have hvC : fresh i v ∈ C := (Finset.mem_filter.mp hv).2
      exact (hC.isClique huC hvC ((fresh_injective i).ne huv)).2
    have hBcard := clique_card_lt (H i) r (hH i) B hB
    have hAS : A ⊆ S i := by
      intro u hu
      have huC : old u ∈ C := (Finset.mem_filter.mp hu).2
      exact hC.isClique huC hw (by simp [old, fresh])
    have hAcard : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      by_contra hne
      exact hS i u (hAS hu) v (hAS hv) (hA hu hv hne)
    have hsubset : C ⊆ A.image old ∪ B.image (fresh i) := by
      intro x hx
      cases x with
      | inl u =>
        apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      | inr p =>
        obtain ⟨j, v⟩ := p
        have hji : j = i := by
          by_cases heq : (fresh j v : V ⊕ (K × W)) = fresh i w
          · exact (Prod.mk.inj (Sum.inr.inj heq)).1
          · exact (hC.isClique hx hw heq).1
        subst j
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hcard : C.card ≤ A.card + B.card := by
      calc
        C.card ≤ (A.image old ∪ B.image (fresh i)).card := Finset.card_le_card hsubset
        _ ≤ (A.image old).card + (B.image (fresh i)).card := Finset.card_union_le _ _
        _ = A.card + B.card := by
          rw [Finset.card_image_of_injective _ old_injective,
            Finset.card_image_of_injective _ (fresh_injective i)]
    have hc := hC.card_eq
    omega
  · have hsubset : C ⊆ A.image old := by
      intro x hx
      cases x with
      | inl u =>
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      | inr p => exact (hfresh ⟨p.1, p.2, hx⟩).elim
    have hcard : C.card ≤ A.card := by
      calc
        C.card ≤ (A.image old).card := Finset.card_le_card hsubset
        _ = A.card := Finset.card_image_of_injective _ old_injective
    have halt := clique_card_lt G (r+1) hG A hA
    have hc := hC.card_eq
    omega

#print axioms attach_cliqueFree

end BlockAttachment
