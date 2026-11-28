import CoveringFamily
import PoolGraph
import PoolSize

/-!
The interface between the finite covering lemma and the actual graph.
The selection on every pool is constructed here, not postulated.
-/
namespace PoolInstantiation

open PoolGraph

theorem exists_heavy_cover_finset {V : Type*} [DecidableEq V]
    (d : Nat) (hd : 0 < d) (U : Finset V)
    (hlo : d ≤ U.card) (hhi : U.card ≤ 4 * d ^ 2) :
    ∃ F : Fin (PoolSize.branching d) → Finset V,
      (∀ b, F b ⊆ U) ∧ (∀ b, (F b).card = d) ∧
      ∀ c : V → Fin d, ∃ b, ∀ k : Fin d,
        2 * d ≤ (U.filter (fun v => c v = k)).card →
          ∃ v ∈ F b, c v = k := by
  classical
  have hlo' : d ≤ Fintype.card U := by simpa using hlo
  have hhi' : Fintype.card U ≤ 4 * d ^ 2 := by simpa using hhi
  obtain ⟨F, hcard, hcover⟩ :=
    PoolCover.exists_heavy_cover_full (V := U) d hd hlo' hhi'
  refine ⟨fun b => (F b).image Subtype.val, ?_, ?_, ?_⟩
  · intro b v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact u.property
  · intro b
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard b]
  · intro c
    obtain ⟨b, hb⟩ := hcover (fun u => c u.val)
    refine ⟨b, ?_⟩
    intro k hk
    have heq : ((Finset.univ : Finset U).filter (fun u => c u.val = k)).card =
        (U.filter (fun v => c v = k)).card := by
      apply Finset.card_bij (fun u _ => u.val)
      · intro u hu
        exact Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro v hv
        obtain ⟨hv, hcv⟩ := Finset.mem_filter.mp hv
        refine ⟨⟨v, hv⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩
    have hk' : 2 * d ≤ ((Finset.univ : Finset U).filter (fun u => c u.val = k)).card := by
      rw [heq]
      exact hk
    obtain ⟨u, hu, huc⟩ := hb k hk'
    exact ⟨u.val, Finset.mem_image.mpr ⟨u, hu, rfl⟩, huc⟩

theorem exists_selection (d : Nat) (hd : 0 < d) (T : Nat) :
    ∃ S : Selection d (PoolSize.branching d) T, S.CoversHeavyColors := by
  classical
  let V := Vertex d (PoolSize.branching d) T
  have hfamily : ∀ U : Finset V, ∃ F : Fin (PoolSize.branching d) → Finset V,
      (∀ b, F b ⊆ U) ∧
      (∀ b, d ≤ U.card → (F b).card = d) ∧
      (d ≤ U.card → U.card ≤ 4 * d ^ 2 →
        ∀ c : V → Fin d, ∃ b, ∀ k : Fin d,
          2 * d ≤ (U.filter (fun v => c v = k)).card →
            ∃ v ∈ F b, c v = k) := by
    intro U
    by_cases hlo : d ≤ U.card
    · by_cases hhi : U.card ≤ 4 * d ^ 2
      · obtain ⟨F, hsub, hcard, hcover⟩ := exists_heavy_cover_finset d hd U hlo hhi
        exact ⟨F, hsub, fun b _ => hcard b, fun _ _ => hcover⟩
      · obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq hlo
        refine ⟨fun _ => A, fun _ => hAU, fun _ _ => hA, ?_⟩
        intro _ hbound
        exact False.elim (hhi hbound)
    · refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, ?_, ?_⟩
      · intro b hb
        exact False.elim (hlo hb)
      · intro hb
        exact False.elim (hlo hb)
  let S : Selection d (PoolSize.branching d) T := {
    pick := fun U => Classical.choose (hfamily U)
    subset := fun U => (Classical.choose_spec (hfamily U)).1
    card := fun U => (Classical.choose_spec (hfamily U)).2.1 }
  refine ⟨S, ?_⟩
  intro U hlo hhi c
  exact (Classical.choose_spec (hfamily U)).2.2 hlo hhi c

#print axioms exists_heavy_cover_finset
#print axioms exists_selection

end PoolInstantiation
