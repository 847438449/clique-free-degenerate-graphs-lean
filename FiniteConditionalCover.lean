import FinitePoolCover
import RainbowCover

/-! Conditional hitting and rainbow families on a finite pool within an
arbitrary ambient type.  The family is chosen before the ambient coloring. -/

universe u

namespace FiniteConditionalCover

open FinitePoolCover

noncomputable def heavyCount {V : Type u} {q : Nat}
    (J : Finset V) (c : V → Fin q) (h : Nat) : Nat := by
  classical
  exact Fintype.card {a : Fin q // h ≤ colorCount J c a}

theorem subtype_fiber_card_fin {V : Type u} {q : Nat}
    (J : Finset V) (c : V → Fin q) (a : Fin q) :
    (GeneralCover.fiber (fun v : J => c v.val) a).card = colorCount J c a := by
  classical
  simpa only [GeneralCover.fiber, GeneralCover.fiberAny] using subtype_fiber_card J c a

theorem subtype_heavy_card {V : Type u} {q : Nat}
    (J : Finset V) (c : V → Fin q) (h : Nat) :
    Fintype.card (GeneralCover.Heavy h (fun v : J => c v.val)) = heavyCount J c h := by
  classical
  unfold GeneralCover.Heavy heavyCount
  simp_rw [subtype_fiber_card_fin]

theorem exists_growth_on_pool {V : Type u} (J : Finset V) (D s h q j : Nat)
    (hcard : J.card = j) (hsD : s ≤ D) (hsj : s ≤ j)
    (hj : 0 < j) (hupper : j ≤ 2*D*h) :
    ∃ pick : Fin (8^D * (q*j+1)) → Finset V,
      (∀ b, pick b ⊆ J) ∧ (∀ b, (pick b).card = s) ∧
      ∀ c : V → Fin q, heavyCount J c h ≤ s →
        ∃ b, ∀ a : Fin q, h ≤ colorCount J c a → ∃ v ∈ pick b, c v = a := by
  classical
  have hj' : Fintype.card J = j := by simpa using hcard
  obtain ⟨choose, hsize, hcover⟩ := GeneralCover.exists_cover (V := J) D s h q hsD
    (by simpa [hj'] using hsj) (by simpa [hj'] using hj) (by simpa [hj'] using hupper)
  have hex : ∃ pick : Fin (8^D * (q*Fintype.card J+1)) → Finset V,
      (∀ b, pick b ⊆ J) ∧ (∀ b, (pick b).card = s) ∧
      ∀ c : V → Fin q, heavyCount J c h ≤ s →
        ∃ b, ∀ a : Fin q, h ≤ colorCount J c a → ∃ v ∈ pick b, c v = a := by
    refine ⟨fun b => (choose b).image Subtype.val, ?_, ?_, ?_⟩
    · intro b v hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact v.property
    · intro b
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hsize b
    · intro c hc
      obtain ⟨b, hb⟩ := hcover (fun v : J => c v.val)
        (by simpa only [subtype_heavy_card] using hc)
      refine ⟨b, ?_⟩
      intro a ha
      obtain ⟨v, hv, hva⟩ := hb a (by simpa only [subtype_fiber_card_fin] using ha)
      exact ⟨v.val, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hva⟩
  rw [hj'] at hex
  exact hex

theorem exists_rainbow_on_pool {V : Type u} (J : Finset V) (D p h q j : Nat)
    (hcard : J.card = j) (hpD : p ≤ D) (hpj : p ≤ j)
    (hj : 0 < j) (hupper : j ≤ 2*D*h) :
    ∃ pick : Fin (8^D * (q*j+1)) → Finset V,
      (∀ b, pick b ⊆ J) ∧ (∀ b, (pick b).card = p) ∧
      ∀ c : V → Fin q, p ≤ heavyCount J c h →
        ∃ b, ((pick b).image c).card = p := by
  classical
  have hj' : Fintype.card J = j := by simpa using hcard
  obtain ⟨choose, hsize, hcover⟩ := RainbowCover.exists_cover (V := J) D p h q hpD
    (by simpa [hj'] using hpj) (by simpa [hj'] using hj) (by simpa [hj'] using hupper)
  have hex : ∃ pick : Fin (8^D * (q*Fintype.card J+1)) → Finset V,
      (∀ b, pick b ⊆ J) ∧ (∀ b, (pick b).card = p) ∧
      ∀ c : V → Fin q, p ≤ heavyCount J c h →
        ∃ b, ((pick b).image c).card = p := by
    refine ⟨fun b => (choose b).image Subtype.val, ?_, ?_, ?_⟩
    · intro b v hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact v.property
    · intro b
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hsize b
    · intro c hc
      obtain ⟨b, hb⟩ := hcover (fun v : J => c v.val)
        (by simpa only [subtype_heavy_card] using hc)
      exact ⟨b, by simpa only [Finset.image_image, Function.comp_def] using hb⟩
  rw [hj'] at hex
  exact hex

#print axioms subtype_heavy_card
#print axioms exists_growth_on_pool
#print axioms exists_rainbow_on_pool

end FiniteConditionalCover
