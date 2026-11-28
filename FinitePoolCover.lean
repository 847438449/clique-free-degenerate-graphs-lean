import GeneralCover

/-! Transfer the palette-free covering theorem to a finite pool in an
arbitrary ambient vertex type.  This is a general finite-set lemma, not an
assumption about a graph that has yet to be constructed. -/

universe u v

namespace FinitePoolCover

noncomputable def colorCount {V : Type u} {C : Type v} (J : Finset V) (c : V → C) (a : C) : Nat := by
  classical
  exact (J.filter (fun v => c v = a)).card

theorem colorCount_image {V W C : Type*} [DecidableEq W] (J : Finset V) (f : V → W)
    (hf : Function.Injective f) (c : W → C) (a : C) :
    colorCount (J.image f) c a = colorCount J (fun v => c (f v)) a := by
  classical
  unfold colorCount
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ hf

theorem subtype_fiber_card {V : Type u} {C : Type v} (J : Finset V) (c : V → C) (a : C) :
    (GeneralCover.fiberAny (fun v : J => c v.val) a).card = colorCount J c a := by
  classical
  apply Finset.card_bij (fun v _ => v.val)
  · intro v hv
    exact Finset.mem_filter.mpr ⟨v.property, (Finset.mem_filter.mp hv).2⟩
  · intro v _ w _ hvw
    exact Subtype.ext hvw
  · intro v hv
    obtain ⟨hvJ, hvc⟩ := Finset.mem_filter.mp hv
    refine ⟨⟨v, hvJ⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩

theorem exists_cover_on_pool {V : Type u} (J : Finset V) (s h j : Nat)
    (hcard : J.card = j) (hh : 0 < h) (hsj : s ≤ j)
    (hj : 0 < j) (hupper : j ≤ s*h) :
    ∃ pick : Fin (8^s * (j*j+1)) → Finset V,
      (∀ b, pick b ⊆ J) ∧ (∀ b, (pick b).card = s) ∧
      ∀ (C : Type v) (c : V → C), ∃ b,
        ∀ a : C, h ≤ colorCount J c a → ∃ v ∈ pick b, c v = a := by
  classical
  have hcoecard : Fintype.card J = j := by simpa using hcard
  obtain ⟨choose, hsize, hcover⟩ :=
    GeneralCover.exists_palette_free_cover.{u,v} (V := J) s h hh
      (by simpa [hcoecard] using hsj)
      (by simpa [hcoecard] using hj)
      (by simpa [hcoecard] using hupper)
  have hex : ∃ pick : Fin (8^s * (Fintype.card J * Fintype.card J+1)) → Finset V,
      (∀ b, pick b ⊆ J) ∧ (∀ b, (pick b).card = s) ∧
      ∀ (C : Type v) (c : V → C), ∃ b,
        ∀ a : C, h ≤ colorCount J c a → ∃ v ∈ pick b, c v = a := by
    refine ⟨fun b => (choose b).image Subtype.val, ?_, ?_, ?_⟩
    · intro b v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact w.property
    · intro b
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hsize b
    · intro C c
      obtain ⟨b, hb⟩ := hcover C (fun v : J => c v.val)
      refine ⟨b, ?_⟩
      intro a ha
      obtain ⟨v, hv, hva⟩ := hb a (by simpa [subtype_fiber_card] using ha)
      exact ⟨v.val, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hva⟩
  rw [hcoecard] at hex
  exact hex

#print axioms subtype_fiber_card
#print axioms exists_cover_on_pool

end FinitePoolCover
