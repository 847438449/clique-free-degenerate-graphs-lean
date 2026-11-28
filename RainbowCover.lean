import GeneralCover

/-! A fixed-size terminal family: with at least p heavy classes, some p-set
is rainbow.  The proof counts ordered samples and uses the standard finite
covering lemma.  This is an auxiliary tool for the proposed larger recursion. -/

namespace RainbowCover

open Finset

variable {V : Type*} [Fintype V]

def Good {q p : Nat} (h : Nat) (f : Fin p → V) (c : V → Fin q) : Prop :=
  p ≤ Fintype.card (GeneralCover.Heavy h c) →
    Function.Injective (fun i => c (f i))

theorem density (D p h q : Nat) (hpD : p ≤ D)
    (hn : Fintype.card V ≤ 2*D*h) (c : V → Fin q) :
    Fintype.card (Fin p → V) ≤ 8^D * (PoolCover.good (Good (p := p) h) c).card := by
  classical
  by_cases hp : p ≤ Fintype.card (GeneralCover.Heavy h c)
  · let e : Fin p ↪ GeneralCover.Heavy h c :=
      (Function.Embedding.nonempty_of_card_le (by simpa using hp)).some
    let F : Fin p → Finset V := fun i => GeneralCover.fiber c (e i).val
    have hsize : ∀ i, h ≤ (F i).card := fun i => (e i).property
    have hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      exact hij (e.injective (Subtype.ext ((Finset.mem_filter.mp hvi).2.symm.trans
        (Finset.mem_filter.mp hvj).2)))
    have hsub : PoolCover.prefixWords F ⊆ PoolCover.good (Good (p := p) h) c := by
      intro f hf
      obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp hf
      apply PoolCover.mem_good.mpr
      intro _ i j hij
      have hi : c (f i) = (e (σ i)).val :=
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hσ i)).2
      have hj : c (f j) = (e (σ j)).val :=
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hσ j)).2
      exact σ.injective (e.injective (Subtype.ext (hi.symm.trans (hij.trans hj))))
    have hnum : Fintype.card V^p ≤ 8^D * (p.factorial*h^p) := by
      simpa only [Nat.sub_self, pow_zero, Nat.mul_one] using
        GeneralCover.density_numerics D p p h (Fintype.card V) (Nat.le_refl _) hpD hn
    calc
      Fintype.card (Fin p → V) = Fintype.card V^p := by simp
      _ ≤ 8^D * (p.factorial*h^p) := hnum
      _ ≤ 8^D * (PoolCover.prefixWords F).card :=
        Nat.mul_le_mul_left _ (PoolCover.prefixWords_card_ge F hsize hdis)
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
  · have heq : PoolCover.good (Good (p := p) h) c = Finset.univ := by
      ext f
      simp [PoolCover.good, Good, hp]
    rw [heq, Finset.card_univ]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem exists_cover (D p h q : Nat) (hpD : p ≤ D)
    (hnlo : p ≤ Fintype.card V) (hnpos : 0 < Fintype.card V)
    (hnhi : Fintype.card V ≤ 2*D*h) :
    ∃ select : Fin (8^D * (q*Fintype.card V+1)) → Finset V,
      (∀ b, (select b).card = p) ∧
      ∀ c : V → Fin q, p ≤ Fintype.card (GeneralCover.Heavy h c) →
        ∃ b, ((select b).image c).card = p := by
  classical
  have hC : Fintype.card (V → Fin q) ≤ 2^(q*Fintype.card V) := by
    calc
      _ = q^Fintype.card V := by simp
      _ ≤ (2^q)^Fintype.card V := Nat.pow_le_pow_left
        (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = _ := (pow_mul _ _ _).symm
  obtain ⟨f, hf⟩ := PoolCover.exists_cover_of_density (Good (p := p) h) (8^D)
    (q*Fintype.card V) (by positivity)
    (by simpa using pow_pos hnpos p) hC (density D p h q hpD hnhi)
  refine ⟨fun b => PoolCover.padSample hnlo (f b),
    fun b => PoolCover.padSample_card hnlo (f b), ?_⟩
  intro c hp
  obtain ⟨b, hb⟩ := hf c
  refine ⟨b, Nat.le_antisymm ?_ ?_⟩
  · exact (Finset.card_image_le).trans_eq (PoolCover.padSample_card hnlo (f b))
  · let g : Fin p → ↥((PoolCover.padSample hnlo (f b)).image c) :=
      fun i => ⟨c (f b i), Finset.mem_image.mpr
        ⟨f b i, PoolCover.mem_padSample hnlo (f b) i, rfl⟩⟩
    have hinj : Function.Injective g := by
      intro i j hij
      exact hb hp (congrArg Subtype.val hij)
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective g hinj

#print axioms density
#print axioms exists_cover

end RainbowCover
