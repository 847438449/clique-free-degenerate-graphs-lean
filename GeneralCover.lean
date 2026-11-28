import CoveringFamily

/-! A parameterized version of the known finite density-covering argument.
The number of heavy classes, the sample length, and the degree budget are
separate parameters.  This file does not assert a new graph construction. -/

namespace GeneralCover

open Finset

variable {V : Type*} [Fintype V]

def fiber {q : Nat} (c : V → Fin q) (a : Fin q) : Finset V :=
  Finset.univ.filter (fun v => c v = a)

abbrev Heavy {q : Nat} (h : Nat) (c : V → Fin q) :=
  {a : Fin q // h ≤ (fiber c a).card}

def Good {q s : Nat} (h : Nat) (f : Fin s → V) (c : V → Fin q) : Prop :=
  Fintype.card (Heavy h c) ≤ s →
    ∀ a : Fin q, h ≤ (fiber c a).card → ∃ i, c (f i) = a

theorem density_numerics (D s k h n : Nat) (hk : k ≤ s) (hkD : k ≤ D)
    (hn : n ≤ 2 * D * h) :
    n ^ s ≤ 8 ^ D * (k.factorial * h ^ k * n ^ (s-k)) := by
  calc
    n ^ s = n ^ k * n ^ (s-k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
    _ ≤ (2*D*h)^k * n^(s-k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn k)
    _ = ((2*D)^k * h^k) * n^(s-k) := by rw [Nat.mul_pow]
    _ ≤ ((8^D*k.factorial) * h^k) * n^(s-k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (PoolNumerics.partial_pow_le_eight_pow_mul_factorial D k hkD))
    _ = _ := by ring

theorem density (D s h q : Nat) (hsD : s ≤ D)
    (hn : Fintype.card V ≤ 2*D*h) (c : V → Fin q) :
    Fintype.card (Fin s → V) ≤ 8^D * (PoolCover.good (Good (s := s) h) c).card := by
  classical
  by_cases hk : Fintype.card (Heavy h c) ≤ s
  · let k := Fintype.card (Heavy h c)
    let e : Fin k ≃ Heavy h c := (Fintype.equivFin _).symm
    let F : Fin k → Finset V := fun i => fiber c (e i).val
    have hsize : ∀ i, h ≤ (F i).card := fun i => (e i).property
    have hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      have hi : c v = (e i).val := (Finset.mem_filter.mp hvi).2
      have hj : c v = (e j).val := (Finset.mem_filter.mp hvj).2
      exact hij (e.injective (Subtype.ext (hi.symm.trans hj)))
    have hcount := PoolCover.fullWords_card_ge_of_le hk F hsize hdis
    have hsubset : PoolCover.good (fun f : Fin s → V => fun _ : Unit =>
        ∀ j : Fin k, ∃ i, f i ∈ F j) () ⊆ PoolCover.good (Good (s := s) h) c := by
      intro f hf
      have hmeet := PoolCover.mem_good.mp hf
      apply PoolCover.mem_good.mpr
      intro _ a ha
      let x : Heavy h c := ⟨a, ha⟩
      obtain ⟨i, hi⟩ := hmeet (e.symm x)
      refine ⟨i, ?_⟩
      have hh : c (f i) = (e (e.symm x)).val := (Finset.mem_filter.mp hi).2
      simpa [x] using hh
    calc
      Fintype.card (Fin s → V) = Fintype.card V^s := by simp
      _ ≤ 8^D * (k.factorial*h^k*Fintype.card V^(s-k)) :=
        density_numerics D s k h _ hk (hk.trans hsD) hn
      _ ≤ 8^D * (PoolCover.good (fun f : Fin s → V => fun _ : Unit =>
          ∀ j : Fin k, ∃ i, f i ∈ F j) ()).card := Nat.mul_le_mul_left _ hcount
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsubset)
  · have heq : PoolCover.good (Good (s := s) h) c = Finset.univ := by
      ext f
      simp [PoolCover.good, Good, hk]
    rw [heq, Finset.card_univ]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem exists_cover (D s h q : Nat) (hsD : s ≤ D)
    (hnlo : s ≤ Fintype.card V) (hnpos : 0 < Fintype.card V)
    (hnhi : Fintype.card V ≤ 2*D*h) :
    ∃ select : Fin (8^D * (q * Fintype.card V + 1)) → Finset V,
      (∀ b, (select b).card = s) ∧
      ∀ c : V → Fin q, Fintype.card (Heavy h c) ≤ s →
        ∃ b, ∀ a : Fin q, h ≤ (fiber c a).card →
          ∃ v ∈ select b, c v = a := by
  classical
  have hC : Fintype.card (V → Fin q) ≤ 2^(q*Fintype.card V) := by
    calc
      _ = q^Fintype.card V := by simp
      _ ≤ (2^q)^Fintype.card V := Nat.pow_le_pow_left
        (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = _ := (pow_mul _ _ _).symm
  obtain ⟨f, hf⟩ := PoolCover.exists_cover_of_density (Good (s := s) h) (8^D)
    (q*Fintype.card V) (by positivity)
    (by simpa using pow_pos hnpos s) hC (density D s h q hsD hnhi)
  refine ⟨fun b => PoolCover.padSample hnlo (f b),
    fun b => PoolCover.padSample_card hnlo (f b), ?_⟩
  intro c hk
  obtain ⟨b, hb⟩ := hf c
  refine ⟨b, ?_⟩
  intro a ha
  obtain ⟨i, hi⟩ := hb hk a ha
  exact ⟨f b i, PoolCover.mem_padSample hnlo (f b) i, hi⟩

#print axioms density_numerics
#print axioms density
#print axioms exists_cover

theorem heavy_count_mul_le (h q : Nat) (c : V → Fin q) :
    Fintype.card (Heavy h c) * h ≤ Fintype.card V := by
  classical
  let F : Heavy h c → Finset V := fun a => fiber c a.val
  have hdis : ((Finset.univ : Finset (Heavy h c)) : Set (Heavy h c)).PairwiseDisjoint F := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    apply hab
    exact Subtype.ext ((Finset.mem_filter.mp hva).2.symm.trans
      (Finset.mem_filter.mp hvb).2)
  calc
    Fintype.card (Heavy h c) * h = ∑ _a : Heavy h c, h := by simp
    _ ≤ ∑ a : Heavy h c, (F a).card := Finset.sum_le_sum (fun a _ => a.property)
    _ = (Finset.univ.biUnion F).card := (Finset.card_biUnion hdis).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

theorem normalize_colors {C : Type*} (c : V → C) :
    ∃ code : V → Fin (Fintype.card V), ∀ u v, code u = code v ↔ c u = c v := by
  classical
  let R : Finset C := Finset.univ.image c
  have hR : Fintype.card R ≤ Fintype.card V := by
    simpa [R] using Finset.card_image_le (s := (Finset.univ : Finset V)) (f := c)
  let lift : V → R := fun v => ⟨c v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  refine ⟨fun v => Fin.castLE hR (e (lift v)), ?_⟩
  intro u v
  constructor
  · intro hcode
    have heval : (e (lift u)).val = (e (lift v)).val :=
      congrArg (fun z : Fin (Fintype.card V) => z.val) hcode
    have he : e (lift u) = e (lift v) := Fin.ext heval
    exact congrArg Subtype.val (e.injective he)
  · intro huv
    have hl : lift u = lift v := Subtype.ext huv
    exact congrArg (fun z : R => Fin.castLE hR (e z)) hl

noncomputable def fiberAny {C : Type*} (c : V → C) (a : C) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => c v = a)

/-- Universal over color sets, with the family fixed before the coloring.
This is a standard density-covering corollary, used as an auxiliary fact. -/
theorem exists_palette_free_cover (s h : Nat) (hh : 0 < h)
    (hnlo : s ≤ Fintype.card V) (hnpos : 0 < Fintype.card V)
    (hnhi : Fintype.card V ≤ s*h) :
    ∃ select : Fin (8^s * (Fintype.card V * Fintype.card V + 1)) → Finset V,
      (∀ b, (select b).card = s) ∧
      ∀ (C : Type*) (c : V → C), ∃ b,
        ∀ a : C, h ≤ (fiberAny c a).card →
          ∃ v ∈ select b, c v = a := by
  classical
  obtain ⟨select, hcard, hcover⟩ := exists_cover s s h (Fintype.card V)
    (Nat.le_refl _) hnlo hnpos (by nlinarith)
  refine ⟨select, hcard, ?_⟩
  intro C c
  obtain ⟨code, hcode⟩ := normalize_colors c
  have hk : Fintype.card (Heavy h code) ≤ s := by
    have hmul := heavy_count_mul_le h (Fintype.card V) code
    nlinarith
  obtain ⟨b, hb⟩ := hcover code hk
  refine ⟨b, ?_⟩
  intro a ha
  have hnon : (fiberAny c a).Nonempty :=
    Finset.card_pos.mp (hh.trans_le ha)
  obtain ⟨v, hv⟩ := hnon
  have hva : c v = a := (Finset.mem_filter.mp hv).2
  have heq : fiber code (code v) = fiberAny c a := by
    ext w
    simp [fiber, fiberAny, hcode, hva]
  have hlarge : h ≤ (fiber code (code v)).card := by rw [heq]; exact ha
  obtain ⟨w, hw, hwv⟩ := hb (code v) hlarge
  exact ⟨w, hw, ((hcode w v).mp hwv).trans hva⟩

#print axioms heavy_count_mul_le
#print axioms normalize_colors
#print axioms exists_palette_free_cover

end GeneralCover
