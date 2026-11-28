import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import PoolNumerics

/-!
Finite covering by independent samples.  No probabilistic or chromatic
conclusion is hidden in a definition: the first theorem is the finite union
bound, and the remaining lemmas translate its output to subsets.
-/

namespace PoolCover

open Finset

variable {Ω C V : Type*} [Fintype Ω] [Fintype C] [Fintype V]

noncomputable def bad (R : Ω → C → Prop) (c : C) : Finset Ω :=
  @Finset.filter Ω (fun x => ¬ R x c) (Classical.decPred _) Finset.univ

noncomputable def good (R : Ω → C → Prop) (c : C) : Finset Ω :=
  @Finset.filter Ω (fun x => R x c) (Classical.decPred _) Finset.univ

@[simp] theorem mem_good {R : Ω → C → Prop} {c : C} {x : Ω} :
    x ∈ good R c ↔ R x c := by
  classical
  simp [good]

theorem exists_cover_of_sum_powers_lt (R : Ω → C → Prop) (Q : ℕ)
    (hbound : (∑ c : C, (bad R c).card ^ Q) < Fintype.card Ω ^ Q) :
    ∃ f : Fin Q → Ω, ∀ c : C, ∃ i, R (f i) c := by
  classical
  let B : C → Finset (Fin Q → Ω) :=
    fun c => Fintype.piFinset (fun _ : Fin Q => bad R c)
  have hcard : ∀ c, (B c).card = (bad R c).card ^ Q := by
    intro c
    exact Fintype.card_piFinset_const _ _
  have hunion : (Finset.univ.biUnion B).card <
      (Finset.univ : Finset (Fin Q → Ω)).card := by
    calc
      _ ≤ ∑ c : C, (B c).card := Finset.card_biUnion_le
      _ = ∑ c : C, (bad R c).card ^ Q := by simp only [hcard]
      _ < Fintype.card Ω ^ Q := hbound
      _ = _ := by simp [Fintype.card_fun]
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨f, ?_⟩
  intro c
  by_contra hn
  apply hf
  apply Finset.mem_biUnion.mpr
  refine ⟨c, Finset.mem_univ _, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hi => hn ⟨i, hi⟩

/-- A convenient integer form of the union-bound input. -/
theorem exists_cover_of_scaled_powers (R : Ω → C → Prop) (Q k : ℕ)
    (hΩ : 0 < Fintype.card Ω)
    (hC : Fintype.card C ≤ 2^k)
    (hpow : ∀ c : C, 2^(k+1) * (bad R c).card^Q ≤ Fintype.card Ω^Q) :
    ∃ f : Fin Q → Ω, ∀ c : C, ∃ i, R (f i) c := by
  apply exists_cover_of_sum_powers_lt
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun c (_ : c ∈ (Finset.univ : Finset C)) => hpow c)
  have hs' : 2^(k+1) * (∑ c : C, (bad R c).card^Q) ≤
      Fintype.card C * Fintype.card Ω^Q := by
    simpa [← Finset.mul_sum] using hs
  have hp : 0 < Fintype.card Ω^Q := pow_pos hΩ _
  have hk : 0 < (2:ℕ)^k := pow_pos (by omega) _
  rw [pow_succ] at hs'
  nlinarith

theorem exists_cover_of_density (R : Ω → C → Prop) (M k : ℕ)
    (hM : 0 < M) (hΩ : 0 < Fintype.card Ω)
    (hC : Fintype.card C ≤ 2^k)
    (hfreq : ∀ c : C, Fintype.card Ω ≤
      M * (good R c).card) :
    ∃ f : Fin (M*(k+1)) → Ω, ∀ c : C, ∃ i, R (f i) c := by
  classical
  apply exists_cover_of_scaled_powers R _ k hΩ hC
  intro c
  apply PoolNumerics.repeated_half_power hM
  have htotal := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Ω)) (fun x => R x c)
  have hcount := hfreq c
  have hpred : M - 1 + 1 = M := by omega
  simp only [Finset.card_univ] at htotal
  have hgood : (Finset.univ.filter (fun x => R x c)) = good R c := by
    ext x
    simp [good]
  have hbad : (Finset.univ.filter (fun x => ¬R x c)) = bad R c := by
    ext x
    simp [bad]
  rw [hgood, hbad] at htotal
  nlinarith

noncomputable def padSample {d : ℕ} (hd : d ≤ Fintype.card V)
    (f : Fin d → V) : Finset V := by
  classical
  exact Classical.choose (Finset.exists_subsuperset_card_eq
    (s := Finset.univ.image f) (t := Finset.univ)
    (Finset.subset_univ _)
    (by simpa using Finset.card_image_le (s := Finset.univ) (f := f))
    (by simpa using hd))

theorem padSample_card {d : ℕ} (hd : d ≤ Fintype.card V) (f : Fin d → V) :
    (padSample hd f).card = d := by
  classical
  exact (Classical.choose_spec (Finset.exists_subsuperset_card_eq
    (s := Finset.univ.image f) (t := Finset.univ)
    (Finset.subset_univ _)
    (by simpa using Finset.card_image_le (s := Finset.univ) (f := f))
    (by simpa using hd))).2.2

theorem mem_padSample {d : ℕ} (hd : d ≤ Fintype.card V) (f : Fin d → V)
    (i : Fin d) : f i ∈ padSample hd f := by
  classical
  apply (Classical.choose_spec (Finset.exists_subsuperset_card_eq
    (s := Finset.univ.image f) (t := Finset.univ)
    (Finset.subset_univ _)
    (by simpa using Finset.card_image_le (s := Finset.univ) (f := f))
    (by simpa using hd))).1
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

noncomputable def prefixWords {k : ℕ} (F : Fin k → Finset V) :
    Finset (Fin k → V) := by
  classical
  exact Finset.univ.biUnion (fun σ : Equiv.Perm (Fin k) =>
    Fintype.piFinset (fun i => F (σ i)))

theorem prefixWords_card_ge {k h : ℕ} (F : Fin k → Finset V)
    (hsize : ∀ i, h ≤ (F i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    k.factorial * h^k ≤ (prefixWords F).card := by
  classical
  let P : Equiv.Perm (Fin k) → Finset (Fin k → V) :=
    fun σ => Fintype.piFinset (fun i => F (σ i))
  have hpdis : ((Finset.univ : Finset (Equiv.Perm (Fin k))) :
      Set (Equiv.Perm (Fin k))).PairwiseDisjoint P := by
    intro σ _ τ _ hστ
    apply Finset.disjoint_left.mpr
    intro f hf hg
    apply hστ
    apply Equiv.ext
    intro i
    by_contra hi
    exact Finset.disjoint_left.mp (hdis (σ i) (τ i) hi)
      (Fintype.mem_piFinset.mp hf i) (Fintype.mem_piFinset.mp hg i)
  have hp : ∀ σ, h^k ≤ (P σ).card := by
    intro σ
    dsimp [P]
    rw [Fintype.card_piFinset]
    calc
      h^k = ∏ i : Fin k, h := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hsize (σ i))
  calc
    k.factorial * h^k = ∑ _σ : Equiv.Perm (Fin k), h^k := by
      simp [Fintype.card_perm]
    _ ≤ ∑ σ : Equiv.Perm (Fin k), (P σ).card :=
      Finset.sum_le_sum (fun σ _ => hp σ)
    _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion hpdis).symm
    _ = _ := rfl

theorem prefixWords_hits {k : ℕ} (F : Fin k → Finset V)
    {f : Fin k → V} (hf : f ∈ prefixWords F) :
    ∀ j : Fin k, ∃ i, f i ∈ F j := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp hf
  intro j
  refine ⟨σ.symm j, ?_⟩
  have := Fintype.mem_piFinset.mp hσ (σ.symm j)
  simpa using this

/-- Count full words whose values meet every one of k disjoint large sets. -/
theorem fullWords_card_ge {k t h : ℕ} (F : Fin k → Finset V)
    (hsize : ∀ i, h ≤ (F i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    k.factorial * h^k * Fintype.card V^t ≤
      (good (fun f : Fin (k+t) → V => fun _ : Unit =>
        ∀ j : Fin k, ∃ i, f i ∈ F j) ()).card := by
  classical
  let A := prefixWords F
  let T : Finset (Fin t → V) := Finset.univ
  have hinj : Function.Injective
      (fun p : (Fin k → V) × (Fin t → V) => Fin.append p.1 p.2) := by
    intro a b hab
    apply Prod.ext
    · funext i
      have := congrFun hab (Fin.castAdd t i)
      simpa only [Fin.append_left] using this
    · funext i
      have := congrFun hab (Fin.natAdd k i)
      simpa only [Fin.append_right] using this
  have hmap : Set.MapsTo
      (fun p : (Fin k → V) × (Fin t → V) => Fin.append p.1 p.2)
      (↑(A ×ˢ T))
      (↑(good (fun f : Fin (k+t) → V => fun _ : Unit =>
        ∀ j : Fin k, ∃ i, f i ∈ F j) ())) := by
    intro p hp
    obtain ⟨hpa, _⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_coe, good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    obtain ⟨i, hi⟩ := prefixWords_hits F hpa j
    refine ⟨Fin.castAdd t i, ?_⟩
    simpa only [Fin.append_left] using hi
  calc
    k.factorial * h^k * Fintype.card V^t ≤ A.card * T.card := by
      simpa [T, Fintype.card_fun] using
        Nat.mul_le_mul_right (Fintype.card V^t) (prefixWords_card_ge F hsize hdis)
    _ = (A ×ˢ T).card := (Finset.card_product _ _).symm
    _ ≤ _ := Finset.card_le_card_of_injOn _ hmap (hinj.injOn)

theorem fullWords_card_ge_of_le {k d h : ℕ} (hk : k ≤ d)
    (F : Fin k → Finset V)
    (hsize : ∀ i, h ≤ (F i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    k.factorial * h^k * Fintype.card V^(d-k) ≤
      (good (fun f : Fin d → V => fun _ : Unit =>
        ∀ j : Fin k, ∃ i, f i ∈ F j) ()).card := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [Nat.add_sub_cancel_left] using fullWords_card_ge (t := t) F hsize hdis

def colorFiber {d : ℕ} (c : V → Fin d) (a : Fin d) : Finset V :=
  Finset.univ.filter (fun v => c v = a)

def HitsHeavy {d : ℕ} (f : Fin d → V) (c : V → Fin d) : Prop :=
  ∀ a : Fin d, 2*d ≤ (colorFiber c a).card → ∃ i, c (f i) = a

/-- The density estimate is proved from disjoint color classes, not assumed. -/
theorem heavy_sample_density {d : ℕ} (hn : Fintype.card V ≤ 4*d^2)
    (c : V → Fin d) :
    Fintype.card (Fin d → V) ≤ 8^d * (good HitsHeavy c).card := by
  classical
  let H := {a : Fin d // 2*d ≤ (colorFiber c a).card}
  let k := Fintype.card H
  let e : Fin k ≃ H := (Fintype.equivFin H).symm
  let F : Fin k → Finset V := fun i => colorFiber c (e i).val
  have hk : k ≤ d := by
    simpa [k, H] using Fintype.card_subtype_le
      (fun a : Fin d => 2*d ≤ (colorFiber c a).card)
  have hsize : ∀ i, 2*d ≤ (F i).card := fun i => (e i).property
  have hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    have hi : c v = (e i).val := (Finset.mem_filter.mp hvi).2
    have hj : c v = (e j).val := (Finset.mem_filter.mp hvj).2
    apply hij
    apply e.injective
    exact Subtype.ext (hi.symm.trans hj)
  have hcount : k.factorial * (2*d)^k * Fintype.card V^(d-k) ≤
      (good (fun f : Fin d → V => fun _ : Unit =>
        ∀ j : Fin k, ∃ i, f i ∈ F j) ()).card :=
    fullWords_card_ge_of_le hk F hsize hdis
  have hsubset : good (fun f : Fin d → V => fun _ : Unit =>
      ∀ j : Fin k, ∃ i, f i ∈ F j) () ⊆ good HitsHeavy c := by
    intro f hf
    have hmeet : ∀ j : Fin k, ∃ i, f i ∈ F j := mem_good.mp hf
    apply mem_good.mpr
    intro a ha
    let x : H := ⟨a, ha⟩
    obtain ⟨i, hi⟩ := hmeet (e.symm x)
    refine ⟨i, ?_⟩
    have hh : c (f i) = (e (e.symm x)).val := (Finset.mem_filter.mp hi).2
    simpa [x] using hh
  calc
    Fintype.card (Fin d → V) = Fintype.card V^d := by simp
    _ ≤ 8^d * (k.factorial * (2*d)^k * Fintype.card V^(d-k)) :=
      PoolNumerics.sample_density_bound d k _ hk hn
    _ ≤ 8^d * (good (fun f : Fin d → V => fun _ : Unit =>
        ∀ j : Fin k, ∃ i, f i ∈ F j) ()).card := Nat.mul_le_mul_left _ hcount
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsubset)

/-- A uniform, color-independent family of d-subsets hitting all heavy colors. -/
theorem exists_heavy_cover_full (d : ℕ) (hd : 0 < d)
    (hnlo : d ≤ Fintype.card V) (hnhi : Fintype.card V ≤ 4*d^2) :
    ∃ select : Fin ((4*d^3+1)*8^d) → Finset V,
      (∀ b, (select b).card = d) ∧
      ∀ c : V → Fin d, ∃ b, ∀ a : Fin d,
        2*d ≤ (Finset.univ.filter (fun v => c v = a)).card →
        ∃ v ∈ select b, c v = a := by
  classical
  have hΩ : 0 < Fintype.card (Fin d → V) := by
    simpa using pow_pos (lt_of_lt_of_le hd hnlo) d
  have hC : Fintype.card (V → Fin d) ≤ 2^(4*d^3) := by
    calc
      Fintype.card (V → Fin d) = d^Fintype.card V := by simp
      _ ≤ (2^d)^Fintype.card V :=
        Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = 2^(d*Fintype.card V) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (by nlinarith [Nat.mul_le_mul_left d hnhi])
  have hcover := exists_cover_of_density
    (Ω := Fin d → V) (C := V → Fin d) HitsHeavy (8^d) (4*d^3)
    (pow_pos (by decide) _) hΩ hC (heavy_sample_density hnhi)
  rw [Nat.mul_comm (8^d)] at hcover
  obtain ⟨f, hf⟩ := hcover
  refine ⟨fun b => padSample hnlo (f b), ?_, ?_⟩
  · intro b
    exact padSample_card hnlo (f b)
  · intro c
    obtain ⟨b, hb⟩ := hf c
    refine ⟨b, ?_⟩
    intro a ha
    obtain ⟨i, hi⟩ := hb a ha
    exact ⟨f b i, mem_padSample hnlo (f b) i, hi⟩

#print axioms exists_cover_of_sum_powers_lt
#print axioms exists_cover_of_scaled_powers
#print axioms padSample_card
#print axioms exists_cover_of_density
#print axioms fullWords_card_ge
#print axioms heavy_sample_density
#print axioms exists_heavy_cover_full

end PoolCover
