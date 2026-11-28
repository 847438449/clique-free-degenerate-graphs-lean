import CoveringFamily

/-! A finite dependent-product union bound, stated without a probability library. -/

namespace PoolMonteCarlo

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

noncomputable def coordinateEvent (B : ∀ i, Finset (A i)) (i : I) :
    Finset (∀ i, A i) := by
  classical
  exact Finset.univ.filter (fun f => f i ∈ B i)

noncomputable def someCoordinateEvent (B : ∀ i, Finset (A i)) :
    Finset (∀ i, A i) := by
  classical
  exact Finset.univ.filter (fun f => ∃ i, f i ∈ B i)

theorem coordinateEvent_card (B : ∀ i, Finset (A i)) (i : I) :
    (coordinateEvent B i).card =
      (B i).card * ∏ j ∈ (Finset.univ : Finset I).erase i, Fintype.card (A j) := by
  classical
  have heq : coordinateEvent B i =
      Fintype.piFinset (Function.update (fun j => (Finset.univ : Finset (A j))) i (B i)) := by
    rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ (Finset.subset_univ _)]
    simp only [Fintype.piFinset_univ]
    rfl
  rw [heq, Fintype.card_piFinset]
  calc
    (∏ j, (Function.update (fun j => (Finset.univ : Finset (A j))) i (B i) j).card) =
        ∏ j, Function.update (fun j => Fintype.card (A j)) i (B i).card j := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain rfl | hji := eq_or_ne j i
      · simp
      · simp [hji]
    _ = _ := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp only [Finset.sdiff_singleton_eq_erase]

/-- If each coordinate is bad with fraction at most `1/L`, the fraction with
some bad coordinate is at most `card I / L`. -/
theorem dependent_product_union_bound (B : ∀ i, Finset (A i)) (L : Nat)
    (hB : ∀ i, L * (B i).card ≤ Fintype.card (A i)) :
    L * (someCoordinateEvent B).card ≤
      Fintype.card I * Fintype.card (∀ i, A i) := by
  classical
  have hcoordinate : ∀ i, L * (coordinateEvent B i).card ≤
      Fintype.card (∀ i, A i) := by
    intro i
    rw [coordinateEvent_card]
    calc
      L * ((B i).card * ∏ j ∈ Finset.univ.erase i, Fintype.card (A j)) =
          (L * (B i).card) * ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) :=
        (Nat.mul_assoc _ _ _).symm
      _ ≤ Fintype.card (A i) * ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) :=
        Nat.mul_le_mul_right _ (hB i)
      _ = Fintype.card (∀ i, A i) := by
        rw [Finset.mul_prod_erase Finset.univ (fun j => Fintype.card (A j))
          (Finset.mem_univ i), Fintype.card_pi]
  have heq : someCoordinateEvent B = Finset.univ.biUnion (coordinateEvent B) := by
    ext f
    simp [someCoordinateEvent, coordinateEvent]
  calc
    L * (someCoordinateEvent B).card =
        L * (Finset.univ.biUnion (coordinateEvent B)).card := by rw [heq]
    _ ≤ L * ∑ i : I, (coordinateEvent B i).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i : I, L * (coordinateEvent B i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : I, Fintype.card (∀ i, A i) :=
      Finset.sum_le_sum (fun i _ => hcoordinate i)
    _ = _ := by simp

end PoolMonteCarlo
