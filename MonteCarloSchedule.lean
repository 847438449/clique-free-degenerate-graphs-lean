import MonteCarloCounts
import MonteCarloProduct

/-!
# Sampling one family for each pool size

There are exactly `4*d` independently sampled families.  Each is reused at
every graph node of its depth after identifying the pool with its indices.
The failure estimate is a ratio of finite cardinalities.
-/

namespace PoolMonteCarlo

def sampleCount (d confidence : Nat) : Nat := 8^d * (4*d^3 + 4*d + confidence + 1)

def poolSize (d : Nat) (t : Fin (4*d)) : Nat := d + d*t.val

abbrev LayerFamily (d confidence : Nat) (t : Fin (4*d)) :=
  Fin (sampleCount d confidence) → Fin d → Fin (poolSize d t)

abbrev Schedule (d confidence : Nat) := ∀ t : Fin (4*d), LayerFamily d confidence t

def ScheduleGood {d confidence : Nat} (σ : Schedule d confidence) : Prop :=
  ∀ t : Fin (4*d), FamilyGood PoolCover.HitsHeavy (σ t)

noncomputable def failedSchedules (d confidence : Nat) : Finset (Schedule d confidence) := by
  classical
  exact Finset.univ.filter (fun σ => ¬ ScheduleGood σ)

noncomputable def successfulSchedules (d confidence : Nat) : Finset (Schedule d confidence) := by
  classical
  exact Finset.univ.filter ScheduleGood

theorem poolSize_bounds (d : Nat) (t : Fin (4*d)) :
    d ≤ poolSize d t ∧ poolSize d t ≤ 4*d^2 := by
  have ht := Nat.mul_le_mul_left d (Nat.succ_le_of_lt t.isLt)
  dsimp [poolSize]
  constructor
  · omega
  · nlinarith

/-- Exact size of the sample space for drawing every coordinate independently
and uniformly, with replacement. -/
theorem schedule_card (d confidence : Nat) :
    Fintype.card (Schedule d confidence) =
      ∏ t : Fin (4*d), (poolSize d t)^(d * sampleCount d confidence) := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro t ht
  simp only [LayerFamily, Fintype.card_fun, Fintype.card_fin, ← Nat.pow_mul]

theorem schedule_card_pos (d confidence : Nat) (hd : 0 < d) :
    0 < Fintype.card (Schedule d confidence) := by
  apply Fintype.card_pos_iff.mpr
  refine ⟨fun t _ _ => ⟨0, ?_⟩⟩
  exact lt_of_lt_of_le hd (poolSize_bounds d t).1

/-- The fixed schedule fails with fraction at most `2^(-(confidence+1))`.
Only the `4*d` pool sizes occur in the union bound, not the number of graph nodes. -/
theorem schedule_failure_bound (d confidence : Nat) :
    2^(confidence+1) * (failedSchedules d confidence).card ≤ Fintype.card (Schedule d confidence) := by
  classical
  let B : ∀ t : Fin (4*d), Finset (LayerFamily d confidence t) :=
    fun t => badFamilies PoolCover.HitsHeavy (sampleCount d confidence)
  have hB : ∀ t : Fin (4*d), 2^(4*d+confidence+1) * (B t).card ≤
      Fintype.card (LayerFamily d confidence t) := by
    intro t
    have h := heavy_family_failure_bound (V := Fin (poolSize d t)) d (4*d+confidence)
      (by simpa only [Fintype.card_fin] using (poolSize_bounds d t).2)
    have hQ : 8^d*(4*d^3+(4*d+confidence)+1) = sampleCount d confidence := by
      simp only [sampleCount, Nat.add_assoc]
    rw [hQ] at h
    exact h
  have hbound := dependent_product_union_bound B (2^(4*d+confidence+1)) hB
  have heq : someCoordinateEvent B = failedSchedules d confidence := by
    ext σ
    simp only [someCoordinateEvent, failedSchedules, Finset.mem_filter,
      Finset.mem_univ, true_and, B, badFamilies, ScheduleGood, not_forall]
  rw [heq] at hbound
  simp only [Fintype.card_fin] at hbound
  have hmult : 2^(4*d) * (2^(confidence+1) * (failedSchedules d confidence).card) ≤
      2^(4*d) * Fintype.card (Schedule d confidence) := by
    calc
      _ = 2^(4*d+confidence+1) * (failedSchedules d confidence).card := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]
        congr 2
      _ ≤ (4*d) * Fintype.card (Schedule d confidence) := hbound
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Nat.le_of_mul_le_mul_left hmult (Nat.pow_pos (by decide : 0 < 2))

/-- Equivalent lower bound on the fraction of successful schedules. -/
theorem schedule_success_bound (d confidence : Nat) :
    (2^(confidence+1)-1) * Fintype.card (Schedule d confidence) ≤
      2^(confidence+1) * (successfulSchedules d confidence).card := by
  classical
  have htotal := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Schedule d confidence))) ScheduleGood
  have hsuccess : (Finset.univ.filter (ScheduleGood (d := d) (confidence := confidence))) =
      successfulSchedules d confidence := by
    ext σ
    simp [successfulSchedules]
  have hfailure : (Finset.univ.filter (fun σ : Schedule d confidence => ¬ ScheduleGood σ)) =
      failedSchedules d confidence := by
    ext σ
    simp [failedSchedules]
  rw [hsuccess, hfailure] at htotal
  simp only [Finset.card_univ] at htotal
  have hfail := schedule_failure_bound d confidence
  have hpos : 0 < (2:Nat)^(confidence+1) := pow_pos (by decide) _
  have hpred : 2^(confidence+1)-1+1 = (2:Nat)^(confidence+1) := by omega
  nlinarith

#print axioms schedule_failure_bound
#print axioms schedule_success_bound

end PoolMonteCarlo
