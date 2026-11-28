import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact natural-number inequalities used in the finite covering argument.
There are no real-analysis or asymptotic assumptions in these statements. -/
namespace PoolNumerics

theorem self_pow_le_four_pow_mul_factorial (d : Nat) :
    d ^ d ≤ 4 ^ d * d.factorial := by
  calc
    d ^ d ≤ (d + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ d) d
    _ ≤ (d + 1).ascFactorial d := Nat.pow_succ_le_ascFactorial _ _
    _ = d.factorial * (d + d).choose d := Nat.ascFactorial_eq_factorial_mul_choose d d
    _ ≤ d.factorial * 2 ^ (d + d) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = 4 ^ d * d.factorial := by rw [← two_mul, pow_mul]; ring

theorem two_mul_pow_le_eight_pow_mul_factorial (d : Nat) :
    (2 * d) ^ d ≤ 8 ^ d * d.factorial := by
  calc
    (2 * d) ^ d = 2 ^ d * d ^ d := Nat.mul_pow _ _ _
    _ ≤ 2 ^ d * (4 ^ d * d.factorial) :=
      Nat.mul_le_mul_left _ (self_pow_le_four_pow_mul_factorial d)
    _ = 8 ^ d * d.factorial := by rw [← Nat.mul_assoc, ← Nat.mul_pow]

theorem partial_pow_le_eight_pow_mul_factorial (d k : Nat) (hk : k ≤ d) :
    (2 * d) ^ k ≤ 8 ^ d * k.factorial := by
  calc
    (2 * d) ^ k ≤ (2 * d + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) k
    _ ≤ (2 * d + 1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
    _ = k.factorial * (2 * d + k).choose k :=
      Nat.ascFactorial_eq_factorial_mul_choose (2 * d) k
    _ ≤ k.factorial * 2 ^ (2 * d + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ ≤ k.factorial * 2 ^ (3 * d) := by
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = 8 ^ d * k.factorial := by rw [pow_mul]; ring

theorem sample_density_bound (d k n : Nat) (hk : k ≤ d) (hn : n ≤ 4 * d ^ 2) :
    n ^ d ≤ 8 ^ d * (k.factorial * (2 * d) ^ k * n ^ (d - k)) := by
  have hn' : n ≤ (2 * d) * (2 * d) := by nlinarith
  have hp := partial_pow_le_eight_pow_mul_factorial d k hk
  calc
    n ^ d = n ^ k * n ^ (d - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
    _ ≤ ((2 * d) * (2 * d)) ^ k * n ^ (d - k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' k)
    _ = ((2 * d) ^ k * (2 * d) ^ k) * n ^ (d - k) := by rw [Nat.mul_pow]
    _ ≤ ((8 ^ d * k.factorial) * (2 * d) ^ k) * n ^ (d - k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
    _ = 8 ^ d * (k.factorial * (2 * d) ^ k * n ^ (d - k)) := by ring

theorem bernoulli_nat (a n : Nat) :
    (a + n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (a + 1) ih
    rw [Nat.pow_succ ((a + 1)) (n + 1)]
    calc
      (a + (n + 1) + 1) * a ^ (n + 1) =
          ((a + (n + 1) + 1) * a) * a ^ n := by ring
      _ ≤ ((a + n + 1) * (a + 1)) * a ^ n := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = ((a + n + 1) * a ^ n) * (a + 1) := by ring
      _ ≤ (a + 1) ^ (n + 1) * (a + 1) := h

theorem two_mul_pred_pow_le (M : Nat) (hM : 0 < M) :
    2 * (M - 1) ^ M ≤ M ^ M := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM)
  have h := bernoulli_nat a a
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  calc
    2 * a ^ (a + 1) = (2 * a) * a ^ a := by ring
    _ ≤ (a + a + 1) * a ^ a := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (a + 1) ^ (a + 1) := h

theorem half_power {M a T : Nat} (hM : 0 < M)
    (h : M * a ≤ (M - 1) * T) :
    2 * a ^ M ≤ T ^ M := by
  have hpow := Nat.pow_le_pow_left h M
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have htwo := Nat.mul_le_mul_left 2 hpow
  have hbase := Nat.mul_le_mul_right (T ^ M) (two_mul_pred_pow_le M hM)
  have hcombined : M ^ M * (2 * a ^ M) ≤ M ^ M * T ^ M := by
    calc
      M ^ M * (2 * a ^ M) = 2 * (M ^ M * a ^ M) := by ring
      _ ≤ 2 * ((M - 1) ^ M * T ^ M) := htwo
      _ = (2 * (M - 1) ^ M) * T ^ M := by ring
      _ ≤ M ^ M * T ^ M := hbase
  exact Nat.le_of_mul_le_mul_left hcombined (Nat.pow_pos hM)

theorem repeated_half_power {M a T : Nat} (hM : 0 < M)
    (h : M * a ≤ (M - 1) * T) (k : Nat) :
    2 ^ (k + 1) * a ^ (M * (k + 1)) ≤ T ^ (M * (k + 1)) := by
  have hpow := Nat.pow_le_pow_left (half_power hM h) (k + 1)
  simpa only [Nat.mul_pow, ← Nat.pow_mul] using hpow

#print axioms self_pow_le_four_pow_mul_factorial
#print axioms two_mul_pow_le_eight_pow_mul_factorial
#print axioms partial_pow_le_eight_pow_mul_factorial
#print axioms sample_density_bound
#print axioms half_power
#print axioms repeated_half_power

end PoolNumerics
