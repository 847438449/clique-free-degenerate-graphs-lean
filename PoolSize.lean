import PoolNumerics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An explicit purely integral `2^(40*d^2)` bound for the construction. -/
namespace PoolSize
open scoped BigOperators

def branching (d : Nat) : Nat := (4 * d ^ 3 + 1) * 8 ^ d

theorem self_le_two_pow (d : Nat) : d ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem branching_ge_two (d : Nat) (hd : 0 < d) : 2 ≤ branching d := by
  have hp : 8 ≤ 8 ^ d := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 8) hd
    simpa using h
  unfold branching
  have hfac : 1 ≤ 4 * d ^ 3 + 1 := by omega
  nlinarith

theorem branching_le (d : Nat) (hd : 0 < d) : branching d ≤ 2 ^ (9 * d) := by
  have hd1 : 1 ≤ d := hd
  have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd1
  have hp : d ^ 3 ≤ (2 ^ d) ^ 3 := Nat.pow_le_pow_left (self_le_two_pow d) 3
  calc
    branching d = (4 * d ^ 3 + 1) * 8 ^ d := rfl
    _ ≤ (8 * d ^ 3) * 8 ^ d := by
      apply Nat.mul_le_mul_right
      omega
    _ ≤ (8 * (2 ^ d) ^ 3) * 8 ^ d := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = 2 ^ (6 * d + 3) := by
      have he : (8 : Nat) = 2 ^ 3 := by decide
      rw [he, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    _ ≤ 2 ^ (9 * d) := Nat.pow_le_pow_right (by decide) (by omega)

theorem five_mul_le (d : Nat) (hd : 0 < d) : 5 * d ≤ 2 ^ (4 * d) := by
  calc
    5 * d ≤ 8 * 2 ^ d := Nat.mul_le_mul (by decide) (self_le_two_pow d)
    _ = 2 ^ (d + 3) := by rw [Nat.pow_add]; ring
    _ ≤ 2 ^ (4 * d) := Nat.pow_le_pow_right (by decide) (by omega)

theorem geometric_sum_le (q t : Nat) (hq : 2 ≤ q) :
    (∑ i ∈ Finset.range t, q ^ (i + 1)) + 2 ≤ 2 * q ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hmul : 2 * q ^ t ≤ q ^ (t + 1) := by
      rw [Nat.pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (q ^ t) hq
    omega

theorem construction_size_le (d : Nat) (hd : 0 < d) :
    d + 2 * d * (∑ i ∈ Finset.range (4 * d), branching d ^ (i + 1))
      ≤ 2 ^ (40 * d ^ 2) := by
  have hq := branching_ge_two d hd
  have hsum := geometric_sum_le (branching d) (4 * d) hq
  have hp : 1 ≤ branching d ^ (4 * d) :=
    Nat.one_le_pow _ _ (by omega)
  calc
    d + 2 * d * (∑ i ∈ Finset.range (4 * d), branching d ^ (i + 1))
        ≤ 5 * d * branching d ^ (4 * d) := by nlinarith
    _ ≤ 2 ^ (4 * d) * (2 ^ (9 * d)) ^ (4 * d) :=
      Nat.mul_le_mul (five_mul_le d hd)
        (Nat.pow_le_pow_left (branching_le d hd) (4 * d))
    _ = 2 ^ (36 * d ^ 2 + 4 * d) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (40 * d ^ 2) := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

#print axioms branching_le
#print axioms geometric_sum_le
#print axioms construction_size_le

end PoolSize
