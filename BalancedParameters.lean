import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integer parameters for the balanced graph construction.  The clique
parameter is `k+2`; the second argument chooses a dyadic scale.  Natural-number
division by two is justified by `b_twice_half`, rather than silently rounded. -/

namespace BalancedParameters

def y (k t : Nat) : Nat := 2^(k+2+t)

def b : Nat → Nat → Nat
  | 0, t => y 0 t
  | k+1, t => y k t * (b k t / 2)

def a : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, t => b k t / 2 + a k t

@[simp] theorem b_zero (t : Nat) : b 0 t = y 0 t := rfl
@[simp] theorem a_zero (t : Nat) : a 0 t = 0 := rfl

theorem b_succ (k t : Nat) : b (k+1) t = y k t * (b k t / 2) := rfl
theorem a_succ (k t : Nat) : a (k+1) t = b k t / 2 + a k t := rfl

theorem y_eq_four_mul (k t : Nat) : y k t = 4 * 2^(k+t) := by
  unfold y
  rw [show k+2+t = (k+t)+2 by omega, pow_add]
  ring

theorem y_ge_four (k t : Nat) : 4 ≤ y k t := by
  rw [y_eq_four_mul]
  have hp : 0 < 2^(k+t) := Nat.pow_pos (by decide)
  omega

theorem y_ge_two (k t : Nat) : 2 ≤ y k t := by
  have := y_ge_four k t
  omega

theorem y_succ (k t : Nat) : y (k+1) t = 2 * y k t := by
  unfold y
  rw [show k+1+2+t = (k+2+t)+1 by omega, pow_succ]
  ring

theorem y_scale (k t : Nat) : y k (t+1) = 2 * y k t := by
  unfold y
  rw [show k+2+(t+1) = (k+2+t)+1 by omega, pow_succ]
  ring

theorem two_dvd_y (k t : Nat) : 2 ∣ y k t := by
  rw [y_eq_four_mul]
  exact ⟨2 * 2^(k+t), by ring⟩

theorem four_dvd_y (k t : Nat) : 4 ∣ y k t := by
  rw [y_eq_four_mul]
  exact ⟨2^(k+t), rfl⟩

theorem two_dvd_b (k t : Nat) : 2 ∣ b k t := by
  cases k with
  | zero => exact two_dvd_y 0 t
  | succ k =>
    rw [b_succ]
    exact dvd_mul_of_dvd_left (two_dvd_y k t) _

theorem b_twice_half (k t : Nat) : b k t = 2 * (b k t / 2) := by
  exact (Nat.mul_div_cancel' (two_dvd_b k t)).symm

theorem four_dvd_b (k t : Nat) : 4 ∣ b k t := by
  cases k with
  | zero => exact four_dvd_y 0 t
  | succ k =>
    rw [b_succ]
    exact dvd_mul_of_dvd_left (four_dvd_y k t) _

theorem b_four_times_quarter (k t : Nat) : b k t = 4 * (b k t / 4) := by
  exact (Nat.mul_div_cancel' (four_dvd_b k t)).symm

theorem base_threshold_iff (k d : Nat) : b k 4 / 4 ≤ d ↔ b k 4 ≤ 4*d := by
  have hb := b_four_times_quarter k 4
  omega

theorem b_ge_four (k t : Nat) : 4 ≤ b k t := by
  induction k with
  | zero => exact y_ge_four 0 t
  | succ k ih =>
    rw [b_succ]
    have hhalf : 2 ≤ b k t / 2 := by omega
    have hy := y_ge_four k t
    nlinarith

theorem half_b_pos (k t : Nat) : 0 < b k t / 2 := by
  have := b_ge_four k t
  omega

theorem a_le_half_b (k t : Nat) : a k t ≤ b k t / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [a_succ, b_succ]
    have hb := b_twice_half (k+1) t
    rw [b_succ] at hb
    have hy := y_ge_four k t
    nlinarith

theorem a_succ_le_b (k t : Nat) : a (k+1) t ≤ b k t := by
  rw [a_succ, b_twice_half k t]
  have := a_le_half_b k t
  omega

theorem a_mul_y_le_four_b (k t : Nat) : a k t * y k t ≤ 4 * b k t := by
  cases k with
  | zero => simp
  | succ k =>
    rw [y_succ, b_succ]
    have ha := a_succ_le_b k t
    have hb := b_twice_half k t
    nlinarith

theorem y_le_b (k t : Nat) : y k t ≤ b k t := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [y_succ, b_succ]
    have hb := b_ge_four k t
    have hh : 2 ≤ b k t / 2 := by omega
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (y k t) hh

theorem b_le_y_pow (k t : Nat) : b k t ≤ (y k t)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      b (k+1) t = y k t * (b k t / 2) := b_succ k t
      _ ≤ y k t * b k t := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ ≤ y k t * (y k t)^(k+1) := Nat.mul_le_mul_left _ ih
      _ = (y k t)^(k+1+1) := by rw [pow_succ]; ring
      _ ≤ (y (k+1) t)^(k+1+1) := by
        apply Nat.pow_le_pow_left
        rw [y_succ]
        omega

theorem a_le_y_pow (k t : Nat) : a k t ≤ (y k t)^k := by
  cases k with
  | zero => simp
  | succ k =>
    calc
      a (k+1) t ≤ b k t := a_succ_le_b k t
      _ ≤ (y k t)^(k+1) := b_le_y_pow k t
      _ ≤ (y (k+1) t)^(k+1) := by
        apply Nat.pow_le_pow_left
        rw [y_succ]
        omega

theorem y_eq_two_mul_pow (k t : Nat) : y k t = 2 * 2^(k+1+t) := by
  unfold y
  rw [show k+2+t = (k+1+t)+1 by omega, pow_succ]
  ring

theorem b_succ_factor (k t : Nat) : b (k+1) t = 2^(k+1+t) * b k t := by
  calc
    b (k+1) t = (2 * 2^(k+1+t)) * (b k t / 2) := by
      rw [b_succ, y_eq_two_mul_pow]
    _ = 2^(k+1+t) * (2 * (b k t / 2)) := by ring
    _ = 2^(k+1+t) * b k t := by rw [← b_twice_half]

theorem b_eq_pow (k t : Nat) :
    b k t = 2^(2 + (k+1).choose 2 + (k+1)*t) := by
  induction k with
  | zero => simp [y]
  | succ k ih =>
    rw [b_succ_factor, ih, ← pow_add]
    congr 1
    have hc : (k+1+1).choose 2 = (k+1).choose 2 + (k+1) := by
      simpa only [Nat.succ_eq_add_one, Nat.choose_one_right, Nat.reduceAdd,
        Nat.add_comm] using
        (Nat.choose_succ_succ (k+1) 1)
    rw [hc]
    ring

theorem b_scale (k t : Nat) : b k (t+1) = 2^(k+1) * b k t := by
  rw [b_eq_pow, b_eq_pow, ← pow_add]
  congr 1
  ring

theorem b_eq_scale_pow (k t : Nat) : b k t = b k 0 * (2^(k+1))^t := by
  rw [b_eq_pow, b_eq_pow, ← pow_mul, ← pow_add]
  congr 1

theorem two_pow_le_b (k t : Nat) : 2^t ≤ b k t := by
  rw [b_eq_pow]
  apply Nat.pow_le_pow_right (by decide)
  have hm : t ≤ (k+1)*t := by nlinarith
  omega

theorem a_pos (k t : Nat) (hk : 1 ≤ k) : 0 < a k t := by
  cases k with
  | zero => omega
  | succ k =>
    rw [a_succ]
    have := half_b_pos k t
    omega

/-- A deliberately generous constant, independent of the dyadic scale. -/
theorem y_pow_le_const_mul_b (k t : Nat) :
    (y k t)^(k+1) ≤ 2^((k+2)*(k+1)) * b k t := by
  rw [y, b_eq_pow, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem y_lower_at_four (k t : Nat) (ht : 4 ≤ t) :
    2^(k+6) ≤ y k t := by
  unfold y
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem two_pow_k_add_three (k : Nat) : 2^(k+3) = 2^(k+1)*4 := by
  rw [show k+3 = (k+1)+2 by omega, pow_add]
  rfl

theorem two_pow_k_add_six (k : Nat) : 2^(k+6) = 8 * 2^(k+3) := by
  rw [show k+6 = (k+3)+3 by omega, pow_add]
  ring

/-- Choose the first sufficiently large dyadic pool; the overshoot is bounded
by the fixed factor `2^(k+1)`.  All bounds are exact natural-number statements. -/
theorem exists_bounded_scale (k d : Nat) (hbase : b k 4 ≤ 4*d) :
    ∃ t, 4 ≤ t ∧ 4*d ≤ b k t ∧ b k t ≤ 2^(k+3)*d := by
  have hex : ∃ j, 4*d ≤ b k (4+j) := by
    refine ⟨4*d, ?_⟩
    calc
      4*d ≤ 4+4*d := by omega
      _ ≤ 2^(4+4*d) := (show 4+4*d < 2^(4+4*d) from Nat.lt_two_pow_self).le
      _ ≤ b k (4+4*d) := two_pow_le_b _ _
  let j := Nat.find hex
  have hj : 4*d ≤ b k (4+j) := Nat.find_spec hex
  refine ⟨4+j, by omega, hj, ?_⟩
  cases hjcase : j with
  | zero =>
    have hp : 4 ≤ 2^(k+3) := by
      calc
        4 = 2^2 := by decide
        _ ≤ 2^(k+3) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa only [hjcase, Nat.add_zero] using
      hbase.trans (Nat.mul_le_mul_right d hp)
  | succ j' =>
    have hlt : j' < Nat.find hex := by
      change j' < j
      omega
    have hprev : b k (4+j') ≤ 4*d := by
      have hn := Nat.find_min hex hlt
      omega
    rw [show 4+(j'+1) = (4+j')+1 by omega, b_scale]
    calc
      2^(k+1) * b k (4+j') ≤ 2^(k+1) * (4*d) :=
        Nat.mul_le_mul_left _ hprev
      _ = 2^(k+3)*d := by rw [two_pow_k_add_three]; ring

theorem exists_top_scale (k d : Nat) (hk : 1 ≤ k)
    (hbase : b k 4 ≤ 4*d) :
    ∃ t, 4 ≤ t ∧ 4*d ≤ b k t ∧ b k t ≤ 2^(k+3)*d ∧
      2^(k+6) ≤ y k t ∧ 2*a k t ≤ d ∧ 0 < a k t := by
  obtain ⟨t, ht, hlo, hhi⟩ := exists_bounded_scale k d hbase
  have hy := y_lower_at_four k t ht
  have hby := a_mul_y_le_four_b k t
  have hpos : 0 < 2^(k+3) := Nat.pow_pos (by decide)
  have hbudget : 2*a k t ≤ d := by
    rw [two_pow_k_add_six] at hy
    nlinarith
  exact ⟨t, ht, hlo, hhi, hy, hbudget, a_pos k t hk⟩

#print axioms b_twice_half
#print axioms a_mul_y_le_four_b
#print axioms b_eq_pow
#print axioms b_le_y_pow
#print axioms exists_top_scale
#print axioms y_pow_le_const_mul_b

end BalancedParameters
