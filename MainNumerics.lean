import PoolNumerics
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact natural-number bounds for the top-level construction. -/

namespace MainNumerics

open scoped BigOperators

theorem le_pow_of_one_le (p y : Nat) (hp : 1 ≤ p) (hy : 1 ≤ y) : y ≤ y^p := by
  simpa only [pow_one] using
    (Nat.pow_le_pow_right (by omega : 0 < y) hp)

theorem cover_polynomial_bound (p y b d L : Nat)
    (hp : 1 ≤ p) (hy : 1 ≤ y) (hb : 1 ≤ b)
    (hd : d ≤ b) (hby : b ≤ y^p) (hL : L ≤ 2*b*y) :
    d*L+1 ≤ 2^((2*p+3)*y^p) := by
  have hyP : y ≤ y^p := le_pow_of_one_le p y hp hy
  have hpowPos : 1 ≤ y^p := hy.trans hyP
  have hbprod : 1 ≤ b^2*y := by
    have hb2 : 1 ≤ b^2 := Nat.one_le_pow _ _ (by omega)
    simpa only [Nat.one_mul] using Nat.mul_le_mul hb2 hy
  have hdL : d*L ≤ b*(2*b*y) := Nat.mul_le_mul hd hL
  have hstart : d*L+1 ≤ 4*b^2*y := by nlinarith
  have hbpow : b^2 ≤ (y^p)^2 := Nat.pow_le_pow_left hby 2
  have hbase : y ≤ 2^y := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    d*L+1 ≤ 4*b^2*y := hstart
    _ ≤ 4*(y^p)^2*y := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 4 hbpow)
    _ = 4*y^(2*p+1) := by
      rw [← pow_mul, Nat.mul_comm p 2, pow_succ]
      ring
    _ ≤ 4*(2^y)^(2*p+1) := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase _)
    _ = 2^(2+y*(2*p+1)) := by
      rw [← pow_mul]
      change 2^2 * 2^(y*(2*p+1)) = _
      rw [← pow_add]
    _ ≤ 2^((2*p+3)*y^p) := by
      apply Nat.pow_le_pow_right (by decide)
      have hm := Nat.mul_le_mul_right (2*p+1) hyP
      nlinarith

theorem main_cover_bound (p y b d L : Nat)
    (hp : 1 ≤ p) (hy : 1 ≤ y) (hb : 1 ≤ b)
    (hd : d ≤ b) (hby : b ≤ y^p) (hL : L ≤ 2*b*y) :
    8^b*(d*L+1) ≤ 2^((2*p+6)*y^p) := by
  have hfirst : 8^b ≤ 2^(3*y^p) := by
    calc
      8^b = 2^(3*b) := by rw [pow_mul, show (2:Nat)^3 = 8 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 hby)
  calc
    8^b*(d*L+1) ≤ 2^(3*y^p)*2^((2*p+3)*y^p) :=
      Nat.mul_le_mul hfirst (cover_polynomial_bound p y b d L hp hy hb hd hby hL)
    _ = 2^((2*p+6)*y^p) := by rw [← pow_add]; congr 1; ring

/-- A direct uniform term bound; no lower bound on `Q*M` is required. -/
theorem geometric_sum_bound (y E Q M C A : Nat) (hy : 1 ≤ y) (hE : y ≤ E)
    (hQ : Q ≤ 2^(C*E)) (hM : M ≤ 2^(A*E)) :
    (∑ i ∈ Finset.range (y+1), (Q*M)^i) ≤ 2^((C+A+2)*(E*y)) := by
  have hprod : Q*M ≤ 2^((C+A)*E) := by
    calc
      Q*M ≤ 2^(C*E)*2^(A*E) := Nat.mul_le_mul hQ hM
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hterm : ∀ i ∈ Finset.range (y+1), (Q*M)^i ≤ 2^((C+A)*(E*y)) := by
    intro i hi
    have hiy : i ≤ y := by have := Finset.mem_range.mp hi; omega
    calc
      (Q*M)^i ≤ (2^((C+A)*E))^i := Nat.pow_le_pow_left hprod _
      _ = 2^(((C+A)*E)*i) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left ((C+A)*E) hiy)
  have hcount : y+1 ≤ 2^(2*(E*y)) := by
    have hsmall : y+1 ≤ 2^y := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hEy : y ≤ E*y := by nlinarith
    exact hsmall.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    (∑ i ∈ Finset.range (y+1), (Q*M)^i) ≤
        ∑ _i ∈ Finset.range (y+1), 2^((C+A)*(E*y)) := Finset.sum_le_sum hterm
    _ = (y+1)*2^((C+A)*(E*y)) := by simp
    _ ≤ 2^(2*(E*y))*2^((C+A)*(E*y)) := Nat.mul_le_mul_right _ hcount
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem main_size_bound (p y b d L Q V M W A : Nat)
    (hp : 1 ≤ p) (hy : 1 ≤ y) (hb : 1 ≤ b)
    (hd : d ≤ b) (hby : b ≤ y^p) (hL : L ≤ 2*b*y)
    (hQ : Q = 8^b*(d*L+1))
    (hV : V ≤ 2^(A*y^p)) (hM : M ≤ 2^(A*y^p)) (hW : W ≤ 2^(A*y^p)) :
    (V+W)*(∑ i ∈ Finset.range (y+1), (Q*M)^i) ≤
      2^((2*A+2*p+9)*y^(p+1)) := by
  have hyP := le_pow_of_one_le p y hp hy
  have hQbound : Q ≤ 2^((2*p+6)*y^p) := by
    rw [hQ]
    exact main_cover_bound p y b d L hp hy hb hd hby hL
  have hsum := geometric_sum_bound y (y^p) Q M (2*p+6) A hy hyP hQbound hM
  rw [← pow_succ] at hsum
  have hEpos : 1 ≤ y^(p+1) := Nat.one_le_pow _ _ (by omega)
  have hEle : y^p ≤ y^(p+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hVW : V+W ≤ 2^((A+1)*y^(p+1)) := by
    calc
      V+W ≤ 2^(A*y^p)+2^(A*y^p) := Nat.add_le_add hV hW
      _ = 2^(A*y^p+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (by nlinarith [Nat.mul_le_mul_left A hEle])
  calc
    (V+W)*(∑ i ∈ Finset.range (y+1), (Q*M)^i) ≤
        2^((A+1)*y^(p+1))*2^((2*p+6+A+2)*y^(p+1)) := Nat.mul_le_mul hVW hsum
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem root_bound (k A x z : Nat) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (h : x^k ≤ A*z^k) : x ≤ A*z := by
  have hApow : A ≤ A^k := le_pow_of_one_le k A hk hA
  apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
  calc
    x^k ≤ A*z^k := h
    _ ≤ A^k*z^k := Nat.mul_le_mul_right _ hApow
    _ = (A*z)^k := (Nat.mul_pow _ _ _).symm

theorem final_power_bound (p B y R d : Nat) (h : y^p ≤ R*d) :
    (B*y^(p+1))^p ≤ B^p*R^(p+1)*d^(p+1) := by
  calc
    (B*y^(p+1))^p = B^p*(y^p)^(p+1) := by
      rw [Nat.mul_pow, ← pow_mul, ← pow_mul]
      congr 2
      ring
    _ ≤ B^p*(R*d)^(p+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [Nat.mul_pow]; ring

#print axioms main_cover_bound
#print axioms main_size_bound
#print axioms root_bound
#print axioms final_power_bound

end MainNumerics
