import BalancedFamily
import PoolSize

/-! An integral exponential bound for the actual balanced gadget family.
All exponents below are natural numbers; no asymptotic assertion or real
logarithm is hidden in a hypothesis. -/

namespace BalancedGadget

open scoped BigOperators

def sizeConstant : Nat → Nat
  | 0 => 1
  | k+1 => 2*sizeConstant k + 2*k + 9

theorem coverBudget_le_pow (s y m : Nat) (hy : 0 < y) (hm : 0 < m)
    (hs : s ≤ y^m) : coverBudget s y ≤ 2^((2*m+6)*y^m) := by
  have hyM : y ≤ y^m := by
    simpa using Nat.pow_le_pow_right hy hm
  have hM : 1 ≤ y^m := Nat.one_le_pow _ _ hy
  have hB : y*s ≤ 2^(y*(m+1)) := by
    calc
      y*s ≤ y*y^m := Nat.mul_le_mul_left _ hs
      _ = y^(m+1) := by rw [pow_succ]; ring
      _ ≤ (2^y)^(m+1) := Nat.pow_le_pow_left (PoolSize.self_le_two_pow y) _
      _ = _ := (pow_mul _ _ _).symm
  have hp : 1 ≤ 2^(y*(m+1)) := Nat.one_le_pow _ _ (by decide)
  have hpoly : (y*s)*(y*s)+1 ≤ 2^((2*m+3)*y^m) := by
    calc
      (y*s)*(y*s)+1 ≤ 2*(2^(y*(m+1))*2^(y*(m+1))) := by
        have hsq := Nat.mul_le_mul hB hB
        have hsqone := Nat.mul_le_mul hp hp
        omega
      _ = 2^(y*(m+1)+y*(m+1)+1) := by rw [pow_add, pow_add]; ring
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have hh := Nat.mul_le_mul_left (2*(m+1)) hyM
        nlinarith
  have he : 8^s ≤ 2^(3*y^m) := by
    calc
      8^s = 2^(3*s) := by rw [pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
  calc
    coverBudget s y ≤ 2^(3*y^m)*2^((2*m+3)*y^m) := Nat.mul_le_mul he hpoly
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem sum_powers_le_two_pow (R E n y : Nat) (hR : R ≤ 2^E) (hn : n ≤ y) :
    (∑ i ∈ Finset.range n, R^i) ≤ 2^(y+E*y) := by
  have hterm : ∀ i ∈ Finset.range n, R^i ≤ 2^(E*y) := by
    intro i hi
    have hiy : i ≤ y := by have := Finset.mem_range.mp hi; omega
    calc
      R^i ≤ (2^E)^i := Nat.pow_le_pow_left hR i
      _ = 2^(E*i) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hiy)
  calc
    (∑ i ∈ Finset.range n, R^i) ≤ ∑ _i ∈ Finset.range n, 2^(E*y) :=
      Finset.sum_le_sum hterm
    _ = n*2^(E*y) := by simp
    _ ≤ y*2^(E*y) := Nat.mul_le_mul_right _ hn
    _ ≤ 2^y*2^(E*y) := Nat.mul_le_mul_right _ (PoolSize.self_le_two_pow y)
    _ = _ := (pow_add _ _ _).symm

theorem transition_exponent (k y K : Nat) (hy : 0 < y) :
    K*y^(k+1) + y + ((2*k+8+K)*y^(k+1))*y ≤
      (2*K+2*k+9)*(2*y)^(k+2) := by
  have hZ : 0 < y^(k+1) := Nat.pow_pos hy
  have h1 : K*y^(k+1) ≤ K*(y^(k+1)*y) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hy)
  have h2 : y ≤ y^(k+1)*y := Nat.le_mul_of_pos_left _ hZ
  calc
    _ ≤ K*(y^(k+1)*y)+(y^(k+1)*y)+(2*k+8+K)*(y^(k+1)*y) := by nlinarith
    _ = (2*K+2*k+9)*y^(k+2) := by rw [show k+2 = (k+1)+1 by omega, pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem family_size_bounds (k t : Nat) :
    familyVertices k t ≤ 2^(sizeConstant k * (BalancedParameters.y k t)^(k+1)) ∧
    familyOutputs k t ≤ 2^(sizeConstant k * (BalancedParameters.y k t)^(k+1)) := by
  induction k with
  | zero =>
    constructor
    · simpa [familyVertices, sizeConstant] using PoolSize.self_le_two_pow (BalancedParameters.y 0 t)
    · change 1 ≤ 2^(1*(BalancedParameters.y 0 t)^1)
      exact Nat.one_le_pow _ _ (by decide)
  | succ k ih =>
    let y := BalancedParameters.y k t
    let Z := y^(k+1)
    let K := sizeConstant k
    let E := (2*k+8+K)*Z
    have hy : 0 < y := by have := BalancedParameters.y_ge_two k t; dsimp [y]; omega
    have hQ : familyCoverBudget k t ≤ 2^((2*k+8)*Z) := by
      have hh := coverBudget_le_pow (BalancedParameters.b k t/2) y (k+1) hy (by omega)
        ((Nat.div_le_self _ _).trans (BalancedParameters.b_le_y_pow k t))
      simpa only [familyCoverBudget, Z, y, show 2*(k+1)+6=2*k+8 by omega] using hh
    have hR : familyCoverBudget k t * familyOutputs k t ≤ 2^E := by
      calc
        _ ≤ 2^((2*k+8)*Z) * 2^(K*Z) := Nat.mul_le_mul hQ ih.2
        _ = _ := by rw [← pow_add]; congr 1; dsimp [E]; ring
    have hsum : (∑ i ∈ Finset.range (y-1), (familyCoverBudget k t * familyOutputs k t)^i) ≤
        2^(y+E*y) := sum_powers_le_two_pow _ E (y-1) y hR (by omega)
    have hexp : K*Z+y+E*y ≤ sizeConstant (k+1)*(BalancedParameters.y (k+1) t)^(k+1+1) := by
      simpa only [K, Z, E, y, sizeConstant, BalancedParameters.y_succ,
        show k+1+1=k+2 by omega] using transition_exponent k y K hy
    constructor
    · calc
        familyVertices (k+1) t ≤ 2^(K*Z)*2^(y+E*y) := Nat.mul_le_mul ih.1 hsum
        _ = 2^(K*Z+y+E*y) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp
    · have hp : (familyCoverBudget k t * familyOutputs k t)^(y-2) ≤ 2^(E*y) := by
        calc
          _ ≤ (2^E)^(y-2) := Nat.pow_le_pow_left hR _
          _ = 2^(E*(y-2)) := (pow_mul _ _ _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
      calc
        familyOutputs (k+1) t ≤ 2^(K*Z)*2^(E*y) := Nat.mul_le_mul ih.2 hp
        _ = 2^(K*Z+E*y) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem exponential_family_exists (k t : Nat) :
    ∃ H : Gadget (k+2) (BalancedParameters.a k t)
        (BalancedParameters.b k t) (BalancedParameters.y k t),
      vertexCount H ≤ 2^(sizeConstant k*(BalancedParameters.y k t)^(k+1)) ∧
      outputCount H ≤ 2^(sizeConstant k*(BalancedParameters.y k t)^(k+1)) := by
  obtain ⟨H, hV, hM⟩ := family_exists k t
  exact ⟨H, hV.trans (family_size_bounds k t).1, hM.trans (family_size_bounds k t).2⟩

#print axioms coverBudget_le_pow
#print axioms family_size_bounds
#print axioms exponential_family_exists

end BalancedGadget
