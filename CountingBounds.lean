import Mathlib.Data.Finset.Card

/-!
Exact integer bounds for the restricted Bell sums used in this research.
The Stirling numbers are defined by their usual recurrence. The file does not
assert a graph-counting theorem by hiding it as an assumption: it proves only
the numerical bounds displayed below. A graph-to-history cardinality bridge
must be separately supplied before claiming a full formalization.
-/
namespace StrategyResearch.Counting

def S : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S n (k + 1) + S n k

theorem S_zero_of_lt : ∀ n k : ℕ, n < k → S n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      have h1 : n < k + 1 := by omega
      have h2 : n < k := by omega
      simp [S, ih (k+1) h1, ih k h2]

theorem S_diag (n : ℕ) : S n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [S, S_zero_of_lt n (n+1) (by omega), ih]

theorem S_step_lower (n k : ℕ) : k * S n k ≤ S (n+1) k := by
  cases k with
  | zero => simp [S]
  | succ k =>
    change (k+1) * S n (k+1) ≤ (k+1) * S n (k+1) + S n k
    exact Nat.le_add_right _ _

/-- Fixing the first occurrence of each of k colors leaves k choices at each
remaining place. This induction proves the corresponding exact inequality. -/
theorem pow_le_S (k t : ℕ) : k^t ≤ S (k+t) k := by
  induction t with
  | zero => simp [S_diag]
  | succ t ih =>
    calc
      k^(t+1) = k * k^t := by simp [Nat.pow_succ, Nat.mul_comm]
      _ ≤ k * S (k+t) k := Nat.mul_le_mul_left k ih
      _ ≤ S ((k+t)+1) k := S_step_lower (k+t) k
      _ = S (k+(t+1)) k := by rw [Nat.add_assoc]

def row (n : ℕ) : ℕ → ℕ
  | 0 => S n 0
  | k+1 => row n k + S n (k+1)

def B (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => B d n + row n d

theorem S_le_row (n d : ℕ) : S n d ≤ row n d := by
  cases d with
  | zero => rfl
  | succ d => exact Nat.le_add_left _ _

theorem S_le_B (n d : ℕ) : S n d ≤ B d (n+1) := by
  exact (S_le_row n d).trans (Nat.le_add_left _ _)

/-- Uniform lower bound; unlike a fixed-d asymptotic it is valid for every k,t. -/
theorem pow_le_B (k t : ℕ) : k^t ≤ B k (k+t+1) := by
  exact (pow_le_S k t).trans (S_le_B (k+t) k)

/-- The connected-presentation bound still contains an exponentially large
Stirling layer: set d=k+1 and N=k+t+1. -/
theorem pow_le_one_add_B (k t : ℕ) : k^t ≤ 1 + B k (k+t+1) := by
  exact (pow_le_B k t).trans (Nat.le_add_left _ _)

#print axioms S_zero_of_lt
#print axioms S_diag
#print axioms pow_le_S
#print axioms pow_le_B
#print axioms pow_le_one_add_B

end StrategyResearch.Counting
