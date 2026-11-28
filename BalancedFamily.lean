import BalancedIteration
import BalancedParameters

/-! All clique parameters and all admissible dyadic scales.  This theorem
constructs actual finite balanced gadgets by induction, with explicit
integer recurrences for both graph vertices and the output family. -/

namespace BalancedGadget

open scoped BigOperators

noncomputable def reindex {r a b b' h : Nat} (G : Gadget r a b h)
    (hb : b = b') : Gadget r a b' h := hb ▸ G

@[simp] theorem reindex_vertexCount {r a b b' h : Nat} (G : Gadget r a b h)
    (hb : b = b') : vertexCount (reindex G hb) = vertexCount G := by
  cases hb
  rfl

@[simp] theorem reindex_outputCount {r a b b' h : Nat} (G : Gadget r a b h)
    (hb : b = b') : outputCount (reindex G hb) = outputCount G := by
  cases hb
  rfl

def familyCoverBudget (k t : Nat) : Nat :=
  coverBudget (BalancedParameters.b k t / 2) (BalancedParameters.y k t)

def familyOutputs : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, t => familyOutputs k t *
      (familyCoverBudget k t * familyOutputs k t)^(BalancedParameters.y k t-2)

def familyVertices : Nat → Nat → Nat
  | 0, t => BalancedParameters.y 0 t
  | k+1, t => familyVertices k t *
      ∑ i ∈ Finset.range (BalancedParameters.y k t-1),
        (familyCoverBudget k t * familyOutputs k t)^i

theorem family_exists (k t : Nat) :
    ∃ H : Gadget (k+2) (BalancedParameters.a k t)
        (BalancedParameters.b k t) (BalancedParameters.y k t),
      vertexCount H ≤ familyVertices k t ∧ outputCount H ≤ familyOutputs k t := by
  induction k with
  | zero =>
    have hex : ∃ H : Gadget 2 0 (BalancedParameters.y 0 t) (BalancedParameters.y 0 t),
        vertexCount H ≤ BalancedParameters.y 0 t ∧ outputCount H ≤ 1 := by
      refine ⟨base (BalancedParameters.y 0 t), ?_, ?_⟩ <;> simp
    simpa only [BalancedParameters.b_zero, BalancedParameters.a_zero,
      familyVertices, familyOutputs] using hex
  | succ k ih =>
    obtain ⟨H, hV, hM⟩ := ih
    let H' := reindex H (BalancedParameters.b_twice_half k t)
    have hV' : vertexCount H' ≤ familyVertices k t := by simpa only [H', reindex_vertexCount] using hV
    have hM' : outputCount H' ≤ familyOutputs k t := by simpa only [H', reindex_outputCount] using hM
    obtain ⟨G, hGV, hGM⟩ := boost_exists H'
      (BalancedParameters.half_b_pos k t) (BalancedParameters.y_ge_two k t)
    have hVG : vertexCount G ≤ familyVertices (k+1) t := by
      calc
        _ ≤ vertexCount H' *
            ∑ i ∈ Finset.range (BalancedParameters.y k t-1),
              (familyCoverBudget k t * outputCount H')^i := hGV
        _ ≤ familyVertices k t *
            ∑ i ∈ Finset.range (BalancedParameters.y k t-1),
              (familyCoverBudget k t * familyOutputs k t)^i :=
          Nat.mul_le_mul hV' (Finset.sum_le_sum (fun i _ =>
            Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hM') i))
        _ = _ := rfl
    have hMG : outputCount G ≤ familyOutputs (k+1) t := by
      calc
        _ ≤ outputCount H' *
            (familyCoverBudget k t * outputCount H')^(BalancedParameters.y k t-2) := hGM
        _ ≤ familyOutputs k t *
            (familyCoverBudget k t * familyOutputs k t)^(BalancedParameters.y k t-2) :=
          Nat.mul_le_mul hM' (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hM') _)
        _ = _ := rfl
    have hex : ∃ Gnew : Gadget (k+2+1)
        (BalancedParameters.b k t/2 + BalancedParameters.a k t)
        (BalancedParameters.y k t * (BalancedParameters.b k t/2))
        (2*BalancedParameters.y k t),
        vertexCount Gnew ≤ familyVertices (k+1) t ∧
        outputCount Gnew ≤ familyOutputs (k+1) t := ⟨G, hVG, hMG⟩
    rw [← BalancedParameters.a_succ, ← BalancedParameters.b_succ,
      ← BalancedParameters.y_succ] at hex
    exact hex

#print axioms family_exists

end BalancedGadget
