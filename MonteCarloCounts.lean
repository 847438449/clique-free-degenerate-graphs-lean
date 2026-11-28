import CoveringFamily

/-!
# Finite sample-space guarantees for shared pool families

Every probability statement is represented by an exact inequality of finite
cardinalities.  No search over colorings is part of the sampling procedure.
-/

namespace PoolMonteCarlo

open Finset

variable {Ω C : Type*} [Fintype Ω] [Fintype C]

def FamilyGood (R : Ω → C → Prop) {Q : Nat} (f : Fin Q → Ω) : Prop :=
  ∀ c : C, ∃ b : Fin Q, R (f b) c

noncomputable def badFamilies (R : Ω → C → Prop) (Q : Nat) :
    Finset (Fin Q → Ω) := by
  classical
  exact Finset.univ.filter (fun f => ¬ FamilyGood R f)

/-- Union bound retaining the number of bad families, rather than only existence. -/
theorem badFamilies_card_le (R : Ω → C → Prop) (Q : Nat) :
    (badFamilies R Q).card ≤ ∑ c : C, (PoolCover.bad R c).card ^ Q := by
  classical
  let B : C → Finset (Fin Q → Ω) :=
    fun c => Fintype.piFinset (fun _ : Fin Q => PoolCover.bad R c)
  have hsubset : badFamilies R Q ⊆ Finset.univ.biUnion B := by
    intro f hf
    have hn : ¬ ∀ c : C, ∃ b : Fin Q, R (f b) c :=
      (Finset.mem_filter.mp hf).2
    push Not at hn
    obtain ⟨c, hc⟩ := hn
    apply Finset.mem_biUnion.mpr
    refine ⟨c, Finset.mem_univ _, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro b
    simp only [PoolCover.bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc b
  calc
    (badFamilies R Q).card ≤ (Finset.univ.biUnion B).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ c : C, (B c).card := Finset.card_biUnion_le
    _ = _ := by simp only [B, Fintype.card_piFinset_const]

/-- Density at least `1/M` yields failure fraction at most `2^(-(s+1))`.
The proof is an integer counting bound, including all uniform sampling outcomes. -/
theorem badFamilies_density (R : Ω → C → Prop) (M k s : Nat)
    (hM : 0 < M) (hC : Fintype.card C ≤ 2^k)
    (hfreq : ∀ c : C, Fintype.card Ω ≤ M * (PoolCover.good R c).card) :
    2^(s+1) * (badFamilies R (M*(k+s+1))).card ≤
      Fintype.card (Fin (M*(k+s+1)) → Ω) := by
  classical
  have hpow : ∀ c : C, 2^(k+s+1) * (PoolCover.bad R c).card^(M*(k+s+1)) ≤
      Fintype.card Ω^(M*(k+s+1)) := by
    intro c
    apply PoolNumerics.repeated_half_power hM
    have htotal := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Ω)) (fun x => R x c)
    have hcount := hfreq c
    have hpred : M - 1 + 1 = M := by omega
    have hgood : (Finset.univ.filter (fun x => R x c)) = PoolCover.good R c := by
      ext x
      simp [PoolCover.good]
    have hbad : (Finset.univ.filter (fun x => ¬R x c)) = PoolCover.bad R c := by
      ext x
      simp [PoolCover.bad]
    rw [hgood, hbad] at htotal
    simp only [Finset.card_univ] at htotal
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun c (_ : c ∈ (Finset.univ : Finset C)) => hpow c)
  have hsum' : 2^(k+s+1) *
      (∑ c : C, (PoolCover.bad R c).card^(M*(k+s+1))) ≤
      Fintype.card C * Fintype.card Ω^(M*(k+s+1)) := by
    simpa [← Finset.mul_sum] using hsum
  have hcombined : 2^k * (2^(s+1) * (badFamilies R (M*(k+s+1))).card) ≤
      2^k * Fintype.card Ω^(M*(k+s+1)) := by
    calc
      _ = 2^(k+s+1) * (badFamilies R (M*(k+s+1))).card := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]
        congr 2
      _ ≤ 2^(k+s+1) *
          (∑ c : C, (PoolCover.bad R c).card^(M*(k+s+1))) :=
        Nat.mul_le_mul_left _ (badFamilies_card_le R _)
      _ ≤ Fintype.card C * Fintype.card Ω^(M*(k+s+1)) := hsum'
      _ ≤ _ := Nat.mul_le_mul_right _ hC
  have hcancel := Nat.le_of_mul_le_mul_left hcombined (Nat.pow_pos (by decide : 0 < 2))
  simpa [Fintype.card_fun] using hcancel

theorem heavy_family_failure_bound {V : Type*} [Fintype V]
    (d s : Nat) (hnhi : Fintype.card V ≤ 4*d^2) :
    2^(s+1) *
        (badFamilies (PoolCover.HitsHeavy (V := V) (d := d)) (8^d*(4*d^3+s+1))).card ≤
      Fintype.card (Fin (8^d*(4*d^3+s+1)) → Fin d → V) := by
  classical
  have hC : Fintype.card (V → Fin d) ≤ 2^(4*d^3) := by
    calc
      Fintype.card (V → Fin d) = d^Fintype.card V := by simp
      _ ≤ (2^d)^Fintype.card V :=
        Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = 2^(d*Fintype.card V) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (by nlinarith [Nat.mul_le_mul_left d hnhi])
  exact badFamilies_density PoolCover.HitsHeavy (8^d) (4*d^3) s
    (pow_pos (by decide) _) hC (PoolCover.heavy_sample_density hnhi)

end PoolMonteCarlo
