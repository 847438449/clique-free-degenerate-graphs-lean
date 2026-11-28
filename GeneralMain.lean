import CriticalBase
import BalancedSize
import TopIteration
import MainNumerics

/-! The proposed final integral form of the general clique-free upper bound.
The theorem is counted as verified only after this entire file compiles and
the printed axiom list contains no unresolved proof placeholder. -/

namespace GeneralResearch

open BalancedGadget

/-- `k+3` is the forbidden clique order.  The integer exponent inequality is
an exact form of `exp(O_k(d^((k+2)/(k+1))))`, with a constant uniform in d. -/
theorem all_clique_parameters (k : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ d : Nat,
      ∃ G : Gadget (k+3) d 0 0, ∃ m : Nat,
        vertexCount G ≤ 2^m ∧ m^(k+1) ≤ C*d^(k+2) ∧
        G.graph.chromaticNumber = (d : ENat)+1 := by
  induction k with
  | zero =>
    refine ⟨40, by decide, ?_⟩
    intro d
    obtain ⟨G, hV, hχ⟩ := CriticalBase.triangle_exists d
    refine ⟨G, 40*d^2, hV, ?_, hχ⟩
    simp
  | succ k ih =>
    obtain ⟨Cprev, hCprev, ih⟩ := ih
    let p := k+2
    let b0 := BalancedParameters.b (k+1) 4
    let K := sizeConstant (k+1)
    let A := K+Cprev
    let B := 2*A+2*p+9
    let R := 2^((k+3)*(k+2))*2^(k+4)
    let Cs := (40*b0^2)^p
    let Cl := B^p*R^(p+1)
    let C := Cs+Cl+1
    refine ⟨C, by dsimp [C]; omega, ?_⟩
    intro d
    by_cases hd : d = 0
    · subst d
      obtain ⟨G, hV, hχ⟩ := CriticalBase.singleton_exists (k+1+3) (by omega)
      refine ⟨G, 0, ?_, ?_, ?_⟩
      · simpa [hV]
      · simp
      · simpa using hχ
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    by_cases hbase : b0 ≤ 4*d
    · obtain ⟨t, ht4, hb4, hbupper, hyLower, haSmall, haPos⟩ :=
        BalancedParameters.exists_top_scale (k+1) d (by omega) hbase
      let y := BalancedParameters.y (k+1) t
      let b := BalancedParameters.b (k+1) t
      let a := BalancedParameters.a (k+1) t
      let s := d-a
      have hy : 1 ≤ y := by
        have h := BalancedParameters.y_ge_two (k+1) t
        dsimp [y]
        omega
      have hb : 1 ≤ b := by
        have h := BalancedParameters.b_ge_four (k+1) t
        dsimp [b]
        omega
      have had : a ≤ d := by dsimp [a]; omega
      have hsd : s ≤ d := Nat.sub_le _ _
      have hdb : d ≤ b := by dsimp [b]; omega
      have hdegree : s+a ≤ d := by
        dsimp [s]
        exact (Nat.sub_add_cancel had).le
      have htermdegree : s+1+(a-1) ≤ d := by dsimp [s]; dsimp [a] at *; omega
      obtain ⟨H, hHV, hHM⟩ := exponential_family_exists (k+1) t
      obtain ⟨T, e, hTV, he, hTχ⟩ := ih (a-1)
      have hterminal : ¬ T.graph.Colorable (d-(s+1)) := by
        have hnot := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp hTχ).2
        have heq : d-(s+1) = a-1 := by dsimp [s]; omega
        simpa only [heq] using hnot
      have haY : a-1 ≤ y^(k+1) :=
        (Nat.sub_le _ _).trans (BalancedParameters.a_le_y_pow (k+1) t)
      have hePower : e^(k+1) ≤ Cprev*(y^p)^(k+1) := by
        calc
          e^(k+1) ≤ Cprev*(a-1)^(k+2) := he
          _ ≤ Cprev*(y^(k+1))^(k+2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left haY _)
          _ = Cprev*(y^p)^(k+1) := by
            dsimp [p]
            rw [← pow_mul, ← pow_mul]
            congr 2
            ring
      have heSmall : e ≤ Cprev*y^p :=
        MainNumerics.root_bound (k+1) Cprev e (y^p) (by omega) hCprev hePower
      have hKA : K ≤ A := by dsimp [A]; omega
      have hCA : Cprev ≤ A := by dsimp [A]; omega
      have hHV' : vertexCount H ≤ 2^(A*y^p) := by
        exact hHV.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hKA))
      have hHM' : outputCount H ≤ 2^(A*y^p) := by
        exact hHM.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hKA))
      have hTV' : vertexCount T ≤ 2^(A*y^p) := by
        exact hTV.trans (Nat.pow_le_pow_right (by decide)
          (heSmall.trans (Nat.mul_le_mul_right _ hCA)))
      obtain ⟨S, hSV, hSχ⟩ := TopGadget.forcing_exists H T hdpos hy hb4
        hdegree htermdegree hterminal
      let L := TopGadget.poolSize b s y
      let Q := TopGadget.coverBudget d b s y
      have hby : b ≤ y^p := BalancedParameters.b_le_y_pow (k+1) t
      have hL : L ≤ 2*b*y := (TopGadget.pool_bounds b s y y hy (Nat.le_refl _)).2.2
      have hsize := MainNumerics.main_size_bound p y b d L Q
        (vertexCount H) (outputCount H) (vertexCount T) A
        (by dsimp [p]; omega) hy hb hdb hby hL rfl hHV' hHM' hTV'
      have hSV' : S.vertexCount ≤ 2^(B*y^(p+1)) := hSV.trans hsize
      have hyR : y^p ≤ R*d := by
        calc
          y^p ≤ 2^((k+3)*(k+2))*b := BalancedParameters.y_pow_le_const_mul_b (k+1) t
          _ ≤ 2^((k+3)*(k+2))*(2^(k+4)*d) := Nat.mul_le_mul_left _ hbupper
          _ = R*d := by dsimp [R]; ring
      have hpower := MainNumerics.final_power_bound p B y R d hyR
      let G := terminalOfOrdered S.graph S.label S.label_injective S.backBound S.cliqueFree
      refine ⟨G, B*y^(p+1), hSV', ?_, hSχ⟩
      have hClC : Cl ≤ C := by dsimp [C]; omega
      exact hpower.trans (Nat.mul_le_mul_right _ hClC)
    · have hdb0 : d ≤ b0 := by omega
      obtain ⟨G, hV, hχ⟩ := CriticalBase.promoted_triangle_exists (k+1+3) d (by omega)
      let m := 40*d^2
      have hm : m ≤ 40*b0^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdb0 _)
      have hp0 : m^p ≤ Cs := Nat.pow_le_pow_left hm p
      have hCsC : Cs ≤ C := by dsimp [C]; omega
      have hdp : 0 < d^(p+1) := Nat.pow_pos hdpos
      refine ⟨G, m, hV, ?_, hχ⟩
      exact hp0.trans ((Nat.le_mul_of_pos_right Cs hdp).trans (Nat.mul_le_mul_right _ hCsC))

#print axioms all_clique_parameters

end GeneralResearch
