import BalancedGadget
import BalancedBase

/-! Iterating actual parallel graph attachments.  The output family consists
of all leaves of the finite construction; it is fixed before a coloring is
given.  Both the graph size and the output-family size are proved here. -/

namespace BalancedGadget

open scoped BigOperators

def coverBudget (s h : Nat) : Nat := 8^s * ((h*s)*(h*s)+1)

theorem iterate_exists {q a s h : Nat} (H : Gadget q a (2*s) h)
    (hs : 0 < s) : ∀ t, t+2 ≤ h →
    ∃ G : Gadget (q+1) (s+a) ((t+2)*s) (2*h),
      vertexCount G ≤ vertexCount H *
        ∑ i ∈ Finset.range (t+1), (coverBudget s h * outputCount H)^i ∧
      outputCount G ≤ outputCount H * (coverBudget s h * outputCount H)^t := by
  intro t
  induction t with
  | zero =>
    intro ht
    let G := promote H (show q ≤ q+1 by omega)
      (show a ≤ s+a by omega) (show h ≤ 2*h by omega)
    refine ⟨G, ?_, ?_⟩
    · simp [G]
    · simp [G]
  | succ t ih =>
    intro ht
    obtain ⟨G, hV, hM⟩ := ih (by omega)
    have hh : 0 < h := by omega
    have hlow : s ≤ (t+2)*s := by nlinarith
    have hpos : 0 < (t+2)*s := Nat.mul_pos (by omega) hs
    have hupper : (t+2)*s ≤ s*h := by nlinarith
    have hB : (t+2)*s ≤ h*s := by nlinarith
    let F := chooseBoundedPicks G s h (h*s) hh hlow hpos hupper hB
    let G' := expand G H F (Nat.le_refl _) (show h+h ≤ 2*h+1 by omega)
    have hvertices : vertexCount G' ≤ vertexCount H *
        ∑ i ∈ Finset.range (t+1+1), (coverBudget s h * outputCount H)^i := by
      change vertexCount (expand G H F _ _) ≤ _
      rw [expand_vertexCount]
      change vertexCount G + (outputCount G * coverBudget s h) * vertexCount H ≤ _
      calc
        _ ≤ vertexCount H *
            (∑ i ∈ Finset.range (t+1), (coverBudget s h * outputCount H)^i) +
            ((outputCount H * (coverBudget s h * outputCount H)^t) * coverBudget s h) *
              vertexCount H :=
          Nat.add_le_add hV (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM))
        _ = _ := by
          rw [Finset.sum_range_succ (fun i => (coverBudget s h * outputCount H)^i) (t+1), pow_succ]
          ring
    have houtputs : outputCount G' ≤
        outputCount H * (coverBudget s h * outputCount H)^(t+1) := by
      change outputCount (expand G H F _ _) ≤ _
      rw [expand_outputCount]
      change (outputCount G * coverBudget s h) * outputCount H ≤ _
      calc
        _ ≤ ((outputCount H * (coverBudget s h * outputCount H)^t) * coverBudget s h) *
            outputCount H :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
        _ = _ := by rw [pow_succ]; ring
    have hex : ∃ Gnew : Gadget (q+1) (s+a) ((t+2)*s-s+2*s) (2*h),
        vertexCount Gnew ≤ vertexCount H *
          ∑ i ∈ Finset.range (t+1+1), (coverBudget s h * outputCount H)^i ∧
        outputCount Gnew ≤ outputCount H * (coverBudget s h * outputCount H)^(t+1) :=
      ⟨G', hvertices, houtputs⟩
    have hsize : (t+2)*s-s+2*s = (t+1+2)*s := by
      have hsub := Nat.sub_add_cancel hlow
      nlinarith
    rw [hsize] at hex
    exact hex

theorem boost_exists {q a s h : Nat} (H : Gadget q a (2*s) h)
    (hs : 0 < s) (hh : 2 ≤ h) :
    ∃ G : Gadget (q+1) (s+a) (h*s) (2*h),
      vertexCount G ≤ vertexCount H *
        ∑ i ∈ Finset.range (h-1), (coverBudget s h * outputCount H)^i ∧
      outputCount G ≤ outputCount H * (coverBudget s h * outputCount H)^(h-2) := by
  have hex := iterate_exists H hs (h-2) (by omega)
  have hsize : h-2+2 = h := by omega
  have hcount : h-2+1 = h-1 := by omega
  rw [hsize, hcount] at hex
  exact hex

#print axioms iterate_exists
#print axioms boost_exists

end BalancedGadget
