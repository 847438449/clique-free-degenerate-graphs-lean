import TopGadgetExpansion
import TopBoundedPicks
import OrderedGreedy

/-! Full finite top-level conversion from two actual input gadgets.
This constructs the output graph and proves its chromatic number and size.
The remaining family/asymptotic specialization is a separate task. -/

namespace TopGadget

open BalancedGadget
open scoped BigOperators

def poolSize (b s t : Nat) : Nat := b+t*(b-s)
def coverBudget (d b s h : Nat) : Nat := 8^b*(d*poolSize b s h+1)

theorem pool_bounds (b s h t : Nat) (hh : 0 < h) (ht : t ≤ h) :
    b ≤ poolSize b s t ∧ poolSize b s t ≤ poolSize b s h ∧
      poolSize b s t ≤ 2*b*h := by
  have hmul := Nat.mul_le_mul_right (b-s) ht
  have hsub := Nat.sub_le b s
  have hmul2 := Nat.mul_le_mul_left h hsub
  dsimp [poolSize]
  constructor
  · omega
  · constructor
    · omega
    · nlinarith

theorem iterate_exists {q d a b h aterm bterm hterm s : Nat}
    (H : Gadget q a b h) (T : Gadget q aterm bterm hterm)
    (hd : 0 < d) (hh : 0 < h) (hb : 4*d ≤ b)
    (hg : s+a ≤ d) (htm : s+1+aterm ≤ d)
    (hterminal : ¬ T.graph.Colorable (d-(s+1))) :
    ∀ t, t ≤ h → ∃ G : Stage (q+1) d (poolSize b s t) (2*h),
      G.vertexCount ≤ (vertexCount H+vertexCount T) *
        ∑ i ∈ Finset.range (t+1), (coverBudget d b s h * outputCount H)^i ∧
      G.outputCount ≤ outputCount H * (coverBudget d b s h * outputCount H)^t := by
  have hsb : s ≤ b := by omega
  have had : a ≤ d := by omega
  have hbpos : 0 < b := by omega
  intro t
  induction t with
  | zero =>
    intro ht
    rw [show poolSize b s 0 = b by simp [poolSize]]
    let G := ofGadget H (show q ≤ q+1 by omega) had (show h ≤ 2*h by omega)
    refine ⟨G, ?_, ?_⟩
    · simpa [G] using (Nat.le_add_right (vertexCount H) (vertexCount T))
    · simp [G]
  | succ t ih =>
    intro ht
    obtain ⟨G, hV, hM⟩ := ih (by omega)
    have hpb := pool_bounds b s h t hh (by omega)
    have hlow : s ≤ poolSize b s t := hsb.trans hpb.1
    have hlowp : s+1 ≤ poolSize b s t := by omega
    have hpos : 0 < poolSize b s t := hbpos.trans_le hpb.1
    let Fg := chooseBoundedGrowth G b s h (poolSize b s h) hsb hlow hpos hpb.2.2 hpb.2.1
    let Ft := chooseBoundedTerminal G b (s+1) h (poolSize b s h)
      (show s+1 ≤ b by omega) hlowp hpos hpb.2.2 hpb.2.1
    let G' := expand G H T Fg Ft hg htm hterminal (show h+h ≤ 2*h+1 by omega)
    have hvertices : G'.vertexCount ≤ (vertexCount H+vertexCount T) *
        ∑ i ∈ Finset.range (t+1+1), (coverBudget d b s h * outputCount H)^i := by
      change (expand G H T Fg Ft _ _ _ _).vertexCount ≤ _
      rw [expand_vertexCount]
      change G.vertexCount + (G.outputCount * coverBudget d b s h) * vertexCount T +
        (G.outputCount * coverBudget d b s h) * vertexCount H ≤ _
      calc
        _ = G.vertexCount + (G.outputCount * coverBudget d b s h) *
            (vertexCount H+vertexCount T) := by ring
        _ ≤ (vertexCount H+vertexCount T) *
            (∑ i ∈ Finset.range (t+1), (coverBudget d b s h * outputCount H)^i) +
            ((outputCount H * (coverBudget d b s h * outputCount H)^t) * coverBudget d b s h) *
              (vertexCount H+vertexCount T) :=
          Nat.add_le_add hV (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM))
        _ = _ := by
          rw [Finset.sum_range_succ
            (fun i => (coverBudget d b s h * outputCount H)^i) (t+1), pow_succ]
          ring
    have houtputs : G'.outputCount ≤
        outputCount H * (coverBudget d b s h * outputCount H)^(t+1) := by
      change (expand G H T Fg Ft _ _ _ _).outputCount ≤ _
      rw [expand_outputCount]
      change (G.outputCount * coverBudget d b s h) * outputCount H ≤ _
      calc
        _ ≤ ((outputCount H * (coverBudget d b s h * outputCount H)^t) *
            coverBudget d b s h) * outputCount H :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
        _ = _ := by rw [pow_succ]; ring
    have hex : ∃ Gnew : Stage (q+1) d (poolSize b s t-s+b) (2*h),
        Gnew.vertexCount ≤ (vertexCount H+vertexCount T) *
          ∑ i ∈ Finset.range (t+1+1), (coverBudget d b s h * outputCount H)^i ∧
        Gnew.outputCount ≤ outputCount H * (coverBudget d b s h * outputCount H)^(t+1) :=
      ⟨G', hvertices, houtputs⟩
    have hsize : poolSize b s t-s+b = poolSize b s (t+1) := by
      have hx := Nat.sub_add_cancel hsb
      have hy := Nat.sub_add_cancel hlow
      dsimp [poolSize] at *
      nlinarith
    rw [hsize] at hex
    exact hex

theorem forcing_exists {q d a b h aterm bterm hterm s : Nat}
    (H : Gadget q a b h) (T : Gadget q aterm bterm hterm)
    (hd : 0 < d) (hh : 0 < h) (hb : 4*d ≤ b)
    (hg : s+a ≤ d) (htm : s+1+aterm ≤ d)
    (hterminal : ¬ T.graph.Colorable (d-(s+1))) :
    ∃ G : Stage (q+1) d (poolSize b s h) (2*h),
      G.vertexCount ≤ (vertexCount H+vertexCount T) *
        ∑ i ∈ Finset.range (h+1), (coverBudget d b s h * outputCount H)^i ∧
      G.graph.chromaticNumber = (d : ENat)+1 := by
  obtain ⟨G, hV, _⟩ := iterate_exists H T hd hh hb hg htm hterminal h (Nat.le_refl _)
  refine ⟨G, hV, ?_⟩
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨BlockAttachment.colorable_of_backBound G.label_injective G.backBound, ?_⟩
  intro hcol
  obtain ⟨c⟩ := hcol
  obtain ⟨p, hp⟩ := G.balanced c (fun _ _ huv => c.valid huv)
  letI : DecidableEq (Fin d) := Classical.decEq _
  have hcap : GeneralPoolCounts.ColorCap (G.pool p) c (2*h) := by
    intro k
    exact hp k
  have hcard : (G.pool p).card ≤ d*(2*h) := by
    have heq : (G.pool p).card =
        ∑ k : Fin d, ((G.pool p).filter (fun v => c v = k)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [heq]
    calc
      _ ≤ ∑ _k : Fin d, 2*h := Finset.sum_le_sum (fun k _ => hcap k)
      _ = d*(2*h) := by simp
  rw [G.pool_card] at hcard
  have hsb : s ≤ b := by omega
  have hsub := Nat.sub_add_cancel hsb
  have hgrowth : 3*d ≤ b-s := by omega
  have hm := Nat.mul_le_mul_left h hgrowth
  dsimp [poolSize] at hcard
  nlinarith

#print axioms iterate_exists
#print axioms forcing_exists

end TopGadget
