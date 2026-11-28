import BalancedGadgetCore
import BlockOrdering
import BlockClique

/-! One actual round of the recursive balanced-output construction.
The result below constructs its graph; its hypotheses contain only the two
input gadgets and a finite-set covering family, not a prospective output
graph or a prospective output property. -/

namespace BalancedGadget

open FinitePoolCover

private def padIndex {Q R : Nat} (hQ : 0 < Q) (b : Fin R) : Fin Q :=
  if hb : b.val < Q then ⟨b.val, hb⟩ else ⟨0, hQ⟩

private theorem padIndex_castLE {Q R : Nat} (hQ : 0 < Q) (hQR : Q ≤ R)
    (b : Fin Q) : padIndex hQ (Fin.castLE hQR b) = b := by
  apply Fin.ext
  simp [padIndex, b.isLt]

noncomputable def enlargePicks {r a j cap s h Q R : Nat}
    {G : Gadget r a j cap} (F : Picks G s h Q) (hQ : 0 < Q) (hQR : Q ≤ R) :
    Picks G s h R := by
  refine {
    pick := fun p b => F.pick p (padIndex hQ b)
    subset := fun p b => F.subset p (padIndex hQ b)
    card := fun p b => F.card p (padIndex hQ b)
    covers := ?_ }
  intro p C c
  obtain ⟨b, hb⟩ := F.covers p C c
  refine ⟨Fin.castLE hQR b, ?_⟩
  simpa only [padIndex_castLE hQ hQR b] using hb

noncomputable def chooseBoundedPicks {r a j cap : Nat} (G : Gadget r a j cap)
    (s h B : Nat) (hh : 0 < h) (hsj : s ≤ j) (hj : 0 < j)
    (hupper : j ≤ s*h) (hjB : j ≤ B) : Picks G s h (8^s*(B*B+1)) := by
  apply enlargePicks (choosePicks G s h hh hsj hj hupper)
  · positivity
  · exact Nat.mul_le_mul_left _ (by nlinarith)

noncomputable def expand {q A j cap a m h s Q : Nat}
    (G : Gadget (q+1) A j cap) (H : Gadget q a m h) (F : Picks G s h Q)
    (hdegree : s+a ≤ A) (hbudget : h+h ≤ cap+1) :
    Gadget (q+1) A (j-s+m) cap := by
  classical
  let K := G.P × Fin Q
  let S : K → Finset G.V := fun i => F.pick i.1 i.2
  let B : K → SimpleGraph H.V := fun _ => H.graph
  let L : K → H.V → Nat := fun _ => H.label
  refine {
    V := G.V ⊕ (K × H.V)
    finiteV := inferInstance
    decV := inferInstance
    P := K × H.P
    finiteP := inferInstance
    decP := inferInstance
    graph := BlockAttachment.attach G.graph B S
    label := BlockAttachment.attachLabel G.label L
    label_injective := BlockAttachment.attachLabel_injective _ _
      G.label_injective (fun _ => H.label_injective)
    backBound := ?_
    cliqueFree := ?_
    pool := fun p => BlockAttachment.newPool (G.pool p.1.1) (S p.1) p.1 (H.pool p.2)
    pool_card := ?_
    pool_independent := ?_
    balanced := expand_balanced G H F hbudget }
  · have hb := BlockAttachment.attach_backBound G.graph B S G.label L A a s
      G.backBound (fun _ => H.backBound) (fun i => (F.card i.1 i.2).le)
    simpa only [max_eq_left hdegree] using hb
  · apply BlockAttachment.attach_cliqueFree G.graph B S q G.cliqueFree
      (fun _ => H.cliqueFree)
    intro i u hu v hv
    exact G.pool_independent i.1 u (F.subset i.1 i.2 hu) v (F.subset i.1 i.2 hv)
  · intro p
    rw [BlockAttachment.newPool_card _ _ _ _ (F.subset p.1.1 p.1.2),
      G.pool_card, F.card, H.pool_card]
  · intro p
    exact BlockAttachment.newPool_independent G.graph B S (G.pool p.1.1)
      p.1 (H.pool p.2) (G.pool_independent p.1.1) (H.pool_independent p.2)

theorem expand_vertexCount {q A j cap a m h s Q : Nat}
    (G : Gadget (q+1) A j cap) (H : Gadget q a m h) (F : Picks G s h Q)
    (hdegree : s+a ≤ A) (hbudget : h+h ≤ cap+1) :
    vertexCount (expand G H F hdegree hbudget) =
      vertexCount G + (outputCount G * Q) * vertexCount H := by
  change Fintype.card (G.V ⊕ ((G.P × Fin Q) × H.V)) =
    Fintype.card G.V + (Fintype.card G.P * Q) * Fintype.card H.V
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]

theorem expand_outputCount {q A j cap a m h s Q : Nat}
    (G : Gadget (q+1) A j cap) (H : Gadget q a m h) (F : Picks G s h Q)
    (hdegree : s+a ≤ A) (hbudget : h+h ≤ cap+1) :
    outputCount (expand G H F hdegree hbudget) =
      (outputCount G * Q) * outputCount H := by
  change Fintype.card ((G.P × Fin Q) × H.P) =
    (Fintype.card G.P * Q) * Fintype.card H.P
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]

#print axioms expand
#print axioms expand_vertexCount
#print axioms expand_outputCount

end BalancedGadget
