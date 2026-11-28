import TopGadgetCore

namespace TopGadget

private def padIndex {Q R : Nat} (hQ : 0 < Q) (b : Fin R) : Fin Q :=
  if hb : b.val < Q then ⟨b.val, hb⟩ else ⟨0, hQ⟩

private theorem padIndex_castLE {Q R : Nat} (hQ : 0 < Q) (hQR : Q ≤ R)
    (b : Fin Q) : padIndex hQ (Fin.castLE hQR b) = b := by
  apply Fin.ext
  simp [padIndex, b.isLt]

noncomputable def enlargeGrowth {r d j cap s h Q R : Nat}
    {G : Stage r d j cap} (F : GrowthPicks G s h Q) (hQ : 0 < Q) (hQR : Q ≤ R) :
    GrowthPicks G s h R := by
  refine {
    pick := fun p b => F.pick p (padIndex hQ b)
    subset := fun p b => F.subset p (padIndex hQ b)
    card := fun p b => F.card p (padIndex hQ b)
    covers := ?_ }
  intro p c hc
  obtain ⟨b, hb⟩ := F.covers p c hc
  refine ⟨Fin.castLE hQR b, ?_⟩
  simpa only [padIndex_castLE hQ hQR b] using hb

noncomputable def enlargeTerminal {r d j cap p h Q R : Nat}
    {G : Stage r d j cap} (F : TerminalPicks G p h Q) (hQ : 0 < Q) (hQR : Q ≤ R) :
    TerminalPicks G p h R := by
  refine {
    pick := fun i b => F.pick i (padIndex hQ b)
    subset := fun i b => F.subset i (padIndex hQ b)
    card := fun i b => F.card i (padIndex hQ b)
    rainbow := ?_ }
  intro i c hc
  obtain ⟨b, hb⟩ := F.rainbow i c hc
  refine ⟨Fin.castLE hQR b, ?_⟩
  simpa only [padIndex_castLE hQ hQR b] using hb

noncomputable def chooseBoundedGrowth {r d j cap : Nat} (G : Stage r d j cap)
    (D s h L : Nat) (hsD : s ≤ D) (hsj : s ≤ j) (hj : 0 < j)
    (hupper : j ≤ 2*D*h) (hjL : j ≤ L) : GrowthPicks G s h (8^D*(d*L+1)) := by
  apply enlargeGrowth (chooseGrowth G D s h hsD hsj hj hupper)
  · positivity
  · exact Nat.mul_le_mul_left _ (by nlinarith)

noncomputable def chooseBoundedTerminal {r d j cap : Nat} (G : Stage r d j cap)
    (D p h L : Nat) (hpD : p ≤ D) (hpj : p ≤ j) (hj : 0 < j)
    (hupper : j ≤ 2*D*h) (hjL : j ≤ L) : TerminalPicks G p h (8^D*(d*L+1)) := by
  apply enlargeTerminal (chooseTerminal G D p h hpD hpj hj hupper)
  · positivity
  · exact Nat.mul_le_mul_left _ (by nlinarith)

#print axioms chooseBoundedGrowth
#print axioms chooseBoundedTerminal

end TopGadget
