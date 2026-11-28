import BlockAttachment

/-! A genuine greedy coloring for the explicit ordering interface. -/

namespace BlockAttachment

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {L : V → Nat} {d : Nat}

noncomputable def backSet (hB : BackBound G L d) (v : V) : Finset V :=
  Classical.choose (hB v)

theorem mem_backSet (hB : BackBound G L d) (v u : V) :
    u ∈ backSet hB v ↔ L u < L v ∧ G.Adj u v :=
  (Classical.choose_spec (hB v)).1 u

theorem backSet_card_le (hB : BackBound G L d) (v : V) : (backSet hB v).card ≤ d :=
  (Classical.choose_spec (hB v)).2

noncomputable def orderedGreedy (hB : BackBound G L d) (v : V) : Fin (d+1) :=
  PoolGraph.unusedColor ((backSet hB v).attach.image
    (fun u => orderedGreedy hB u.val))
    (le_trans Finset.card_image_le (by simpa using backSet_card_le hB v))
termination_by L v
decreasing_by
  classical
  exact ((mem_backSet hB v u.val).mp u.property).1

theorem orderedGreedy_ne_of_mem (hB : BackBound G L d) {u v : V}
    (hu : u ∈ backSet hB v) : orderedGreedy hB u ≠ orderedGreedy hB v := by
  intro heq
  have hnot : orderedGreedy hB v ∉
      (backSet hB v).attach.image (fun x => orderedGreedy hB x.val) := by
    rw [orderedGreedy]
    exact PoolGraph.unusedColor_not_mem _ _
  apply hnot
  exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, heq⟩

theorem colorable_of_backBound (hL : Function.Injective L) (hB : BackBound G L d) :
    G.Colorable (d+1) := by
  refine ⟨SimpleGraph.Coloring.mk (orderedGreedy hB) ?_⟩
  intro u v huv
  have hne : L u ≠ L v := fun h => huv.ne (hL h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact orderedGreedy_ne_of_mem hB ((mem_backSet hB v u).mpr ⟨h, huv⟩)
  · exact (orderedGreedy_ne_of_mem hB
      ((mem_backSet hB u v).mpr ⟨h, huv.symm⟩)).symm

theorem degenerate_of_backBound (hL : Function.Injective L) (hB : BackBound G L d) :
    StrategyTree.Strategy.Degenerate G d := by
  classical
  intro U hne
  obtain ⟨v, hv, hmax⟩ := U.exists_max_image L hne
  refine ⟨v, hv, U.filter (fun u => G.Adj u v), ?_, ?_⟩
  · intro u
    exact Finset.mem_filter
  · apply le_trans (Finset.card_le_card (t := backSet hB v) ?_) (backSet_card_le hB v)
    intro u hu
    obtain ⟨huU, huv⟩ := Finset.mem_filter.mp hu
    have hle := hmax u huU
    have hneL : L u ≠ L v := fun h => huv.ne (hL h)
    apply (mem_backSet hB v u).mpr
    exact ⟨by omega, huv⟩

#print axioms colorable_of_backBound
#print axioms degenerate_of_backBound

end BlockAttachment
