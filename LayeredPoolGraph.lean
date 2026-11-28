import OrderedPoolGraph

/-!
# Coverage needed only at actual pools

The round-two construction is unchanged.  The proof below isolates the
weaker hypothesis actually used by its color-cap argument: coverage is needed
only for pools at histories that are expanded in the finite graph.
-/

namespace PoolGraph.Selection

variable {d Q T : Nat} (S : PoolGraph.Selection d Q T)

def PathCoversHeavyColors : Prop :=
  ∀ h : PoolGraph.History Q, h.length < T →
    ∀ c : PoolGraph.Vertex d Q T → Fin d, ∃ b : Fin Q,
      ∀ k : Fin d, 2*d ≤ ((S.pool h).filter (fun v => c v = k)).card →
        ∃ u ∈ S.pick (S.pool h) b, c u = k

theorem extend_color_cap_of_pathCover (hcover : S.PathCoversHeavyColors)
    (c : PoolGraph.Vertex d Q T → Fin d) (hc : S.ProperColoring c)
    {h : PoolGraph.History Q} (hlen : h.length < T)
    (hcap : ∀ k : Fin d, ((S.pool h).filter (fun v => c v = k)).card ≤ 4*d) :
    ∃ b : Fin Q, ∀ k : Fin d,
      ((S.pool (b :: h)).filter (fun v => c v = k)).card ≤ 4*d := by
  classical
  obtain ⟨b, hb⟩ := hcover h hlen c
  refine ⟨b, ?_⟩
  have hbatch : (@PoolGraph.batch d Q T (b :: h)).card ≤ 2*d := by
    rw [PoolGraph.batch_card (by simp) (by simp only [List.length_cons]; omega)]
  apply PoolColorCounts.pool_step_cap (S.pool h) (S.pick (S.pool h) b)
    (PoolGraph.batch (b :: h)) c hcap hbatch
  intro k hk v hv
  obtain ⟨u, hu, huc⟩ := hb k hk
  intro hvk
  apply hc u v (Or.inl ?_) (huc.trans hvk.symm)
  rw [S.attachment_of_mem_batch hv]
  exact hu

theorem exists_capped_pool_of_pathCover (hcover : S.PathCoversHeavyColors)
    (c : PoolGraph.Vertex d Q T → Fin d) (hc : S.ProperColoring c) :
    ∀ n, n ≤ T → ∃ h : PoolGraph.History Q, h.length = n ∧
      ∀ k : Fin d, ((S.pool h).filter (fun v => c v = k)).card ≤ 4*d := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨[], rfl, ?_⟩
    intro k
    have hf := Finset.card_filter_le (PoolGraph.initial d Q T) (fun v => c v = k)
    rw [PoolGraph.initial_card] at hf
    change ((PoolGraph.initial d Q T).filter (fun v => c v = k)).card ≤ 4*d
    omega
  | succ n ih =>
    intro hn
    obtain ⟨h, hlen, hcap⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := S.extend_color_cap_of_pathCover hcover c hc (by omega) hcap
    exact ⟨b :: h, by simp [hlen], hb⟩

theorem not_d_colorable_of_pathCover (hd : 0 < d) (hdepth : 4*d ≤ T)
    (hcover : S.PathCoversHeavyColors) :
    ¬ ∃ c : PoolGraph.Vertex d Q T → Fin d, S.ProperColoring c := by
  rintro ⟨c, hc⟩
  obtain ⟨h, hlen, hcap⟩ :=
    S.exists_capped_pool_of_pathCover hcover c hc (4*d) hdepth
  have hupper := PoolColorCounts.pool_card_le (S.pool h) c hcap
  have hexact := S.pool_card (show h.length ≤ T by omega)
  rw [hlen] at hexact
  have hpoly : d + d*(4*d) = d + 4*d^2 := by ring
  rw [hpoly] at hexact
  omega

theorem chromaticNumber_eq_of_pathCover (hd : 0 < d) (hdepth : 4*d ≤ T)
    (hcover : S.PathCoversHeavyColors) :
    S.graph.chromaticNumber = (d : ENat)+1 := by
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨S.colorable_succ, ?_⟩
  intro hc
  obtain ⟨c⟩ := hc
  exact S.not_d_colorable_of_pathCover hd hdepth hcover ⟨c, fun _ _ h => c.valid h⟩

#print axioms chromaticNumber_eq_of_pathCover

end PoolGraph.Selection
