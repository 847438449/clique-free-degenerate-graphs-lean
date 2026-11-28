import MonteCarloSchedule
import LayeredPoolGraph

/-!
# A fixed graph for every sampled schedule

The graph is defined before any coloring is considered.  At actual histories
only the sampled family for the corresponding pool size is used.  Off-grid
pool sizes receive arbitrary subsets solely to make the selection rule total;
no covering-family existence theorem is used for those sizes.
-/

namespace PoolMonteCarlo

open PoolGraph

noncomputable def poolIndexEquiv {V : Type*} [DecidableEq V]
    (U : Finset V) {n : Nat} (hn : U.card = n) : Fin n ≃ U :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fin, Fintype.card_coe] using hn.symm)

noncomputable def sampledSubset {V : Type*} [DecidableEq V]
    {d : Nat} (U : Finset V) (t : Fin (4*d)) (hU : U.card = poolSize d t)
    (f : Fin d → Fin (poolSize d t)) : Finset V :=
  (PoolCover.padSample (by simpa only [Fintype.card_fin] using (poolSize_bounds d t).1) f).image
    (fun i => (poolIndexEquiv U hU i).val)

theorem sampledSubset_subset {V : Type*} [DecidableEq V]
    {d : Nat} (U : Finset V) (t : Fin (4*d)) (hU : U.card = poolSize d t)
    (f : Fin d → Fin (poolSize d t)) : sampledSubset U t hU f ⊆ U := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact (poolIndexEquiv U hU i).property

theorem sampledSubset_card {V : Type*} [DecidableEq V]
    {d : Nat} (U : Finset V) (t : Fin (4*d)) (hU : U.card = poolSize d t)
    (f : Fin d → Fin (poolSize d t)) : (sampledSubset U t hU f).card = d := by
  have hinj : Function.Injective (fun i => (poolIndexEquiv U hU i).val) := by
    intro i j hij
    exact (poolIndexEquiv U hU).injective (Subtype.ext hij)
  rw [sampledSubset, Finset.card_image_of_injective _ hinj]
  exact PoolCover.padSample_card _ _

theorem sampledSubset_cover {V : Type*} [DecidableEq V]
    {d confidence : Nat} (σ : Schedule d confidence) (hgood : ScheduleGood σ)
    (U : Finset V) (t : Fin (4*d)) (hU : U.card = poolSize d t) :
    ∀ c : V → Fin d, ∃ b : Fin (sampleCount d confidence), ∀ k : Fin d,
      2*d ≤ (U.filter (fun v => c v = k)).card →
        ∃ v ∈ sampledSubset U t hU (σ t b), c v = k := by
  classical
  intro c
  let e := poolIndexEquiv U hU
  obtain ⟨b, hb⟩ := hgood t (fun i => c (e i).val)
  refine ⟨b, ?_⟩
  intro k hk
  have heq : ((Finset.univ : Finset (Fin (poolSize d t))).filter
      (fun i => c (e i).val = k)).card = (U.filter (fun v => c v = k)).card := by
    apply Finset.card_bij (fun i _ => (e i).val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).property, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact e.injective (Subtype.ext hij)
    · intro v hv
      obtain ⟨hv, hcv⟩ := Finset.mem_filter.mp hv
      refine ⟨e.symm ⟨v, hv⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hcv
      · simp
  have hk' : 2*d ≤ (PoolCover.colorFiber (fun i => c (e i).val) k).card := by
    change 2*d ≤ ((Finset.univ : Finset (Fin (poolSize d t))).filter
      (fun i => c (e i).val = k)).card
    rw [heq]
    exact hk
  obtain ⟨i, hi⟩ := hb k hk'
  refine ⟨(e (σ t b i)).val, ?_, hi⟩
  apply Finset.mem_image.mpr
  exact ⟨σ t b i, PoolCover.mem_padSample _ _ i, rfl⟩

noncomputable def selectionPick {V : Type*} [DecidableEq V]
    {d confidence : Nat} (σ : Schedule d confidence) (U : Finset V) :
    Fin (sampleCount d confidence) → Finset V := by
  classical
  exact if h : ∃ t : Fin (4*d), U.card = poolSize d t then
    fun b => sampledSubset U (Classical.choose h) (Classical.choose_spec h)
      (σ (Classical.choose h) b)
  else if hlo : d ≤ U.card then
    fun _ => Classical.choose (Finset.exists_subset_card_eq hlo)
  else fun _ => ∅

theorem selectionPick_subset {V : Type*} [DecidableEq V]
    {d confidence : Nat} (σ : Schedule d confidence) (U : Finset V)
    (b : Fin (sampleCount d confidence)) : selectionPick σ U b ⊆ U := by
  classical
  unfold selectionPick
  split_ifs with h hlo
  · exact sampledSubset_subset _ _ _ _
  · exact (Classical.choose_spec (Finset.exists_subset_card_eq hlo)).1
  · exact Finset.empty_subset U

theorem selectionPick_card {V : Type*} [DecidableEq V]
    {d confidence : Nat} (σ : Schedule d confidence) (U : Finset V)
    (b : Fin (sampleCount d confidence)) (hlo : d ≤ U.card) :
    (selectionPick σ U b).card = d := by
  classical
  unfold selectionPick
  split_ifs with h
  · exact sampledSubset_card _ _ _ _
  · exact (Classical.choose_spec (Finset.exists_subset_card_eq hlo)).2

theorem selectionPick_cover {V : Type*} [DecidableEq V]
    {d confidence : Nat} (σ : Schedule d confidence) (hgood : ScheduleGood σ)
    (U : Finset V) (hgrid : ∃ t : Fin (4*d), U.card = poolSize d t) :
    ∀ c : V → Fin d, ∃ b : Fin (sampleCount d confidence), ∀ k : Fin d,
      2*d ≤ (U.filter (fun v => c v = k)).card →
        ∃ v ∈ selectionPick σ U b, c v = k := by
  classical
  simpa only [selectionPick, dif_pos hgrid] using
    sampledSubset_cover σ hgood U (Classical.choose hgrid) (Classical.choose_spec hgrid)

noncomputable def sampledSelection {d confidence : Nat} (σ : Schedule d confidence) :
    PoolGraph.Selection d (sampleCount d confidence) (4*d) where
  pick := selectionPick σ
  subset := selectionPick_subset σ
  card := selectionPick_card σ

noncomputable def sampledGraph {d confidence : Nat} (σ : Schedule d confidence) :=
  (sampledSelection σ).graph

theorem sampledSelection_pathCover {d confidence : Nat}
    (σ : Schedule d confidence) (hgood : ScheduleGood σ) :
    (sampledSelection σ).PathCoversHeavyColors := by
  intro h hlen
  apply selectionPick_cover σ hgood
  refine ⟨⟨h.length, hlen⟩, ?_⟩
  exact (sampledSelection σ).pool_card (Nat.le_of_lt hlen)

theorem sampledGraph_chromatic_of_good {d confidence : Nat} (hd : 0 < d)
    (σ : Schedule d confidence) (hgood : ScheduleGood σ) :
    (sampledGraph σ).chromaticNumber = (d : ENat)+1 :=
  (sampledSelection σ).chromaticNumber_eq_of_pathCover hd (Nat.le_refl _)
    (sampledSelection_pathCover σ hgood)

theorem sampledGraph_triangle_free {d confidence : Nat} (σ : Schedule d confidence) :
    ∀ a b c, (sampledGraph σ).Adj a b → (sampledGraph σ).Adj b c →
      (sampledGraph σ).Adj c a → False :=
  (sampledSelection σ).triangle_free

theorem sampledGraph_degenerate {d confidence : Nat} (σ : Schedule d confidence) :
    StrategyTree.Strategy.Degenerate (sampledGraph σ) d :=
  (sampledSelection σ).degenerate

noncomputable def graphFailures (d confidence : Nat) : Finset (Schedule d confidence) := by
  classical
  exact Finset.univ.filter (fun σ => (sampledGraph σ).chromaticNumber ≠ (d : ENat)+1)

/-- A genuine graph-output guarantee: the stated fraction bounds the schedules
whose constructed graph does not have chromatic number `d+1`. -/
theorem graph_failure_bound (d confidence : Nat) (hd : 0 < d) :
    2^(confidence+1) * (graphFailures d confidence).card ≤
      Fintype.card (Schedule d confidence) := by
  classical
  have hsub : graphFailures d confidence ⊆ failedSchedules d confidence := by
    intro σ hσ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hg
    exact (Finset.mem_filter.mp hσ).2 (sampledGraph_chromatic_of_good hd σ hg)
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
    (schedule_failure_bound d confidence)

#print axioms sampledGraph_chromatic_of_good
#print axioms sampledGraph_triangle_free
#print axioms sampledGraph_degenerate
#print axioms graph_failure_bound

end PoolMonteCarlo
