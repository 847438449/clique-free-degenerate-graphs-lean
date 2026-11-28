import TopGadgetCore
import BlockOrdering
import BlockClique

/-!
# Actual terminal-plus-growth stage

Both attachments are concrete finite graphs. The degree hypotheses below are
the separate old/new budgets; clique-freeness and the output-color property
of the resulting graph are proved, not supplied as hypotheses.
-/

namespace TopGadget

open BalancedGadget

def Stage.vertexCount {r d j cap : Nat} (G : Stage r d j cap) : Nat :=
  Fintype.card G.V

def Stage.outputCount {r d j cap : Nat} (G : Stage r d j cap) : Nat :=
  Fintype.card G.P

noncomputable def ofGadget {q r a d m h cap : Nat} (H : Gadget q a m h)
    (hqr : q ≤ r) (had : a ≤ d) (hcap : h ≤ cap) : Stage r d m cap where
  V := H.V
  finiteV := inferInstance
  decV := inferInstance
  P := H.P
  finiteP := inferInstance
  decP := inferInstance
  graph := H.graph
  label := H.label
  label_injective := H.label_injective
  backBound := by
    intro v
    obtain ⟨D, hD, hcard⟩ := H.backBound v
    exact ⟨D, hD, hcard.trans had⟩
  cliqueFree := SimpleGraph.CliqueFree.mono hqr H.cliqueFree
  pool := H.pool
  pool_card := H.pool_card
  pool_independent := H.pool_independent
  balanced := by
    intro c hc
    obtain ⟨p, hp⟩ := H.balanced (Fin d) c hc
    exact ⟨p, fun k => (hp k).trans hcap⟩

@[simp] theorem ofGadget_vertexCount {q r a d m h cap : Nat} (H : Gadget q a m h)
    (hqr : q ≤ r) (had : a ≤ d) (hcap : h ≤ cap) :
    (ofGadget H hqr had hcap).vertexCount = BalancedGadget.vertexCount H := rfl

@[simp] theorem ofGadget_outputCount {q r a d m h cap : Nat} (H : Gadget q a m h)
    (hqr : q ≤ r) (had : a ≤ d) (hcap : h ≤ cap) :
    (ofGadget H hqr had hcap).outputCount = BalancedGadget.outputCount H := rfl

noncomputable def expand {q d j cap a m h aterm bt ht s Qg Qt : Nat}
    (G : Stage (q+1) d j cap) (H : Gadget q a m h) (T : Gadget q aterm bt ht)
    (Fg : GrowthPicks G s h Qg) (Ft : TerminalPicks G (s+1) h Qt)
    (hdegreeGrowth : s+a ≤ d) (hdegreeTerminal : s+1+aterm ≤ d)
    (hterminal : ¬ T.graph.Colorable (d-(s+1)))
    (hbudget : h+h ≤ cap+1) : Stage (q+1) d (j-s+m) cap := by
  classical
  let Kt := G.P × Fin Qt
  let Kg := G.P × Fin Qg
  let St : Kt → Finset G.V := fun i => Ft.pick i.1 i.2
  let Bt : Kt → SimpleGraph T.V := fun _ => T.graph
  let Lt : Kt → T.V → Nat := fun _ => T.label
  let A := terminalGraph G T Ft
  let LA := BlockAttachment.attachLabel G.label Lt
  let S : Kg → Finset (G.V ⊕ (Kt × T.V)) := fun i =>
    (Fg.pick i.1 i.2).image (@BlockAttachment.old G.V T.V Kt)
  let B : Kg → SimpleGraph H.V := fun _ => H.graph
  let L : Kg → H.V → Nat := fun _ => H.label
  have hAback : BlockAttachment.BackBound A LA d := by
    have hb := BlockAttachment.attach_backBound G.graph Bt St G.label Lt d aterm (s+1)
      G.backBound (fun _ => T.backBound) (fun i => (Ft.card i.1 i.2).le)
    simpa only [A, LA, terminalGraph, Bt, St, Lt, Kt,
      max_eq_left hdegreeTerminal] using hb
  have hAlabel : Function.Injective LA :=
    BlockAttachment.attachLabel_injective G.label Lt G.label_injective
      (fun _ => T.label_injective)
  have hAfree : A.CliqueFree (q+1) := by
    apply BlockAttachment.attach_cliqueFree G.graph Bt St q G.cliqueFree
      (fun _ => T.cliqueFree)
    intro i u hu v hv
    exact G.pool_independent i.1 u (Ft.subset i.1 i.2 hu)
      v (Ft.subset i.1 i.2 hv)
  have hScard : ∀ i, (S i).card = s := by
    intro i
    dsimp [S]
    rw [Finset.card_image_of_injective _ BlockAttachment.old_injective, Fg.card]
  have hSsub : ∀ i, S i ⊆
      (G.pool i.1).image (@BlockAttachment.old G.V T.V Kt) := by
    intro i
    exact Finset.image_subset_image (Fg.subset i.1 i.2)
  have hSind : ∀ i, BlockAttachment.Independent A (S i) := by
    intro i
    apply BlockAttachment.old_independent G.graph Bt St (Fg.pick i.1 i.2)
    intro u hu v hv
    exact G.pool_independent i.1 u (Fg.subset i.1 i.2 hu)
      v (Fg.subset i.1 i.2 hv)
  refine {
    V := (G.V ⊕ (Kt × T.V)) ⊕ (Kg × H.V)
    finiteV := inferInstance
    decV := inferInstance
    P := Kg × H.P
    finiteP := inferInstance
    decP := inferInstance
    graph := BlockAttachment.attach A B S
    label := BlockAttachment.attachLabel LA L
    label_injective := BlockAttachment.attachLabel_injective _ _ hAlabel
      (fun _ => H.label_injective)
    backBound := ?_
    cliqueFree := BlockAttachment.attach_cliqueFree A B S q hAfree
      (fun _ => H.cliqueFree) hSind
    pool := fun p => BlockAttachment.newPool
      ((G.pool p.1.1).image (@BlockAttachment.old G.V T.V Kt))
      (S p.1) p.1 (H.pool p.2)
    pool_card := ?_
    pool_independent := ?_
    balanced := expansion_balanced G H T Fg Ft hterminal hbudget }
  · have hb := BlockAttachment.attach_backBound A B S LA L d a s hAback
      (fun _ => H.backBound) (fun i => (hScard i).le)
    simpa only [max_eq_left hdegreeGrowth] using hb
  · intro p
    rw [BlockAttachment.newPool_card _ _ _ _ (hSsub p.1),
      Finset.card_image_of_injective _ BlockAttachment.old_injective,
      G.pool_card, hScard, H.pool_card]
  · intro p
    apply BlockAttachment.newPool_independent A B S
      ((G.pool p.1.1).image (@BlockAttachment.old G.V T.V Kt)) p.1 (H.pool p.2)
    · exact BlockAttachment.old_independent G.graph Bt St (G.pool p.1.1)
        (G.pool_independent p.1.1)
    · exact H.pool_independent p.2

theorem expand_vertexCount {q d j cap a m h aterm bt ht s Qg Qt : Nat}
    (G : Stage (q+1) d j cap) (H : Gadget q a m h) (T : Gadget q aterm bt ht)
    (Fg : GrowthPicks G s h Qg) (Ft : TerminalPicks G (s+1) h Qt)
    (hdegreeGrowth : s+a ≤ d) (hdegreeTerminal : s+1+aterm ≤ d)
    (hterminal : ¬ T.graph.Colorable (d-(s+1))) (hbudget : h+h ≤ cap+1) :
    (expand G H T Fg Ft hdegreeGrowth hdegreeTerminal hterminal hbudget).vertexCount =
      G.vertexCount + (G.outputCount * Qt) * BalancedGadget.vertexCount T +
        (G.outputCount * Qg) * BalancedGadget.vertexCount H := by
  change Fintype.card ((G.V ⊕ ((G.P × Fin Qt) × T.V)) ⊕ ((G.P × Fin Qg) × H.V)) =
    Fintype.card G.V + (Fintype.card G.P * Qt) * Fintype.card T.V +
      (Fintype.card G.P * Qg) * Fintype.card H.V
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem expand_outputCount {q d j cap a m h aterm bt ht s Qg Qt : Nat}
    (G : Stage (q+1) d j cap) (H : Gadget q a m h) (T : Gadget q aterm bt ht)
    (Fg : GrowthPicks G s h Qg) (Ft : TerminalPicks G (s+1) h Qt)
    (hdegreeGrowth : s+a ≤ d) (hdegreeTerminal : s+1+aterm ≤ d)
    (hterminal : ¬ T.graph.Colorable (d-(s+1))) (hbudget : h+h ≤ cap+1) :
    (expand G H T Fg Ft hdegreeGrowth hdegreeTerminal hterminal hbudget).outputCount =
      (G.outputCount * Qg) * BalancedGadget.outputCount H := by
  change Fintype.card ((G.P × Fin Qg) × H.P) =
    (Fintype.card G.P * Qg) * Fintype.card H.P
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]

#print axioms expand
#print axioms expand_vertexCount
#print axioms expand_outputCount

end TopGadget
