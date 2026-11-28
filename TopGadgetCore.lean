import BalancedGadgetCore
import TerminalPalette
import FiniteConditionalCover

/-! Fixed-palette stages for the proposed top recursion.  The main lemma
below is a local coloring statement about an actual twice-attached graph;
it is not the full K_r-free existence or size theorem. -/

namespace TopGadget

open FinitePoolCover BalancedGadget

noncomputable abbrev heavyCount {V : Type} {d : Nat}
    (J : Finset V) (c : V → Fin d) (h : Nat) : Nat :=
  FiniteConditionalCover.heavyCount J c h

structure Stage (r d j cap : Nat) where
  V : Type
  finiteV : Fintype V
  decV : DecidableEq V
  P : Type
  finiteP : Fintype P
  decP : DecidableEq P
  graph : SimpleGraph V
  label : V → Nat
  label_injective : Function.Injective label
  backBound : BlockAttachment.BackBound graph label d
  cliqueFree : graph.CliqueFree r
  pool : P → Finset V
  pool_card : ∀ p, (pool p).card = j
  pool_independent : ∀ p, BlockAttachment.Independent graph (pool p)
  balanced : ∀ c : V → Fin d, Proper graph c →
    ∃ p, ∀ k, colorCount (pool p) c k ≤ cap

attribute [instance] Stage.finiteV Stage.decV Stage.finiteP Stage.decP

structure GrowthPicks {r d j cap : Nat} (G : Stage r d j cap) (s h Q : Nat) where
  pick : G.P → Fin Q → Finset G.V
  subset : ∀ p b, pick p b ⊆ G.pool p
  card : ∀ p b, (pick p b).card = s
  covers : ∀ p (c : G.V → Fin d), heavyCount (G.pool p) c h ≤ s →
    ∃ b, ∀ k, h ≤ colorCount (G.pool p) c k → ∃ v ∈ pick p b, c v = k

structure TerminalPicks {r d j cap : Nat} (G : Stage r d j cap) (p h Q : Nat) where
  pick : G.P → Fin Q → Finset G.V
  subset : ∀ i b, pick i b ⊆ G.pool i
  card : ∀ i b, (pick i b).card = p
  rainbow : ∀ i (c : G.V → Fin d), p ≤ heavyCount (G.pool i) c h →
    ∃ b, ((pick i b).image c).card = p

noncomputable def chooseGrowth {r d j cap : Nat} (G : Stage r d j cap)
    (D s h : Nat) (hsD : s ≤ D) (hsj : s ≤ j) (hj : 0 < j)
    (hupper : j ≤ 2*D*h) : GrowthPicks G s h (8^D*(d*j+1)) := by
  classical
  have he p := FiniteConditionalCover.exists_growth_on_pool (G.pool p)
    D s h d j (G.pool_card p) hsD hsj hj hupper
  exact {
    pick := fun p => Classical.choose (he p)
    subset := fun p => (Classical.choose_spec (he p)).1
    card := fun p => (Classical.choose_spec (he p)).2.1
    covers := fun p => (Classical.choose_spec (he p)).2.2 }

noncomputable def chooseTerminal {r d j cap : Nat} (G : Stage r d j cap)
    (D p h : Nat) (hpD : p ≤ D) (hpj : p ≤ j) (hj : 0 < j)
    (hupper : j ≤ 2*D*h) : TerminalPicks G p h (8^D*(d*j+1)) := by
  classical
  have he i := FiniteConditionalCover.exists_rainbow_on_pool (G.pool i)
    D p h d j (G.pool_card i) hpD hpj hj hupper
  exact {
    pick := fun i => Classical.choose (he i)
    subset := fun i => (Classical.choose_spec (he i)).1
    card := fun i => (Classical.choose_spec (he i)).2.1
    rainbow := fun i => (Classical.choose_spec (he i)).2.2 }

noncomputable def terminalGraph {r d j cap q a b z p h Q : Nat}
    (G : Stage r d j cap) (T : Gadget q a b z) (F : TerminalPicks G p h Q) :=
  BlockAttachment.attach G.graph (fun _ : G.P × Fin Q => T.graph)
    (fun i => F.pick i.1 i.2)

theorem terminal_heavy_bound {r d j cap q a b z s h Q : Nat}
    (G : Stage r d j cap) (T : Gadget q a b z) (F : TerminalPicks G (s+1) h Q)
    (hterminal : ¬ T.graph.Colorable (d-(s+1)))
    (c : G.V ⊕ ((G.P × Fin Q) × T.V) → Fin d)
    (hc : Proper (terminalGraph G T F) c) (i : G.P) :
    heavyCount (G.pool i) (fun v => c (BlockAttachment.old v)) h ≤ s := by
  classical
  by_contra hsmall
  obtain ⟨b, hb⟩ := F.rainbow i (fun v => c (BlockAttachment.old v)) (by omega)
  let D := (F.pick i b).image (fun v => c (BlockAttachment.old v))
  let ct : T.graph.Coloring (Fin d) := {
    toFun := fun w => c (BlockAttachment.fresh (i,b) w)
    map_rel' := by
      intro u v huv
      exact hc _ _ ((BlockAttachment.adj_fresh _ _ _ (i,b) (i,b) u v).mpr ⟨rfl, huv⟩) }
  have havoid : ∀ w, ct w ∉ D := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp hw
    exact hc (BlockAttachment.old v) (BlockAttachment.fresh (i,b) w)
      ((BlockAttachment.adj_old_fresh _ _ _ v (i,b) w).mpr hv) hvw
  exact TerminalPalette.terminal_contradiction T.graph D hb hterminal ct havoid

theorem expansion_balanced {r d j cap q a m h qt aterm bterm hterm s Qg Qt : Nat}
    (G : Stage r d j cap) (H : Gadget q a m h) (T : Gadget qt aterm bterm hterm)
    (Fg : GrowthPicks G s h Qg) (Ft : TerminalPicks G (s+1) h Qt)
    (hterminal : ¬ T.graph.Colorable (d-(s+1)))
    (hbudget : h+h ≤ cap+1) :
    let A := terminalGraph G T Ft
    let S := fun i : G.P × Fin Qg =>
      (Fg.pick i.1 i.2).image (@BlockAttachment.old G.V T.V (G.P × Fin Qt))
    ∀ (c : (G.V ⊕ ((G.P × Fin Qt) × T.V)) ⊕ ((G.P × Fin Qg) × H.V) → Fin d),
      Proper (BlockAttachment.attach A (fun _ => H.graph) S) c →
      ∃ o : (G.P × Fin Qg) × H.P, ∀ k,
        colorCount (BlockAttachment.newPool
          ((G.pool o.1.1).image (@BlockAttachment.old G.V T.V (G.P × Fin Qt)))
          (S o.1) o.1 (H.pool o.2)) c k ≤ cap := by
  classical
  intro A S c hc
  let ca := fun v => c (BlockAttachment.old v)
  have hca : Proper A ca := by
    intro u v huv
    exact hc _ _ ((BlockAttachment.adj_old _ _ _ u v).mpr huv)
  let cg := fun v => ca (BlockAttachment.old v)
  have hcg : Proper G.graph cg := by
    intro u v huv
    exact hca _ _ ((BlockAttachment.adj_old _ _ _ u v).mpr huv)
  obtain ⟨p, hp⟩ := G.balanced cg hcg
  have hheavy : heavyCount (G.pool p) cg h ≤ s :=
    terminal_heavy_bound G T Ft hterminal ca hca p
  obtain ⟨b, hb⟩ := Fg.covers p cg hheavy
  have hnew : Proper H.graph (fun w => c (BlockAttachment.fresh (p,b) w)) := by
    intro u v huv
    exact hc _ _ ((BlockAttachment.adj_fresh _ _ _ (p,b) (p,b) u v).mpr ⟨rfl, huv⟩)
  obtain ⟨o, ho⟩ := H.balanced (Fin d) _ hnew
  refine ⟨((p,b),o), ?_⟩
  apply BalancedGadget.newPool_colorCap A (fun _ => H.graph) S
    ((G.pool p).image (@BlockAttachment.old G.V T.V (G.P × Fin Qt)))
    (p,b) (H.pool o) c hc h h cap hbudget
  · intro k
    simpa only [colorCount_image _ _ BlockAttachment.old_injective] using hp k
  · exact ho
  · intro k hk
    have hk' : h ≤ colorCount (G.pool p) cg k := by
      simpa only [colorCount_image _ _ BlockAttachment.old_injective] using hk
    obtain ⟨v, hv, hvk⟩ := hb k hk'
    exact ⟨BlockAttachment.old v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvk⟩

#print axioms terminal_heavy_bound
#print axioms expansion_balanced

end TopGadget
