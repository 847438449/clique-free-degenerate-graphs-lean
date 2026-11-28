import BalancedGadgetCore

/-! Edgeless base case and monotonicity of the concrete balanced gadget. -/

namespace BalancedGadget

noncomputable def base (y : Nat) : Gadget 2 0 y y := by
  classical
  exact {
    V := Fin y
    finiteV := inferInstance
    decV := inferInstance
    P := Unit
    finiteP := inferInstance
    decP := inferInstance
    graph := ⊥
    label := Fin.val
    label_injective := Fin.val_injective
    backBound := by
      intro v
      refine ⟨∅, ?_, by simp⟩
      intro u
      simp
    cliqueFree := SimpleGraph.cliqueFree_bot (by decide)
    pool := fun _ => Finset.univ
    pool_card := by intro p; simp
    pool_independent := by
      intro p u hu v hv
      simp
    balanced := by
      intro C c hc
      refine ⟨(), ?_⟩
      intro k
      simpa [FinitePoolCover.colorCount] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin y)) (fun v => c v = k)) }

@[simp] theorem base_vertexCount (y : Nat) : vertexCount (base y) = y := by
  change Fintype.card (Fin y) = y
  exact Fintype.card_fin y

@[simp] theorem base_outputCount (y : Nat) : outputCount (base y) = 1 := by
  change Fintype.card Unit = 1
  exact Fintype.card_unit

noncomputable def promote {r a b h r' a' h' : Nat}
    (G : Gadget r a b h) (hr : r ≤ r') (ha : a ≤ a') (hh : h ≤ h') :
    Gadget r' a' b h' where
  V := G.V
  finiteV := G.finiteV
  decV := G.decV
  P := G.P
  finiteP := G.finiteP
  decP := G.decP
  graph := G.graph
  label := G.label
  label_injective := G.label_injective
  backBound := by
    intro v
    obtain ⟨D, hD, hcard⟩ := G.backBound v
    exact ⟨D, hD, hcard.trans ha⟩
  cliqueFree := G.cliqueFree.mono hr
  pool := G.pool
  pool_card := G.pool_card
  pool_independent := G.pool_independent
  balanced := by
    intro C c hc
    obtain ⟨p, hp⟩ := G.balanced C c hc
    exact ⟨p, fun k => (hp k).trans hh⟩

@[simp] theorem promote_vertexCount {r a b h r' a' h' : Nat}
    (G : Gadget r a b h) (hr : r ≤ r') (ha : a ≤ a') (hh : h ≤ h') :
    vertexCount (promote G hr ha hh) = vertexCount G := rfl

@[simp] theorem promote_outputCount {r a b h r' a' h' : Nat}
    (G : Gadget r a b h) (hr : r ≤ r') (ha : a ≤ a') (hh : h ≤ h') :
    outputCount (promote G hr ha hh) = outputCount G := rfl

theorem output_nonempty {r a b h : Nat} (G : Gadget r a b h) : Nonempty G.P := by
  have hc : Proper G.graph (id : G.V → G.V) := by
    intro u v huv
    exact huv.ne
  obtain ⟨p, _⟩ := G.balanced G.V id hc
  exact ⟨p⟩

theorem outputCount_pos {r a b h : Nat} (G : Gadget r a b h) : 0 < outputCount G := by
  exact Fintype.card_pos_iff.mpr (output_nonempty G)

theorem pool_card_le_vertexCount {r a b h : Nat} (G : Gadget r a b h) :
    b ≤ vertexCount G := by
  obtain ⟨p⟩ := output_nonempty G
  calc
    b = (G.pool p).card := (G.pool_card p).symm
    _ ≤ Fintype.card G.V := Finset.card_le_univ _

theorem vertexCount_pos {r a b h : Nat} (G : Gadget r a b h) (hb : 0 < b) :
    0 < vertexCount G := hb.trans_le (pool_card_le_vertexCount G)

#print axioms base
#print axioms promote
#print axioms output_nonempty
#print axioms pool_card_le_vertexCount

end BalancedGadget
