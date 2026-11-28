import BalancedGadgetCore

/-! An arbitrary finite ordered graph can serve as a terminal block without
any nontrivial balanced-output assumption: it has one empty output. -/

namespace BalancedGadget

noncomputable def terminalOfOrdered {V : Type} [Fintype V] [DecidableEq V]
    {r a : Nat} (G : SimpleGraph V) (L : V → Nat)
    (hL : Function.Injective L) (hB : BlockAttachment.BackBound G L a)
    (hfree : G.CliqueFree r) : Gadget r a 0 0 where
  V := V
  finiteV := inferInstance
  decV := inferInstance
  P := Unit
  finiteP := inferInstance
  decP := inferInstance
  graph := G
  label := L
  label_injective := hL
  backBound := hB
  cliqueFree := hfree
  pool := fun _ => ∅
  pool_card := by intro p; rfl
  pool_independent := by intro p u hu; simp only [Finset.notMem_empty] at hu
  balanced := by
    intro C c hc
    refine ⟨(), ?_⟩
    intro k
    simp [FinitePoolCover.colorCount]

@[simp] theorem terminalOfOrdered_graph {V : Type} [Fintype V] [DecidableEq V]
    {r a : Nat} (G : SimpleGraph V) (L : V → Nat)
    (hL : Function.Injective L) (hB : BlockAttachment.BackBound G L a)
    (hfree : G.CliqueFree r) :
    (terminalOfOrdered G L hL hB hfree).graph = G := rfl

@[simp] theorem terminalOfOrdered_vertexCount {V : Type} [Fintype V] [DecidableEq V]
    {r a : Nat} (G : SimpleGraph V) (L : V → Nat)
    (hL : Function.Injective L) (hB : BlockAttachment.BackBound G L a)
    (hfree : G.CliqueFree r) :
    vertexCount (terminalOfOrdered G L hL hB hfree) = Fintype.card V := rfl

#print axioms terminalOfOrdered

end BalancedGadget
