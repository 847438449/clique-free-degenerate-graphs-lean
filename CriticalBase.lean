import Main
import TerminalGadget
import OrderedGreedy
import BalancedBase

/-! Bridge the sealed triangle-free theorem to the standard clique-free
ordered-gadget interface, including the zero-degree one-vertex case. -/

namespace CriticalBase

open BalancedGadget

theorem triangle_cliqueFree {V : Type} (G : SimpleGraph V)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    G.CliqueFree 3 := by
  classical
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact htri a b c hab hbc hac.symm

theorem singleton_exists (r : Nat) (hr : 2 ≤ r) :
    ∃ G : Gadget r 0 0 0, vertexCount G = 1 ∧ G.graph.chromaticNumber = 1 := by
  classical
  let H := BalancedGadget.base 1
  let G := terminalOfOrdered H.graph H.label H.label_injective H.backBound
    (H.cliqueFree.mono hr)
  refine ⟨G, ?_, ?_⟩
  · change Fintype.card (Fin 1) = 1
    exact Fintype.card_fin 1
  · have heq : G.graph.chromaticNumber = (0 : ENat)+1 := by
      apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      refine ⟨BlockAttachment.colorable_of_backBound G.label_injective G.backBound, ?_⟩
      intro hcol
      obtain ⟨c⟩ := hcol
      have v : G.V := (0 : Fin 1)
      exact (c v).elim0
    simpa using heq

theorem triangle_exists (d : Nat) :
    ∃ G : Gadget 3 d 0 0, vertexCount G ≤ 2^(40*d^2) ∧
      G.graph.chromaticNumber = (d : ENat)+1 := by
  classical
  by_cases hd : d = 0
  · subst d
    obtain ⟨G, hV, hχ⟩ := singleton_exists 3 (by decide)
    exact ⟨G, by simpa [hV], by simpa using hχ⟩
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨G, hV, htri, _, hord, hχ⟩ := PoolResearch.small_triangle_free_degenerate_graph d hdpos
    obtain ⟨L, hL, hB⟩ := hord
    let H := terminalOfOrdered G L hL hB (triangle_cliqueFree G htri)
    exact ⟨H, hV, hχ⟩

theorem promoted_triangle_exists (r d : Nat) (hr : 3 ≤ r) :
    ∃ G : Gadget r d 0 0, vertexCount G ≤ 2^(40*d^2) ∧
      G.graph.chromaticNumber = (d : ENat)+1 := by
  obtain ⟨H, hV, hχ⟩ := triangle_exists d
  let G := BalancedGadget.promote H hr (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨G, hV, hχ⟩

#print axioms singleton_exists
#print axioms triangle_exists
#print axioms promoted_triangle_exists

end CriticalBase
