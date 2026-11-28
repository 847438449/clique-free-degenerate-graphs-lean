import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card

/-! Exact palette budgeting for terminal attachments.  These auxiliary
lemmas do not assert the existence of the recursive top-level graph. -/

namespace TerminalPalette

open Finset

theorem colorable_after_excluding {W : Type*} (G : SimpleGraph W)
    {d : Nat} (D : Finset (Fin d)) (c : G.Coloring (Fin d))
    (havoid : ∀ w, c w ∉ D) : G.Colorable (d - D.card) := by
  classical
  let cp : G.Coloring {a : Fin d // a ∉ D} := {
    toFun := fun w => ⟨c w, havoid w⟩
    map_rel' := by
      intro u v huv
      change (⟨c u, havoid u⟩ : {a : Fin d // a ∉ D}) ≠ ⟨c v, havoid v⟩
      intro heq
      exact c.valid huv (congrArg Subtype.val heq) }
  have hcard : Fintype.card {a : Fin d // a ∉ D} = d - D.card := by
    rw [Fintype.card_subtype_compl]
    simp
  have hp := cp.colorable
  rw [hcard] at hp
  exact hp

theorem terminal_contradiction {W : Type*} (G : SimpleGraph W)
    {d k : Nat} (D : Finset (Fin d)) (hD : D.card = k)
    (hχ : ¬ G.Colorable (d-k)) (c : G.Coloring (Fin d))
    (havoid : ∀ w, c w ∉ D) : False := by
  apply hχ
  simpa only [hD] using colorable_after_excluding G D c havoid

theorem exact_image_card_of_hits {V C : Type*} [DecidableEq V] [DecidableEq C]
    (S : Finset V) (H : Finset C) (c : V → C)
    (hcard : S.card = H.card)
    (hhit : ∀ a ∈ H, ∃ v ∈ S, c v = a) : (S.image c).card = H.card := by
  have hsub : H ⊆ S.image c := by
    intro a ha
    obtain ⟨v, hv, hva⟩ := hhit a ha
    exact Finset.mem_image.mpr ⟨v, hv, hva⟩
  exact Nat.le_antisymm (hcard ▸ Finset.card_image_le) (Finset.card_le_card hsub)

#print axioms colorable_after_excluding
#print axioms terminal_contradiction
#print axioms exact_image_card_of_hits

end TerminalPalette
