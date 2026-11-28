import PoolGraph
import Mathlib.Tactic.Linarith

/-! An explicit linear ordering witness for the paper's definition of degeneracy. -/
namespace PoolGraph
namespace Selection

variable {d Q T : Nat} (S : Selection d Q T)

instance graphAdjDecidable : DecidableRel S.graph.Adj := by
  intro u v
  change Decidable (u ∈ S.attachment v ∨ v ∈ S.attachment u)
  infer_instance

noncomputable def vertexLabel (v : Vertex d Q T) : Nat :=
  rank v * Fintype.card (Vertex d Q T) + (Fintype.equivFin (Vertex d Q T) v).val

theorem vertexLabel_strict_of_rank {u v : Vertex d Q T} (h : rank u < rank v) :
    vertexLabel u < vertexLabel v := by
  have hi := (Fintype.equivFin (Vertex d Q T) u).isLt
  have hm := Nat.mul_le_mul_right (Fintype.card (Vertex d Q T)) (Nat.succ_le_of_lt h)
  dsimp [vertexLabel]
  nlinarith

theorem vertexLabel_injective : Function.Injective (@vertexLabel d Q T) := by
  intro u v huv
  have hr : rank u = rank v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := vertexLabel_strict_of_rank h
      omega
    · have := vertexLabel_strict_of_rank h
      omega
  have hi : (Fintype.equivFin (Vertex d Q T) u).val =
      (Fintype.equivFin (Vertex d Q T) v).val := by
    simpa only [vertexLabel, hr, Nat.add_left_cancel_iff] using huv
  exact (Fintype.equivFin (Vertex d Q T)).injective (Fin.ext hi)

theorem earlier_neighbors_le (v : Vertex d Q T) :
    (Finset.univ.filter (fun u => vertexLabel u < vertexLabel v ∧ S.graph.Adj u v)).card ≤ d := by
  classical
  apply le_trans (Finset.card_le_card (t := S.attachment v) ?_) (S.attachment_card_le v)
  intro u hu
  obtain ⟨_, hlabel, hadj⟩ := Finset.mem_filter.mp hu
  rcases hadj with hadj | hadj
  · exact hadj
  · have := vertexLabel_strict_of_rank (S.attachment_rank_lt hadj)
    omega

theorem ordered_degeneracy_witness :
    ∃ label : Vertex d Q T → Nat, Function.Injective label ∧
      ∀ v, (Finset.univ.filter (fun u => label u < label v ∧ S.graph.Adj u v)).card ≤ d := by
  exact ⟨vertexLabel, vertexLabel_injective, S.earlier_neighbors_le⟩

#print axioms ordered_degeneracy_witness

end Selection
end PoolGraph
