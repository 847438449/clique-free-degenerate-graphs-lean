import StrategyTree
import PoolColorCounts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# A finite branching construction with independent pools

Every non-root branch creates `2*d` new independent vertices, adjacent
exactly to a selected `d`-subset of its parent's independent pool.
Branch histories are stored in reverse order: `b :: h` is a child of `h`.
-/

namespace PoolGraph

open scoped BigOperators

abbrev History (Q : Nat) := List (Fin Q)
abbrev Branch (Q T : Nat) := {h : History Q // h ≠ [] ∧ h.length ≤ T}

def branchCode {Q T : Nat} (h : Branch Q T) : Fin (T + 1) → Option (Fin Q) :=
  fun i => h.val[i.val]?

theorem branchCode_injective {Q T : Nat} :
    Function.Injective (@branchCode Q T) := by
  intro a b hab
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < T + 1
  · exact congrFun hab ⟨i, hi⟩
  · have ha : a.val.length ≤ i := by have := a.property.2; omega
    have hb : b.val.length ≤ i := by have := b.property.2; omega
    rw [List.getElem?_eq_none ha, List.getElem?_eq_none hb]

instance {Q T : Nat} : Finite (Branch Q T) :=
  Finite.of_injective branchCode branchCode_injective

noncomputable instance {Q T : Nat} : Fintype (Branch Q T) := Fintype.ofFinite _

abbrev Vertex (d Q T : Nat) := Sum (Fin d) (Branch Q T × Fin (2 * d))

def branchByLength {Q T : Nat} (h : Branch Q T) :
    Σ i : Fin T, List.Vector (Fin Q) (i.val + 1) := by
  have hpos : 0 < h.val.length := List.length_pos_iff.mpr h.property.1
  refine ⟨⟨h.val.length - 1, by have := h.property.2; omega⟩, ⟨h.val, ?_⟩⟩
  change h.val.length = h.val.length - 1 + 1
  omega

theorem branchByLength_injective {Q T : Nat} :
    Function.Injective (@branchByLength Q T) := by
  intro a b hab
  apply Subtype.ext
  simpa only [branchByLength] using
    congrArg (fun z : Σ i : Fin T, List.Vector (Fin Q) (i.val + 1) => z.2.val) hab

theorem branch_card_le (Q T : Nat) :
    Fintype.card (Branch Q T) ≤ ∑ i : Fin T, Q ^ (i.val + 1) := by
  calc
    Fintype.card (Branch Q T) ≤
        Fintype.card (Σ i : Fin T, List.Vector (Fin Q) (i.val + 1)) :=
      Fintype.card_le_of_injective branchByLength branchByLength_injective
    _ = ∑ i : Fin T, Q ^ (i.val + 1) := by simp

theorem vertex_card_le (d Q T : Nat) :
    Fintype.card (Vertex d Q T) ≤ d + 2 * d * ∑ i : Fin T, Q ^ (i.val + 1) := by
  have h := Nat.mul_le_mul_left (2 * d) (branch_card_le Q T)
  simpa only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm (Fintype.card (Branch Q T)) (2 * d)] using Nat.add_le_add_left h d

theorem exists_unused {d : Nat} (F : Finset (Fin (d + 1))) (hcard : F.card ≤ d) :
    ∃ c : Fin (d + 1), c ∉ F := by
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := F) (t := Finset.univ) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨c, hc⟩

noncomputable def unusedColor {d : Nat} (F : Finset (Fin (d + 1)))
    (hcard : F.card ≤ d) : Fin (d + 1) := Classical.choose (exists_unused F hcard)

theorem unusedColor_not_mem {d : Nat} (F : Finset (Fin (d + 1)))
    (hcard : F.card ≤ d) : unusedColor F hcard ∉ F :=
  Classical.choose_spec (exists_unused F hcard)

def rank {d Q T : Nat} : Vertex d Q T → Nat
  | .inl _ => 0
  | .inr (h, _) => h.val.length

def initial (d Q T : Nat) : Finset (Vertex d Q T) :=
  Finset.univ.image Sum.inl

def batch {d Q T : Nat} (h : History Q) : Finset (Vertex d Q T) :=
  if hh : h ≠ [] ∧ h.length ≤ T then
    Finset.univ.image (fun i : Fin (2 * d) => Sum.inr (⟨h, hh⟩, i))
  else ∅

theorem initial_card (d Q T : Nat) : (initial d Q T).card = d := by
  rw [initial, Finset.card_image_of_injective _ Sum.inl_injective]
  exact Fintype.card_fin _

theorem rank_of_mem_initial {d Q T : Nat} {v : Vertex d Q T}
    (hv : v ∈ initial d Q T) : rank v = 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  rfl

theorem rank_of_mem_batch {d Q T : Nat} {h : History Q} {v : Vertex d Q T}
    (hv : v ∈ batch h) : rank v = h.length := by
  unfold batch at hv
  split at hv
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rfl
  · simp at hv

theorem batch_card {d Q T : Nat} {h : History Q}
    (hne : h ≠ []) (hlen : h.length ≤ T) :
    (@batch d Q T h).card = 2 * d := by
  unfold batch
  rw [dif_pos ⟨hne, hlen⟩]
  rw [Finset.card_image_of_injective]
  · exact Fintype.card_fin _
  · intro i j hij
    exact (Prod.mk.inj (Sum.inr.inj hij)).2

structure Selection (d Q T : Nat) where
  pick : Finset (Vertex d Q T) → Fin Q → Finset (Vertex d Q T)
  subset : ∀ U b, pick U b ⊆ U
  card : ∀ U b, d ≤ U.card → (pick U b).card = d

namespace Selection

variable {d Q T : Nat} (S : Selection d Q T)

def pool : History Q → Finset (Vertex d Q T)
  | [] => initial d Q T
  | b :: h => (pool h \ S.pick (pool h) b) ∪ batch (b :: h)

theorem rank_le_of_mem_pool {h : History Q} {v : Vertex d Q T}
    (hv : v ∈ S.pool h) : rank v ≤ h.length := by
  induction h with
  | nil => exact Nat.le_of_eq (rank_of_mem_initial hv)
  | cons b h ih =>
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Nat.le_trans (ih (Finset.mem_sdiff.mp hv).1) (by simp)
    · rw [rank_of_mem_batch hv]

theorem disjoint_old_batch (b : Fin Q) (h : History Q) :
    Disjoint (S.pool h) (@batch d Q T (b :: h)) := by
  apply Finset.disjoint_left.mpr
  intro v hp hb
  have h1 := S.rank_le_of_mem_pool hp
  have h2 := rank_of_mem_batch hb
  simp only [List.length_cons] at h2
  omega

theorem pool_card {h : History Q} (hlen : h.length ≤ T) :
    (S.pool h).card = d + d * h.length := by
  induction h with
  | nil => simpa [pool] using initial_card d Q T
  | cons b h ih =>
    have hpre : h.length ≤ T := by simp only [List.length_cons] at hlen; omega
    have hcard := ih hpre
    have hsize : d ≤ (S.pool h).card := by omega
    have hdis : Disjoint (S.pool h \ S.pick (S.pool h) b) (@batch d Q T (b :: h)) :=
      Finset.disjoint_left.mpr (by
        intro v hv hb
        exact Finset.disjoint_left.mp (S.disjoint_old_batch b h) (Finset.mem_sdiff.mp hv).1 hb)
    rw [pool, Finset.card_union_of_disjoint hdis,
      Finset.card_sdiff_of_subset (S.subset _ _), S.card _ _ hsize,
      batch_card (by simp) hlen, hcard]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

def attachment : Vertex d Q T → Finset (Vertex d Q T)
  | .inl _ => ∅
  | .inr (w, _) => match w.val with
    | [] => ∅
    | b :: h => S.pick (S.pool h) b

theorem attachment_of_mem_batch {b : Fin Q} {h : History Q}
    {v : Vertex d Q T} (hv : v ∈ batch (b :: h)) :
    S.attachment v = S.pick (S.pool h) b := by
  unfold batch at hv
  split at hv
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rfl
  · simp at hv

theorem attachment_rank_lt {u v : Vertex d Q T} (hu : u ∈ S.attachment v) :
    rank u < rank v := by
  cases v with
  | inl i => simp [attachment] at hu
  | inr x =>
    rcases x with ⟨w, i⟩
    cases hw : w.val with
    | nil => simp [attachment, hw] at hu
    | cons b h =>
      have hu' : u ∈ S.pick (S.pool h) b := by simpa [attachment, hw] using hu
      have hr := S.rank_le_of_mem_pool (S.subset _ _ hu')
      change rank u < w.val.length
      rw [hw]
      simp only [List.length_cons]
      omega

theorem attachment_card_le (v : Vertex d Q T) : (S.attachment v).card ≤ d := by
  cases v with
  | inl i => simp [attachment]
  | inr x =>
    rcases x with ⟨w, i⟩
    cases hw : w.val with
    | nil => simp [attachment, hw]
    | cons b h =>
      have hl : h.length ≤ T := by have := w.property.2; simp only [hw, List.length_cons] at this; omega
      have hcard := S.pool_card hl
      have hsize : d ≤ (S.pool h).card := by omega
      simp only [attachment, hw]
      rw [S.card _ _ hsize]

def graph : SimpleGraph (Vertex d Q T) where
  Adj u v := u ∈ S.attachment v ∨ v ∈ S.attachment u
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with h | h
    · exact (Nat.lt_irrefl _) (S.attachment_rank_lt h)
    · exact (Nat.lt_irrefl _) (S.attachment_rank_lt h)⟩

theorem not_adj_of_rank_eq {u v : Vertex d Q T} (h : rank u = rank v) :
    ¬ S.graph.Adj u v := by
  intro hadj
  rcases hadj with hadj | hadj
  · have := S.attachment_rank_lt hadj; omega
  · have := S.attachment_rank_lt hadj; omega

theorem old_new_not_adj {b : Fin Q} {h : History Q} {u v : Vertex d Q T}
    (hu : u ∈ S.pool h \ S.pick (S.pool h) b) (hv : v ∈ batch (b :: h)) :
    ¬ S.graph.Adj u v := by
  intro hadj
  rcases hadj with hadj | hadj
  · rw [S.attachment_of_mem_batch hv] at hadj
    exact (Finset.mem_sdiff.mp hu).2 hadj
  · have h1 := S.attachment_rank_lt hadj
    have h2 := S.rank_le_of_mem_pool (Finset.mem_sdiff.mp hu).1
    have h3 := rank_of_mem_batch hv
    simp only [List.length_cons] at h3
    omega

theorem pool_independent (h : History Q) :
    ∀ u ∈ S.pool h, ∀ v ∈ S.pool h, ¬ S.graph.Adj u v := by
  induction h with
  | nil =>
    intro u hu v hv
    apply S.not_adj_of_rank_eq
    exact (rank_of_mem_initial hu).trans (rank_of_mem_initial hv).symm
  | cons b h ih =>
    intro u hu v hv
    rcases Finset.mem_union.mp hu with hu | hu
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact ih u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
      · exact S.old_new_not_adj hu hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · intro hadj
        exact S.old_new_not_adj hv hu hadj.symm
      · exact S.not_adj_of_rank_eq ((rank_of_mem_batch hu).trans (rank_of_mem_batch hv).symm)

theorem attachment_independent (v : Vertex d Q T) :
    ∀ u ∈ S.attachment v, ∀ w ∈ S.attachment v, ¬ S.graph.Adj u w := by
  cases v with
  | inl i => simp [attachment]
  | inr x =>
    rcases x with ⟨h, i⟩
    cases hh : h.val with
    | nil => simp [attachment, hh]
    | cons b w =>
      intro u hu v hv
      have hu' : u ∈ S.pick (S.pool w) b := by simpa [attachment, hh] using hu
      have hv' : v ∈ S.pick (S.pool w) b := by simpa [attachment, hh] using hv
      exact S.pool_independent w u (S.subset _ _ hu') v (S.subset _ _ hv')

theorem triangle_free : ∀ a b c : Vertex d Q T,
    S.graph.Adj a b → S.graph.Adj b c → S.graph.Adj c a → False := by
  intro a b c hab hbc hca
  by_cases hba : rank b ≤ rank a
  · by_cases hca' : rank c ≤ rank a
    · have hb : b ∈ S.attachment a := by
        rcases hab with h | h
        · have := S.attachment_rank_lt h; omega
        · exact h
      have hc : c ∈ S.attachment a := by
        rcases hca with h | h
        · exact h
        · have := S.attachment_rank_lt h; omega
      exact S.attachment_independent a b hb c hc hbc
    · have ha : a ∈ S.attachment c := by
        rcases hca with h | h
        · have := S.attachment_rank_lt h; omega
        · exact h
      have hb : b ∈ S.attachment c := by
        rcases hbc with h | h
        · exact h
        · have := S.attachment_rank_lt h; omega
      exact S.attachment_independent c a ha b hb hab
  · by_cases hcb : rank c ≤ rank b
    · have ha : a ∈ S.attachment b := by
        rcases hab with h | h
        · exact h
        · have := S.attachment_rank_lt h; omega
      have hc : c ∈ S.attachment b := by
        rcases hbc with h | h
        · have := S.attachment_rank_lt h; omega
        · exact h
      exact S.attachment_independent b c hc a ha hca
    · have ha : a ∈ S.attachment c := by
        rcases hca with h | h
        · have := S.attachment_rank_lt h; omega
        · exact h
      have hb : b ∈ S.attachment c := by
        rcases hbc with h | h
        · exact h
        · have := S.attachment_rank_lt h; omega
      exact S.attachment_independent c a ha b hb hab

theorem degenerate : StrategyTree.Strategy.Degenerate S.graph d := by
  classical
  intro U hne
  obtain ⟨w, hw, hmax⟩ := U.exists_max_image rank hne
  refine ⟨w, hw, U.filter (fun u => S.graph.Adj u w), ?_, ?_⟩
  · intro u; exact Finset.mem_filter
  · apply le_trans (Finset.card_le_card (t := S.attachment w) ?_) (S.attachment_card_le w)
    intro u hu
    obtain ⟨huU, huw⟩ := Finset.mem_filter.mp hu
    rcases huw with h | h
    · exact h
    · have := S.attachment_rank_lt h
      have := hmax u huU
      omega

noncomputable def greedy (S : Selection d Q T) (v : Vertex d Q T) : Fin (d + 1) :=
  unusedColor ((S.attachment v).attach.image (fun u => greedy S u.val))
    (le_trans Finset.card_image_le (by simpa using S.attachment_card_le v))
termination_by rank v
decreasing_by exact S.attachment_rank_lt u.property

theorem greedy_ne_of_attachment {u v : Vertex d Q T} (hu : u ∈ S.attachment v) :
    S.greedy u ≠ S.greedy v := by
  intro heq
  have hnot : S.greedy v ∉
      (S.attachment v).attach.image (fun x => S.greedy x.val) := by
    rw [greedy]
    exact unusedColor_not_mem _ _
  apply hnot
  exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, heq⟩

theorem colorable_succ : S.graph.Colorable (d + 1) := by
  refine ⟨SimpleGraph.Coloring.mk S.greedy ?_⟩
  intro u v huv
  rcases huv with huv | huv
  · exact S.greedy_ne_of_attachment huv
  · exact (S.greedy_ne_of_attachment huv).symm

def CoversHeavyColors : Prop :=
  ∀ U : Finset (Vertex d Q T), d ≤ U.card → U.card ≤ 4 * d ^ 2 →
    ∀ c : Vertex d Q T → Fin d, ∃ b : Fin Q,
      ∀ k : Fin d, 2 * d ≤ (U.filter (fun v => c v = k)).card →
        ∃ u ∈ S.pick U b, c u = k

def ProperColoring (c : Vertex d Q T → Fin d) : Prop :=
  ∀ u v, S.graph.Adj u v → c u ≠ c v

theorem extend_color_cap (hcover : S.CoversHeavyColors)
    (c : Vertex d Q T → Fin d) (hc : S.ProperColoring c)
    {h : History Q} (hlen : h.length < T)
    (hcap : ∀ k : Fin d, ((S.pool h).filter (fun v => c v = k)).card ≤ 4 * d) :
    ∃ b : Fin Q, ∀ k : Fin d,
      ((S.pool (b :: h)).filter (fun v => c v = k)).card ≤ 4 * d := by
  classical
  have hsize : d ≤ (S.pool h).card := by
    rw [S.pool_card (Nat.le_of_lt hlen)]
    omega
  have hbound : (S.pool h).card ≤ 4 * d ^ 2 :=
    PoolColorCounts.pool_card_le (S.pool h) c hcap
  obtain ⟨b, hb⟩ := hcover (S.pool h) hsize hbound c
  refine ⟨b, ?_⟩
  have hbatch : (@batch d Q T (b :: h)).card ≤ 2 * d := by
    rw [batch_card (by simp) (by simp only [List.length_cons]; omega)]
  apply PoolColorCounts.pool_step_cap (S.pool h) (S.pick (S.pool h) b)
    (batch (b :: h)) c hcap hbatch
  intro k hk v hv
  obtain ⟨u, hu, huc⟩ := hb k hk
  intro hvk
  apply hc u v (Or.inl ?_) (huc.trans hvk.symm)
  rw [S.attachment_of_mem_batch hv]
  exact hu

theorem exists_capped_pool (hcover : S.CoversHeavyColors)
    (c : Vertex d Q T → Fin d) (hc : S.ProperColoring c) :
    ∀ n, n ≤ T → ∃ h : History Q, h.length = n ∧
      ∀ k : Fin d, ((S.pool h).filter (fun v => c v = k)).card ≤ 4 * d := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨[], rfl, ?_⟩
    intro k
    have hf := Finset.card_filter_le (initial d Q T) (fun v => c v = k)
    rw [initial_card] at hf
    change ((initial d Q T).filter (fun v => c v = k)).card ≤ 4 * d
    omega
  | succ n ih =>
    intro hn
    obtain ⟨h, hlen, hcap⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := S.extend_color_cap hcover c hc (by omega) hcap
    exact ⟨b :: h, by simp [hlen], hb⟩

theorem not_d_colorable (hd : 0 < d) (hdepth : 4 * d ≤ T)
    (hcover : S.CoversHeavyColors) :
    ¬ ∃ c : Vertex d Q T → Fin d, S.ProperColoring c := by
  rintro ⟨c, hc⟩
  obtain ⟨h, hlen, hcap⟩ := S.exists_capped_pool hcover c hc (4 * d) hdepth
  have hupper := PoolColorCounts.pool_card_le (S.pool h) c hcap
  have hexact := S.pool_card (show h.length ≤ T by omega)
  rw [hlen] at hexact
  have hpoly : d + d * (4 * d) = d + 4 * d ^ 2 := by ring
  rw [hpoly] at hexact
  omega

theorem chromaticNumber_eq (hd : 0 < d) (hdepth : 4 * d ≤ T)
    (hcover : S.CoversHeavyColors) :
    S.graph.chromaticNumber = (d : ENat) + 1 := by
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨S.colorable_succ, ?_⟩
  intro hc
  obtain ⟨c⟩ := hc
  exact S.not_d_colorable hd hdepth hcover ⟨c, fun _ _ h => c.valid h⟩

#print axioms pool_card
#print axioms pool_independent
#print axioms triangle_free
#print axioms degenerate
#print axioms colorable_succ
#print axioms not_d_colorable
#print axioms chromaticNumber_eq

end Selection

#print axioms vertex_card_le

end PoolGraph
