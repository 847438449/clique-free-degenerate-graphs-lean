import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max

/-!
# Literal history expansion of an on-line coloring strategy

The source is Proposition 1.3 of arXiv:2601.15245v1. Histories record
Painter's actual colors, not a quotient or a canonical renaming.
`Wins` means that no legal history of the prescribed length exists.
No conclusion about chromatic number is included in this definition.
-/

namespace StrategyTree

abbrev History (d : Nat) := List (Fin d)

structure Strategy (d : Nat) where
  neighbors : History d → Finset Nat
  previous : ∀ h j, j ∈ neighbors h → j < h.length
  restrained : ∀ h, (neighbors h).card ≤ d

namespace Strategy

variable {d N : Nat} (σ : Strategy d)

def Legal (h : History d) : Prop :=
  ∀ i, i < h.length → ∀ j, j ∈ σ.neighbors (h.take i) → h[j]? ≠ h[i]?

theorem legal_nil : σ.Legal [] := by
  intro i hi
  simp at hi

theorem legal_take {h : History d} (hh : σ.Legal h) (k : Nat) :
    σ.Legal (h.take k) := by
  intro i hi j hj
  have hik : i < k := lt_of_lt_of_le hi (by simp only [List.length_take]; exact Nat.min_le_left _ _)
  have hil : i < h.length := by
    exact lt_of_lt_of_le hi (by simp only [List.length_take]; exact Nat.min_le_right _ _)
  have htake : (h.take k).take i = h.take i := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hik)]
  rw [htake] at hj
  have hji : j < i := lt_of_lt_of_le (σ.previous _ _ hj) (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt (lt_trans hji hik), List.getElem?_take_of_lt hik]
  exact hh i hil j hj

def Node (N : Nat) := {h : History d // σ.Legal h ∧ h.length < N}

def encodeNode (h : σ.Node N) : Fin N → Option (Fin d) :=
  fun i => h.val[i.val]?

theorem encodeNode_injective : Function.Injective (σ.encodeNode (N := N)) := by
  intro a b hab
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · exact congrFun hab ⟨i, hi⟩
  · have ha : a.val.length ≤ i := by have := a.property.2; omega
    have hb : b.val.length ≤ i := by have := b.property.2; omega
    rw [List.getElem?_eq_none ha, List.getElem?_eq_none hb]

instance finiteNode : Finite (σ.Node N) :=
  Finite.of_injective σ.encodeNode σ.encodeNode_injective

noncomputable instance fintypeNode : Fintype (σ.Node N) := Fintype.ofFinite _

def Earlier (a b : History d) : Prop :=
  a <+: b ∧ a.length ∈ σ.neighbors b

theorem earlier_length {a b : History d} (h : σ.Earlier a b) :
    a.length < b.length := σ.previous b a.length h.2

def graph (N : Nat) : SimpleGraph (σ.Node N) where
  Adj a b := σ.Earlier a.val b.val ∨ σ.Earlier b.val a.val
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases h with h | h
    · exact (Nat.lt_irrefl _) (σ.earlier_length h)
    · exact (Nat.lt_irrefl _) (σ.earlier_length h)⟩

theorem adjacent_prefix_comparable {a b : σ.Node N} (h : (σ.graph N).Adj a b) :
    a.val <+: b.val ∨ b.val <+: a.val := by
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

def previousLabels (h : History d) : Finset (History d) :=
  (σ.neighbors h).image (fun j => h.take j)

theorem previousLabels_card_le (h : History d) :
    (σ.previousLabels h).card ≤ d := by
  exact (Finset.card_image_le).trans (σ.restrained h)

theorem mem_previousLabels_iff {a b : History d} :
    a ∈ σ.previousLabels b ↔ σ.Earlier a b := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    constructor
    · exact List.take_prefix _ _
    · simpa only [List.length_take, Nat.min_eq_left (Nat.le_of_lt (σ.previous _ _ hj))] using hj
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨a.length, h.2, ?_⟩
    exact (List.prefix_iff_eq_take.mp h.1).symm

def IsClique {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj a b

def CliqueFree {V : Type} (G : SimpleGraph V) (r : Nat) : Prop :=
  ∀ U : Finset V, U.card = r → ¬ IsClique G U

theorem clique_has_longest_prefix {U : Finset (σ.Node N)}
    (hne : U.Nonempty) (hc : IsClique (σ.graph N) U) :
    ∃ w ∈ U, ∀ a ∈ U, a.val <+: w.val := by
  obtain ⟨w, hw, hmax⟩ := U.exists_max_image (fun x => x.val.length) hne
  refine ⟨w, hw, ?_⟩
  intro a ha
  by_cases haw : a = w
  · subst a; exact List.prefix_refl _
  · rcases σ.adjacent_prefix_comparable (hc a ha w hw haw) with h | h
    · exact h
    · have hwa : w.val = a.val := h.eq_of_length_le (hmax a ha)
      rw [hwa]

def branchGraph (h : History d) : SimpleGraph (Fin (h.length + 1)) where
  Adj i j := (i.val < j.val ∧ i.val ∈ σ.neighbors (h.take j.val)) ∨
    (j.val < i.val ∧ j.val ∈ σ.neighbors (h.take i.val))
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨by
    intro i h
    rcases h with h | h
    · exact (Nat.lt_irrefl _) h.1
    · exact (Nat.lt_irrefl _) h.1⟩

theorem clique_labels_injective {U : Finset (σ.Node N)}
    (hc : IsClique (σ.graph N) U) :
    Set.InjOn (fun a : σ.Node N => a.val.length) (U : Set (σ.Node N)) := by
  intro a ha b hb heq
  by_contra hab
  rcases σ.adjacent_prefix_comparable (hc a ha b hb hab) with h | h
  · exact hab (Subtype.ext (h.eq_of_length heq))
  · exact hab (Subtype.ext (h.eq_of_length heq.symm).symm)

theorem graph_cliqueFree (r : Nat) (hr : 0 < r)
    (hlocal : ∀ h, σ.Legal h → h.length < N → CliqueFree (σ.branchGraph h) r) :
    CliqueFree (σ.graph N) r := by
  classical
  intro U hcard hclique
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hprefix⟩ := σ.clique_has_longest_prefix hne hclique
  let f : σ.Node N → Fin (w.val.length + 1) := fun a =>
    ⟨min a.val.length w.val.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hf : ∀ a ∈ U, (f a).val = a.val.length := by
    intro a ha
    exact Nat.min_eq_left (hprefix a ha).length_le
  have hfinj : Set.InjOn f (U : Set (σ.Node N)) := by
    intro a ha b hb hab
    apply σ.clique_labels_injective hclique ha hb
    have := congrArg Fin.val hab
    simpa only [hf a ha, hf b hb] using this
  have himagecard : (U.image f).card = r := by
    rw [Finset.card_image_iff.mpr hfinj, hcard]
  apply hlocal w.val w.property.1 w.property.2 (U.image f) himagecard
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := by intro e; subst b; exact hxy rfl
  have hpa : w.val.take a.val.length = a.val := (List.prefix_iff_eq_take.mp (hprefix a ha)).symm
  have hpb : w.val.take b.val.length = b.val := (List.prefix_iff_eq_take.mp (hprefix b hb)).symm
  change ((_ < _ ∧ _ ∈ σ.neighbors _) ∨ (_ < _ ∧ _ ∈ σ.neighbors _))
  rw [hf a ha, hf b hb, hpa, hpb]
  rcases hclique a ha b hb hab with h | h
  · exact Or.inl ⟨σ.earlier_length h, h.2⟩
  · exact Or.inr ⟨σ.earlier_length h, h.2⟩

def Degenerate {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∀ U : Finset V, U.Nonempty → ∃ v ∈ U,
    ∃ D : Finset V, (∀ u, u ∈ D ↔ u ∈ U ∧ G.Adj u v) ∧ D.card ≤ k

theorem graph_degenerate : Degenerate (σ.graph N) d := by
  classical
  intro U hne
  obtain ⟨w, hw, hmax⟩ := U.exists_max_image (fun x => x.val.length) hne
  refine ⟨w, hw, U.filter (fun u => (σ.graph N).Adj u w), ?_, ?_⟩
  · intro u; exact Finset.mem_filter
  · apply le_trans (Finset.card_le_card_of_injOn
      (fun u : σ.Node N => u.val) (t := σ.previousLabels w.val) ?_ ?_)
      (σ.previousLabels_card_le w.val)
    · intro u hu
      obtain ⟨huU, huw⟩ := Finset.mem_filter.mp hu
      apply σ.mem_previousLabels_iff.mpr
      rcases huw with h | h
      · exact h
      · have := σ.earlier_length h
        have := hmax u huU
        omega
    · intro a _ b _ h; exact Subtype.ext h

def Wins (N : Nat) : Prop :=
  ∀ h : History d, h.length = N → ¬ σ.Legal h

theorem legal_append_iff (h : History d) (c : Fin d) :
    σ.Legal (h ++ [c]) ↔ σ.Legal h ∧
      ∀ j, j ∈ σ.neighbors h → h[j]? ≠ some c := by
  constructor
  · intro hh
    constructor
    · have := σ.legal_take hh h.length
      simpa only [List.take_append_length] using this
    · intro j hj
      have hji := σ.previous h j hj
      have hnext := hh h.length (by simp) j (by simpa using hj)
      simpa only [List.getElem?_append_left hji,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] using hnext
  · rintro ⟨hh, hc⟩ i hi j hj
    by_cases hil : i < h.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hil)] at hj
      have hji : j < i := lt_of_lt_of_le (σ.previous _ _ hj) (List.length_take_le _ _)
      rw [List.getElem?_append_left (lt_trans hji hil), List.getElem?_append_left hil]
      exact hh i hil j hj
    · have hieq : i = h.length := by simp only [List.length_append, List.length_singleton] at hi; omega
      subst i
      rw [List.take_append_length] at hj
      rw [List.getElem?_append_left (σ.previous _ _ hj),
        List.getElem?_append_right (Nat.le_refl _)]
      simpa using hc j hj

def play (C : History d → Fin d) : Nat → History d
  | 0 => []
  | n + 1 => play C n ++ [C (play C n)]

@[simp] theorem play_length (C : History d → Fin d) (n : Nat) :
    (play C n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [play, ih]

theorem play_take (C : History d → Fin d) {i n : Nat} (hin : i ≤ n) :
    (play C n).take i = play C i := by
  induction n with
  | zero =>
    have hieq : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hi : i ≤ n
    · rw [play, List.take_append_of_le_length (by simpa using hi)]
      exact ih hi
    · have : i = n + 1 := by omega
      subst i
      exact List.take_of_length_le (by simp)

theorem play_prefix (C : History d → Fin d) {i n : Nat} (hin : i ≤ n) :
    play C i <+: play C n := by
  rw [← play_take C hin]
  exact List.take_prefix _ _

theorem play_get (C : History d → Fin d) {i n : Nat} (hin : i < n) :
    (play C n)[i]? = some (C (play C i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hi : i < n
    · rw [play, List.getElem?_append_left (by simpa using hi)]
      exact ih hi
    · have hieq : i = n := by omega
      subst i
      rw [play, List.getElem?_append_right (by simp)]
      simp

theorem legal_play_of_proper (C : History d → Fin d)
    (hp : ∀ a b, σ.Legal a → a.length < N → σ.Legal b → b.length < N →
      σ.Earlier a b → C a ≠ C b) :
    ∀ n, n ≤ N → σ.Legal (play C n) := by
  intro n
  induction n with
  | zero => intro _; exact σ.legal_nil
  | succ n ih =>
    intro hn
    have hnN : n < N := by omega
    have hh := ih (Nat.le_of_lt hnN)
    rw [play, σ.legal_append_iff]
    refine ⟨hh, ?_⟩
    intro j hj
    have hjn : j < n := by simpa using σ.previous (play C n) j hj
    rw [play_get C hjn]
    intro heq
    apply hp (play C j) (play C n) _ (by simpa using lt_trans hjn hnN) hh
      (by simpa using hnN) _ (Option.some.inj heq)
    · rw [← play_take C (Nat.le_of_lt hjn)]
      exact σ.legal_take hh j
    · exact ⟨play_prefix C (Nat.le_of_lt hjn), by simpa using hj⟩

def ProperColoring (C : σ.Node N → Fin d) : Prop :=
  ∀ a b, (σ.graph N).Adj a b → C a ≠ C b

theorem winning_not_colorable (hd : 0 < d) (hw : σ.Wins N) :
    ¬ ∃ C : σ.Node N → Fin d, σ.ProperColoring C := by
  classical
  rintro ⟨C, hC⟩
  let F : History d → Fin d := fun h =>
    if hv : σ.Legal h ∧ h.length < N then C ⟨h, hv⟩ else ⟨0, hd⟩
  have hF : ∀ a b, σ.Legal a → a.length < N → σ.Legal b → b.length < N →
      σ.Earlier a b → F a ≠ F b := by
    intro a b ha hna hb hnb hab
    dsimp [F]
    rw [dif_pos ⟨ha, hna⟩, dif_pos ⟨hb, hnb⟩]
    exact hC ⟨a, ha, hna⟩ ⟨b, hb, hnb⟩ (Or.inl hab)
  exact hw (play F N) (play_length F N)
    (σ.legal_play_of_proper F hF N (Nat.le_refl _))

end Strategy
end StrategyTree
