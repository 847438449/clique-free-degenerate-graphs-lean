import OrderedPoolGraph

/-!
# Actual parallel attachment of finite graph blocks

Old vertices retain precisely their old edges.  A block indexed by `i` is a
copy of `H i`; every vertex of that block is joined to exactly `S i` among the
old vertices.  Different fresh blocks have no edges between them.
-/

namespace BlockAttachment

variable {V W K : Type*}

def Independent (G : SimpleGraph V) (J : Finset V) : Prop :=
  ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v

def BackBound (G : SimpleGraph V) (label : V → Nat) (a : Nat) : Prop :=
  ∀ v, ∃ D : Finset V,
    (∀ u, u ∈ D ↔ label u < label v ∧ G.Adj u v) ∧ D.card ≤ a

def old (u : V) : V ⊕ (K × W) := Sum.inl u
def fresh (i : K) (w : W) : V ⊕ (K × W) := Sum.inr (i, w)

def attach (G : SimpleGraph V) (H : K → SimpleGraph W) (S : K → Finset V) :
    SimpleGraph (V ⊕ (K × W)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr p => u ∈ S p.1
    | .inr p, .inl v => v ∈ S p.1
    | .inr p, .inr q => p.1 = q.1 ∧ (H p.1).Adj p.2 q.2
  symm := ⟨by
    intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v => exact G.adj_symm h
      | inr v => exact h
    | inr u =>
      cases v with
      | inl v => exact h
      | inr v =>
        obtain ⟨hindex, hadj⟩ := h
        exact ⟨hindex.symm, hindex ▸ (H u.1).adj_symm hadj⟩⟩
  loopless := ⟨by
    intro u h
    cases u with
    | inl u => exact G.irrefl h
    | inr u => exact (H u.1).irrefl h.2⟩

@[simp] theorem adj_old (G : SimpleGraph V) (H : K → SimpleGraph W)
    (S : K → Finset V) (u v : V) :
    (attach G H S).Adj (old u) (old v) ↔ G.Adj u v := Iff.rfl

@[simp] theorem adj_old_fresh (G : SimpleGraph V) (H : K → SimpleGraph W)
    (S : K → Finset V) (u : V) (i : K) (w : W) :
    (attach G H S).Adj (old u) (fresh i w) ↔ u ∈ S i := Iff.rfl

@[simp] theorem adj_fresh_old (G : SimpleGraph V) (H : K → SimpleGraph W)
    (S : K → Finset V) (i : K) (w : W) (u : V) :
    (attach G H S).Adj (fresh i w) (old u) ↔ u ∈ S i := Iff.rfl

@[simp] theorem adj_fresh (G : SimpleGraph V) (H : K → SimpleGraph W)
    (S : K → Finset V) (i j : K) (u v : W) :
    (attach G H S).Adj (fresh i u) (fresh j v) ↔ i = j ∧ (H i).Adj u v := Iff.rfl

theorem old_injective : Function.Injective (@old V W K) := Sum.inl_injective

theorem fresh_injective (i : K) : Function.Injective (@fresh V W K i) := by
  intro u v h
  exact (Prod.mk.inj (Sum.inr.inj h)).2

variable [DecidableEq V] [DecidableEq W] [DecidableEq K]

def newPool (J S : Finset V) (i : K) (I : Finset W) : Finset (V ⊕ (K × W)) :=
  (J \ S).image old ∪ I.image (fresh i)

theorem old_independent (G : SimpleGraph V) (H : K → SimpleGraph W)
    (S : K → Finset V) (J : Finset V) (hJ : Independent G J) :
    Independent (attach G H S) (J.image old) := by
  intro u hu v hv
  obtain ⟨u, huJ, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v, hvJ, rfl⟩ := Finset.mem_image.mp hv
  exact hJ u huJ v hvJ

theorem newPool_independent (G : SimpleGraph V) (H : K → SimpleGraph W)
    (S : K → Finset V) (J : Finset V) (i : K) (I : Finset W)
    (hJ : Independent G J) (hI : Independent (H i) I) :
    Independent (attach G H S) (newPool J (S i) i I) := by
  intro u hu v hv hadj
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨u, huOld, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨huJ, huS⟩ := Finset.mem_sdiff.mp huOld
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨v, hvOld, rfl⟩ := Finset.mem_image.mp hv
      exact hJ u huJ v (Finset.mem_sdiff.mp hvOld).1 hadj
    · obtain ⟨v, hvNew, rfl⟩ := Finset.mem_image.mp hv
      exact huS hadj
  · obtain ⟨u, huNew, rfl⟩ := Finset.mem_image.mp hu
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨v, hvOld, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_sdiff.mp hvOld).2 hadj
    · obtain ⟨v, hvNew, rfl⟩ := Finset.mem_image.mp hv
      exact hI u huNew v hvNew hadj.2

theorem newPool_card (J S : Finset V) (i : K) (I : Finset W) (hSJ : S ⊆ J) :
    (newPool J S i I).card = J.card - S.card + I.card := by
  have hdis : Disjoint ((J \ S).image (@old V W K)) (I.image (fresh i)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, h⟩ := Finset.mem_image.mp hy
    change Sum.inr (i, v) = Sum.inl u at h
    cases h
  rw [newPool, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ old_injective,
    Finset.card_image_of_injective _ (fresh_injective i),
    Finset.card_sdiff_of_subset hSJ]

end BlockAttachment
