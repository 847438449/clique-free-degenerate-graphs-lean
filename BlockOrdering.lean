import BlockAttachment

namespace BlockAttachment

variable {V W K : Type*} [Fintype V] [Fintype W] [Fintype K]
  [DecidableEq V] [DecidableEq W] [DecidableEq K]

theorem old_mem_image (D : Finset V) (u : V) :
    (@old V W K u) ∈ D.image old ↔ u ∈ D := by
  constructor
  · intro h
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp h
    have hvu := old_injective hEq
    simpa only [hvu] using hv
  · intro h
    exact Finset.mem_image.mpr ⟨u, h, rfl⟩

noncomputable def blockCode (L : K → W → Nat) (p : K × W) : Nat :=
  L p.1 p.2 * Fintype.card K + (Fintype.equivFin K p.1).val

theorem blockCode_lt_of_lt (L : K → W → Nat) {p q : K × W}
    (h : L p.1 p.2 < L q.1 q.2) : blockCode L p < blockCode L q := by
  have hi := (Fintype.equivFin K p.1).isLt
  have hm := Nat.mul_le_mul_right (Fintype.card K) (Nat.succ_le_of_lt h)
  dsimp [blockCode]
  nlinarith

theorem blockCode_same_lt (L : K → W → Nat) (i : K) (u v : W) :
    blockCode L (i, u) < blockCode L (i, v) ↔ L i u < L i v := by
  constructor
  · intro h
    by_contra hn
    have hm := Nat.mul_le_mul_right (Fintype.card K) (Nat.le_of_not_gt hn)
    dsimp [blockCode] at h
    omega
  · intro h
    exact blockCode_lt_of_lt L (p := (i, u)) (q := (i, v)) h

theorem blockCode_injective (L : K → W → Nat)
    (hL : ∀ i, Function.Injective (L i)) : Function.Injective (blockCode L) := by
  intro p q hpq
  have hlevels : L p.1 p.2 = L q.1 q.2 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have := blockCode_lt_of_lt L h
      omega
    · have := blockCode_lt_of_lt L h
      omega
  have hi : (Fintype.equivFin K p.1).val = (Fintype.equivFin K q.1).val := by
    simpa only [blockCode, hlevels, Nat.add_left_cancel_iff] using hpq
  have hindex : p.1 = q.1 := (Fintype.equivFin K).injective (Fin.ext hi)
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, v⟩
  dsimp at hindex hlevels
  subst j
  exact Prod.ext rfl (hL i hlevels)

def oldOffset (L : V → Nat) : Nat := Finset.univ.sup L + 1

theorem lt_oldOffset (L : V → Nat) (v : V) : L v < oldOffset L := by
  have h := Finset.le_sup (f := L) (Finset.mem_univ v)
  dsimp [oldOffset]
  omega

noncomputable def attachLabel (LG : V → Nat) (LH : K → W → Nat) :
    V ⊕ (K × W) → Nat
  | .inl v => LG v
  | .inr p => oldOffset LG + blockCode LH p

theorem label_old_lt_fresh (LG : V → Nat) (LH : K → W → Nat)
    (u : V) (i : K) (w : W) :
    attachLabel LG LH (old u) < attachLabel LG LH (fresh i w) := by
  have h := lt_oldOffset LG u
  change LG u < oldOffset LG + blockCode LH (i, w)
  omega

theorem label_fresh_same_lt (LG : V → Nat) (LH : K → W → Nat)
    (i : K) (u v : W) :
    attachLabel LG LH (fresh i u) < attachLabel LG LH (fresh i v) ↔ LH i u < LH i v := by
  change oldOffset LG + blockCode LH (i, u) < oldOffset LG + blockCode LH (i, v) ↔ _
  rw [Nat.add_lt_add_iff_left]
  exact blockCode_same_lt LH i u v

theorem attachLabel_injective (LG : V → Nat) (LH : K → W → Nat)
    (hG : Function.Injective LG) (hH : ∀ i, Function.Injective (LH i)) :
    Function.Injective (attachLabel LG LH) := by
  intro u v huv
  cases u with
  | inl u =>
    cases v with
    | inl v => exact congrArg Sum.inl (hG huv)
    | inr v =>
      have h := label_old_lt_fresh LG LH u v.1 v.2
      exact False.elim (Nat.ne_of_lt h huv)
  | inr u =>
    cases v with
    | inl v =>
      have h := label_old_lt_fresh LG LH v u.1 u.2
      exact False.elim (Nat.ne_of_lt h huv.symm)
    | inr v =>
      have hcode : blockCode LH u = blockCode LH v := Nat.add_left_cancel huv
      exact congrArg Sum.inr (blockCode_injective LH hH hcode)

theorem attach_backBound (G : SimpleGraph V) (H : K → SimpleGraph W)
    (S : K → Finset V) (LG : V → Nat) (LH : K → W → Nat)
    (d a s : Nat) (hG : BackBound G LG d) (hH : ∀ i, BackBound (H i) (LH i) a)
    (hS : ∀ i, (S i).card ≤ s) :
    BackBound (attach G H S) (attachLabel LG LH) (max d (s+a)) := by
  intro v
  cases v with
  | inl v =>
    obtain ⟨D, hD, hcard⟩ := hG v
    refine ⟨D.image old, ?_, ?_⟩
    · intro x
      cases x with
      | inl u =>
        change old u ∈ D.image old ↔ LG u < LG v ∧ G.Adj u v
        rw [old_mem_image]
        exact hD u
      | inr p =>
        constructor
        · intro hx
          obtain ⟨u, _, hEq⟩ := Finset.mem_image.mp hx
          change Sum.inl u = Sum.inr p at hEq
          cases hEq
        · rintro ⟨hlt, _⟩
          have hrev := label_old_lt_fresh LG LH v p.1 p.2
          exact False.elim (Nat.lt_asymm hlt hrev)
    · rw [Finset.card_image_of_injective _ old_injective]
      exact hcard.trans (Nat.le_max_left _ _)
  | inr p =>
    rcases p with ⟨i, w⟩
    obtain ⟨D, hD, hcard⟩ := hH i w
    refine ⟨(S i).image old ∪ D.image (fresh i), ?_, ?_⟩
    · intro x
      cases x with
      | inl u =>
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hx | hx
          · have hu : u ∈ S i := (old_mem_image _ _).mp hx
            exact ⟨label_old_lt_fresh LG LH u i w, hu⟩
          · obtain ⟨z, _, hEq⟩ := Finset.mem_image.mp hx
            change Sum.inr (i, z) = Sum.inl u at hEq
            cases hEq
        · rintro ⟨_, hadj⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hadj, rfl⟩)
      | inr p =>
        rcases p with ⟨j, z⟩
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hx | hx
          · obtain ⟨u, _, hEq⟩ := Finset.mem_image.mp hx
            change Sum.inl u = Sum.inr (j, z) at hEq
            cases hEq
          · obtain ⟨z', hz', hEq⟩ := Finset.mem_image.mp hx
            change Sum.inr (i, z') = Sum.inr (j, z) at hEq
            obtain ⟨hij, hzz⟩ := Prod.mk.inj (Sum.inr.inj hEq)
            subst j
            subst z'
            have hz := (hD z).mp hz'
            exact ⟨(label_fresh_same_lt LG LH i z w).mpr hz.1, rfl, hz.2⟩
        · rintro ⟨hlt, hadj⟩
          obtain ⟨hji, hz⟩ := hadj
          change j = i at hji
          dsimp at hz
          subst j
          have hlocal := (label_fresh_same_lt LG LH i z w).mp hlt
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨z, (hD z).mpr ⟨hlocal, hz⟩, rfl⟩)
    · calc
        ((S i).image old ∪ D.image (fresh i)).card ≤
            ((S i).image old).card + (D.image (fresh i)).card := Finset.card_union_le _ _
        _ ≤ (S i).card + D.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ s+a := Nat.add_le_add (hS i) hcard
        _ ≤ max d (s+a) := Nat.le_max_right _ _

#print axioms attachLabel_injective
#print axioms attach_backBound

end BlockAttachment
