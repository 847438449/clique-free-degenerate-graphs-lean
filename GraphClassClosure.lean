import Mathlib.Data.Finset.Card

/-!
An elementary finite form of the graph specialization of free amalgamation.
This is a known structural obstruction, not an originality claim.

`P s` is membership of the induced graph on the finite vertex set `s` in a
graph class. `freeUnion` is the exact closure hypothesis: both pieces are in
the class and there is no edge between their exclusive parts.
-/
namespace StrategyResearch

def IsCliqueOn {V : Type*} (R : V → V → Prop) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → R u v

theorem all_sets_of_cliques_and_free_union
    {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (hsymm : ∀ {u v}, R u v → R v u)
    (P : Finset V → Prop)
    (cliques : ∀ s, IsCliqueOn R s → P s)
    (freeUnion : ∀ a b : Finset V,
      (∀ u ∈ a, u ∉ b → ∀ v ∈ b, v ∉ a → ¬ R u v) →
      P a → P b → P (a ∪ b)) :
    ∀ s : Finset V, P s := by
  classical
  intro s
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hc : IsCliqueOn R s
  · exact cliques s hc
  · have hex : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ R u v := by
      by_contra h
      apply hc
      intro u hu v hv huv
      by_contra hR
      exact h ⟨u, hu, v, hv, huv, hR⟩
    obtain ⟨u, hu, v, hv, huv, hnon⟩ := hex
    have hPu : P (s.erase u) := ih _ (Finset.erase_ssubset hu)
    have hPv : P (s.erase v) := ih _ (Finset.erase_ssubset hv)
    have hcross : ∀ x ∈ s.erase u, x ∉ s.erase v →
        ∀ y ∈ s.erase v, y ∉ s.erase u → ¬ R x y := by
      intro x hx hxb y hy hya hxy
      have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
      have hys : y ∈ s := (Finset.mem_erase.mp hy).2
      have hxv : x = v := by
        by_contra hne
        exact hxb (Finset.mem_erase.mpr ⟨hne, hxs⟩)
      have hyu : y = u := by
        by_contra hne
        exact hya (Finset.mem_erase.mpr ⟨hne, hys⟩)
      subst x
      subst y
      exact hnon (hsymm hxy)
    have hunion : s.erase u ∪ s.erase v = s := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_erase.mp hx).2
        · exact (Finset.mem_erase.mp hx).2
      · intro hx
        by_cases hxu : x = u
        · subst x
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨huv, hu⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hxu, hx⟩))
    rw [← hunion]
    exact freeUnion _ _ hcross hPu hPv

/-- Safe deletion/merging must supply a graph homomorphism into the retained
graph. Any proper coloring of the retained graph pulls back to a proper
coloring of the original graph. No unproved chromatic conclusion is assumed. -/
theorem coloring_pulls_back
    {V W C : Type*} (R : V → V → Prop) (S : W → W → Prop)
    (f : V → W) (hf : ∀ u v, R u v → S (f u) (f v))
    (c : W → C) (hc : ∀ u v, S u v → c u ≠ c v) :
    ∀ u v, R u v → c (f u) ≠ c (f v) := by
  intro u v huv
  exact hc (f u) (f v) (hf u v huv)

/-- In an induced-hereditary class closed under free unions, membership of a
finite induced graph is completely determined by its induced cliques.
This is the finite graph specialization of the known free-amalgamation fact. -/
theorem membership_iff_clique_subsets
    {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (hsymm : ∀ {u v}, R u v → R v u)
    (P : Finset V → Prop)
    (hereditary : ∀ a b, a ⊆ b → P b → P a)
    (freeUnion : ∀ a b : Finset V,
      (∀ u ∈ a, u ∉ b → ∀ v ∈ b, v ∉ a → ¬ R u v) →
      P a → P b → P (a ∪ b)) (s : Finset V) :
    P s ↔ ∀ t ⊆ s, IsCliqueOn R t → P t := by
  classical
  constructor
  · intro hs t hts _
    exact hereditary t s hts hs
  · intro hcliques
    have hall : ∀ t : Finset V, t ⊆ s → P t := by
      apply all_sets_of_cliques_and_free_union R hsymm (fun t => t ⊆ s → P t)
      · intro t ht hts
        exact hcliques t hts ht
      · intro a b hcross hPa hPb habs
        exact freeUnion a b hcross
          (hPa (Finset.Subset.trans Finset.subset_union_left habs))
          (hPb (Finset.Subset.trans Finset.subset_union_right habs))
    exact hall s (Finset.Subset.refl _)

#print axioms all_sets_of_cliques_and_free_union
#print axioms coloring_pulls_back
#print axioms membership_iff_clique_subsets

end StrategyResearch
