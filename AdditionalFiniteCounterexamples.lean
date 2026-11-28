import StrategyTree

/-!
# Two additional finite obstructions to unqualified compression

All adjacency tables, quotient edges, degree-order certificates,
independent old-neighborhood certificates, and stated coloring/cycle
witnesses are checked by the Lean kernel using ordinary `decide`.

Scope: these are finite graph facts. The connection between the
49-vertex table and the online strategy is the separate documented
hand proof; no theorem about execution of the Python generator is
claimed here. No claim rules out all possible compression schemes.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace AdditionalFiniteCounterexamples

def BackAdj {n : Nat} (b : Fin n → Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ b v ∨ v ∈ b u

instance {n : Nat} (b : Fin n → Finset (Fin n)) (u v : Fin n) :
    Decidable (BackAdj b u v) := by
  unfold BackAdj
  infer_instance

theorem backAdj_symm {n : Nat} {b : Fin n → Finset (Fin n)}
    {u v : Fin n} (h : BackAdj b u v) : BackAdj b v u := h.symm

theorem adj_mem_of_le {n : Nat} (b : Fin n → Finset (Fin n))
    (before : ∀ v u, u ∈ b v → u < v)
    {u v : Fin n} (h : BackAdj b u v) (huv : u ≤ v) : u ∈ b v := by
  rcases h with h | h
  · exact h
  · exact (not_lt_of_ge huv (before u v h)).elim

theorem earlier_neighborhood_exact {n : Nat} (b : Fin n → Finset (Fin n))
    (before : ∀ v u, u ∈ b v → u < v) (u v : Fin n) :
    (u < v ∧ BackAdj b u v) ↔ u ∈ b v := by
  constructor
  · intro h
    exact adj_mem_of_le b before h.2 (le_of_lt h.1)
  · intro h
    exact ⟨before v u h, Or.inl h⟩

theorem independent_back_neighborhoods_imply_triangle_free
    {n : Nat} (b : Fin n → Finset (Fin n))
    (before : ∀ v u, u ∈ b v → u < v)
    (independent : ∀ v, ∀ u ∈ b v, ∀ w ∈ b v, ¬ BackAdj b u w) :
    ∀ x y z, ¬ (BackAdj b x y ∧ BackAdj b y z ∧ BackAdj b z x) := by
  intro x y z h
  rcases h with ⟨hxy, hyz, hzx⟩
  rcases le_total x y with hle | hle
  · rcases le_total y z with hyzle | hzyle
    · exact independent z x
        (adj_mem_of_le b before (backAdj_symm hzx) (le_trans hle hyzle))
        y (adj_mem_of_le b before hyz hyzle) hxy
    · exact independent y x (adj_mem_of_le b before hxy hle)
        z (adj_mem_of_le b before (backAdj_symm hyz) hzyle) (backAdj_symm hzx)
  · rcases le_total x z with hxzle | hzxle
    · exact independent z x (adj_mem_of_le b before (backAdj_symm hzx) hxzle)
        y (adj_mem_of_le b before hyz (le_trans hle hxzle)) hxy
    · exact independent x y (adj_mem_of_le b before (backAdj_symm hxy) hle)
        z (adj_mem_of_le b before hzx hzxle) hyz


def back49 (v : Fin 49) : Finset (Fin 49) :=
  match v.val with
  | 2 => {0, 1}
  | 3 => {0, 1}
  | 4 => {0, 1}
  | 7 => {2}
  | 10 => {8}
  | 11 => {9, 10}
  | 12 => {8, 9}
  | 14 => {8, 13}
  | 15 => {8}
  | 16 => {13, 15}
  | 17 => {3}
  | 20 => {18}
  | 21 => {19, 20}
  | 22 => {18, 19}
  | 24 => {18, 23}
  | 25 => {18}
  | 26 => {23, 25}
  | 28 => {4}
  | 31 => {29}
  | 32 => {30, 31}
  | 33 => {29, 30}
  | 35 => {29, 34}
  | 36 => {29}
  | 37 => {34, 36}
  | 38 => {4}
  | 41 => {39}
  | 42 => {40, 41}
  | 43 => {39, 40}
  | 45 => {39, 44}
  | 46 => {39}
  | 47 => {44, 46}
  | 48 => {0, 1}
  | _ => ∅


theorem back49_before : ∀ v u : Fin 49, u ∈ back49 v → u < v := by decide

theorem back49_card_le : ∀ v : Fin 49, (back49 v).card ≤ 2 := by decide

theorem back49_independent :
    ∀ v : Fin 49, ∀ u ∈ back49 v, ∀ w ∈ back49 v, ¬ BackAdj back49 u w := by
  decide

theorem back49_triangle_free :
    ∀ x y z : Fin 49, ¬ (BackAdj back49 x y ∧ BackAdj back49 y z ∧ BackAdj back49 z x) :=
  independent_back_neighborhoods_imply_triangle_free back49 back49_before back49_independent

theorem back49_earlier_neighborhood_exact (u v : Fin 49) :
    (u < v ∧ BackAdj back49 u v) ↔ u ∈ back49 v :=
  earlier_neighborhood_exact back49 back49_before u v

def back19 (v : Fin 19) : Finset (Fin 19) :=
  match v.val with
  | 2 => {0, 1}
  | 3 => {0, 1}
  | 4 => {0, 1}
  | 7 => {2, 3, 4}
  | 10 => {8}
  | 11 => {9, 10}
  | 12 => {8, 9}
  | 14 => {8, 13}
  | 15 => {8}
  | 16 => {13, 15}
  | 18 => {0, 1}
  | _ => ∅


theorem back19_before : ∀ v u : Fin 19, u ∈ back19 v → u < v := by decide

theorem back19_card_le : ∀ v : Fin 19, (back19 v).card ≤ 3 := by decide

theorem back19_independent :
    ∀ v : Fin 19, ∀ u ∈ back19 v, ∀ w ∈ back19 v, ¬ BackAdj back19 u w := by
  decide

theorem back19_triangle_free :
    ∀ x y z : Fin 19, ¬ (BackAdj back19 x y ∧ BackAdj back19 y z ∧ BackAdj back19 z x) :=
  independent_back_neighborhoods_imply_triangle_free back19 back19_before back19_independent

theorem back19_earlier_neighborhood_exact (u v : Fin 19) :
    (u < v ∧ BackAdj back19 u v) ↔ u ∈ back19 v :=
  earlier_neighborhood_exact back19 back19_before u v

def fold49 (v : Fin 49) : Fin 19 :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 16
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 17
  | 28 => 7
  | 29 => 8
  | 30 => 9
  | 31 => 10
  | 32 => 11
  | 33 => 12
  | 34 => 13
  | 35 => 14
  | 36 => 15
  | 37 => 16
  | 38 => 7
  | 39 => 8
  | 40 => 9
  | 41 => 10
  | 42 => 11
  | 43 => 12
  | 44 => 13
  | 45 => 14
  | 46 => 15
  | 47 => 16
  | 48 => 18
  | _ => 0

def edgeLift (u v : Fin 19) : Fin 49 × Fin 49 :=
  match u.val, v.val with

  | 0, 2 => (0, 2)

  | 0, 3 => (0, 3)

  | 0, 4 => (0, 4)

  | 0, 18 => (0, 48)

  | 1, 2 => (1, 2)

  | 1, 3 => (1, 3)

  | 1, 4 => (1, 4)

  | 1, 18 => (1, 48)

  | 2, 0 => (2, 0)

  | 2, 1 => (2, 1)

  | 2, 7 => (2, 7)

  | 3, 0 => (3, 0)

  | 3, 1 => (3, 1)

  | 3, 7 => (3, 17)

  | 4, 0 => (4, 0)

  | 4, 1 => (4, 1)

  | 4, 7 => (4, 28)

  | 7, 2 => (7, 2)

  | 7, 3 => (17, 3)

  | 7, 4 => (28, 4)

  | 8, 10 => (8, 10)

  | 8, 12 => (8, 12)

  | 8, 14 => (8, 14)

  | 8, 15 => (8, 15)

  | 9, 11 => (9, 11)

  | 9, 12 => (9, 12)

  | 10, 8 => (10, 8)

  | 10, 11 => (10, 11)

  | 11, 9 => (11, 9)

  | 11, 10 => (11, 10)

  | 12, 8 => (12, 8)

  | 12, 9 => (12, 9)

  | 13, 14 => (13, 14)

  | 13, 16 => (13, 16)

  | 14, 8 => (14, 8)

  | 14, 13 => (14, 13)

  | 15, 8 => (15, 8)

  | 15, 16 => (15, 16)

  | 16, 13 => (16, 13)

  | 16, 15 => (16, 15)

  | 18, 0 => (48, 0)

  | 18, 1 => (48, 1)

  | _, _ => (0, 0)


theorem fold49_surjective : Function.Surjective fold49 := by
  unfold Function.Surjective
  decide

theorem fold49_maps_edges :
    ∀ u v : Fin 49, BackAdj back49 u v → BackAdj back19 (fold49 u) (fold49 v) := by
  decide

theorem edgeLift_valid :
    ∀ u v : Fin 19, BackAdj back19 u v →
      BackAdj back49 (edgeLift u v).1 (edgeLift u v).2 ∧
      fold49 (edgeLift u v).1 = u ∧ fold49 (edgeLift u v).2 = v := by
  decide

theorem folded_edges_are_exact (u v : Fin 19) :
    BackAdj back19 u v ↔
      ∃ a b : Fin 49, fold49 a = u ∧ fold49 b = v ∧ BackAdj back49 a b := by
  constructor
  · intro h
    have hl := edgeLift_valid u v h
    exact ⟨(edgeLift u v).1, (edgeLift u v).2, hl.2.1, hl.2.2, hl.1⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    have hm := fold49_maps_edges a b hab
    simpa only [ha, hb] using hm

def core33 (v : Fin 6) : Fin 19 :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | _ => 0


theorem core33_injective : Function.Injective core33 := by
  unfold Function.Injective
  decide

theorem core33_edges_exact :
    ∀ i j : Fin 6, BackAdj back19 (core33 i) (core33 j) ↔
      (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val) := by
  decide

theorem core33_degree_three :
    ∀ i : Fin 6,
      (Finset.univ.filter (fun j : Fin 6 => BackAdj back19 (core33 i) (core33 j))).card = 3 := by
  decide

def batch8 (v : Fin 8) : Finset (Fin 8) :=
  match v.val with
  | 1 => {0}
  | 4 => {1, 2}
  | 5 => {1, 2}
  | 6 => {1, 3}
  | 7 => {0, 3}
  | _ => ∅


theorem batch8_before : ∀ v u : Fin 8, u ∈ batch8 v → u < v := by decide

theorem batch8_card_le : ∀ v : Fin 8, (batch8 v).card ≤ 2 := by decide

theorem batch8_independent :
    ∀ v : Fin 8, ∀ u ∈ batch8 v, ∀ w ∈ batch8 v, ¬ BackAdj batch8 u w := by
  decide

theorem batch8_triangle_free :
    ∀ x y z : Fin 8, ¬ (BackAdj batch8 x y ∧ BackAdj batch8 y z ∧ BackAdj batch8 z x) :=
  independent_back_neighborhoods_imply_triangle_free batch8 batch8_before batch8_independent

theorem batch8_earlier_neighborhood_exact (u v : Fin 8) :
    (u < v ∧ BackAdj batch8 u v) ↔ u ∈ batch8 v :=
  earlier_neighborhood_exact batch8 batch8_before u v

def kept7 (v : Fin 7) : Finset (Fin 7) :=
  match v.val with
  | 1 => {0}
  | 4 => {1, 2}
  | 5 => {1, 2}
  | 6 => {0, 3}
  | _ => ∅


theorem kept7_before : ∀ v u : Fin 7, u ∈ kept7 v → u < v := by decide

theorem kept7_card_le : ∀ v : Fin 7, (kept7 v).card ≤ 2 := by decide

theorem kept7_independent :
    ∀ v : Fin 7, ∀ u ∈ kept7 v, ∀ w ∈ kept7 v, ¬ BackAdj kept7 u w := by
  decide

theorem kept7_triangle_free :
    ∀ x y z : Fin 7, ¬ (BackAdj kept7 x y ∧ BackAdj kept7 y z ∧ BackAdj kept7 z x) :=
  independent_back_neighborhoods_imply_triangle_free kept7 kept7_before kept7_independent

theorem kept7_earlier_neighborhood_exact (u v : Fin 7) :
    (u < v ∧ BackAdj kept7 u v) ↔ u ∈ kept7 v :=
  earlier_neighborhood_exact kept7 kept7_before u v

def keep7 (v : Fin 7) : Fin 8 :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 7
  | _ => 0

def batchCycle (v : Fin 5) : Fin 8 :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 3
  | 4 => 7
  | _ => 0

def keptColor (v : Fin 7) : Fin 2 :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | _ => 0


theorem kept_graph_is_induced :
    ∀ u v : Fin 7, BackAdj kept7 u v ↔ BackAdj batch8 (keep7 u) (keep7 v) := by
  decide

theorem batchCycle_injective : Function.Injective batchCycle := by
  unfold Function.Injective
  decide

theorem batchCycle_edges :
    ∀ i : Fin 5, BackAdj batch8 (batchCycle i) (batchCycle (i + 1)) := by
  decide

theorem keptColor_is_proper :
    ∀ u v : Fin 7, BackAdj kept7 u v → keptColor u ≠ keptColor v := by
  decide

#print axioms back49_triangle_free
#print axioms back49_card_le
#print axioms back19_triangle_free
#print axioms back19_card_le
#print axioms folded_edges_are_exact
#print axioms core33_edges_exact
#print axioms core33_degree_three
#print axioms batchCycle_edges
#print axioms keptColor_is_proper

end AdditionalFiniteCounterexamples
