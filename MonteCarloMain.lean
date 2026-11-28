import MonteCarloGraph
import OrderedPoolGraph
import PoolSize

/-! Unconditional size and ordering certificates for every random output,
together with the already proved chromatic failure count.  Running time and
the Python implementation are not claims of this Lean file. -/

namespace PoolMonteCarlo

theorem sampledGraph_ordered {d confidence : Nat} (σ : Schedule d confidence) :
    ∃ label : PoolGraph.Vertex d (sampleCount d confidence) (4*d) → Nat,
      Function.Injective label ∧ ∀ v,
        ∃ D : Finset (PoolGraph.Vertex d (sampleCount d confidence) (4*d)),
          (∀ u, u ∈ D ↔ label u < label v ∧ (sampledGraph σ).Adj u v) ∧ D.card ≤ d := by
  classical
  obtain ⟨label, hinj, hbound⟩ := (sampledSelection σ).ordered_degeneracy_witness
  refine ⟨label, hinj, ?_⟩
  intro v
  refine ⟨Finset.univ.filter (fun u => label u < label v ∧ (sampledGraph σ).Adj u v), ?_, ?_⟩
  · intro u
    simp
  · convert hbound v using 1
    congr 1
    ext u
    constructor
    · intro hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩

theorem zero_confidence_count_le (d : Nat) (hd : 0 < d) :
    sampleCount d 0 ≤ 2^(10*d) := by
  have hd3 : d ≤ d^3 := by
    calc
      d = d*1 := by simp
      _ ≤ d*d^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hd)
      _ = d^3 := by ring
  have hq : sampleCount d 0 ≤ 2*PoolSize.branching d := by
    calc
      sampleCount d 0 = 8^d*(4*d^3+4*d+1) := by simp [sampleCount]
      _ ≤ 8^d*(2*(4*d^3+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*PoolSize.branching d := by unfold PoolSize.branching; ring
  calc
    _ ≤ 2*PoolSize.branching d := hq
    _ ≤ 2*2^(9*d) := Nat.mul_le_mul_left _ (PoolSize.branching_le d hd)
    _ = 2^(9*d+1) := by rw [pow_succ]; ring
    _ ≤ 2^(10*d) := Nat.pow_le_pow_right (by decide) (by omega)

theorem zero_confidence_size_le (d : Nat) (hd : 0 < d) :
    Fintype.card (PoolGraph.Vertex d (sampleCount d 0) (4*d)) ≤ 2^(44*d^2) := by
  have hq : 2 ≤ sampleCount d 0 := by
    have hold := PoolSize.branching_ge_two d hd
    calc
      2 ≤ PoolSize.branching d := hold
      _ = 8^d*(4*d^3+1) := by unfold PoolSize.branching; ring
      _ ≤ 8^d*(4*d^3+4*d+0+1) := Nat.mul_le_mul_left _ (by omega)
      _ = sampleCount d 0 := rfl
  have hsum := PoolSize.geometric_sum_le (sampleCount d 0) (4*d) hq
  have hp : 1 ≤ (sampleCount d 0)^(4*d) := Nat.one_le_pow _ _ (by omega)
  have hcard := PoolGraph.vertex_card_le d (sampleCount d 0) (4*d)
  rw [Fin.sum_univ_eq_sum_range (fun i => sampleCount d 0 ^ (i+1)) (4*d)] at hcard
  calc
    _ ≤ d+2*d*(∑ i ∈ Finset.range (4*d), sampleCount d 0 ^ (i+1)) := hcard
    _ ≤ 5*d*(sampleCount d 0)^(4*d) := by nlinarith
    _ ≤ 2^(4*d) * (2^(10*d))^(4*d) :=
      Nat.mul_le_mul (PoolSize.five_mul_le d hd)
        (Nat.pow_le_pow_left (zero_confidence_count_le d hd) (4*d))
    _ = 2^(40*d^2+4*d) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      ring
    _ ≤ 2^(44*d^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem half_success_graphs (d : Nat) (hd : 0 < d) :
    2*(graphFailures d 0).card ≤ Fintype.card (Schedule d 0) := by
  simpa using graph_failure_bound d 0 hd

#print axioms sampledGraph_ordered
#print axioms zero_confidence_size_le
#print axioms half_success_graphs

end PoolMonteCarlo
