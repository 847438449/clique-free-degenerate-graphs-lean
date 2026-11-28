import BlockAttachment
import FinitePoolCover
import GeneralPoolCounts

/-! Concrete finite graphs equipped with a predetermined family of
independent outputs.  The color property is universal over color types;
no bound on the palette is a hypothesis. -/

namespace BalancedGadget

open FinitePoolCover

def Proper {V C : Type*} (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

structure Gadget (r a b h : Nat) where
  V : Type
  finiteV : Fintype V
  decV : DecidableEq V
  P : Type
  finiteP : Fintype P
  decP : DecidableEq P
  graph : SimpleGraph V
  label : V → Nat
  label_injective : Function.Injective label
  backBound : BlockAttachment.BackBound graph label a
  cliqueFree : graph.CliqueFree r
  pool : P → Finset V
  pool_card : ∀ p, (pool p).card = b
  pool_independent : ∀ p, BlockAttachment.Independent graph (pool p)
  balanced : ∀ (C : Type) (c : V → C), Proper graph c →
    ∃ p, ∀ k : C, colorCount (pool p) c k ≤ h

attribute [instance] Gadget.finiteV Gadget.decV Gadget.finiteP Gadget.decP

def vertexCount {r a b h : Nat} (G : Gadget r a b h) : Nat := Fintype.card G.V
def outputCount {r a b h : Nat} (G : Gadget r a b h) : Nat := Fintype.card G.P

structure Picks {r a j cap : Nat} (G : Gadget r a j cap) (s h Q : Nat) where
  pick : G.P → Fin Q → Finset G.V
  subset : ∀ p b, pick p b ⊆ G.pool p
  card : ∀ p b, (pick p b).card = s
  covers : ∀ p (C : Type) (c : G.V → C), ∃ b,
    ∀ k : C, h ≤ colorCount (G.pool p) c k →
      ∃ v ∈ pick p b, c v = k

noncomputable def choosePicks {r a j cap : Nat} (G : Gadget r a j cap)
    (s h : Nat) (hh : 0 < h) (hsj : s ≤ j) (hj : 0 < j) (hupper : j ≤ s*h) :
    Picks G s h (8^s * (j*j+1)) := by
  classical
  have he p := exists_cover_on_pool.{0,0} (G.pool p) s h j
    (G.pool_card p) hh hsj hj hupper
  exact {
    pick := fun p => Classical.choose (he p)
    subset := fun p => (Classical.choose_spec (he p)).1
    card := fun p => (Classical.choose_spec (he p)).2.1
    covers := fun p => (Classical.choose_spec (he p)).2.2 }

theorem newPool_colorCap {V W K C : Type*}
    [DecidableEq V] [DecidableEq W] [DecidableEq K]
    (G : SimpleGraph V) (H : K → SimpleGraph W) (S : K → Finset V)
    (J : Finset V) (i : K) (I : Finset W)
    (c : V ⊕ (K × W) → C) (hc : Proper (BlockAttachment.attach G H S) c)
    (threshold batchCap cap : Nat) (hbudget : threshold+batchCap ≤ cap+1)
    (hcap : ∀ k, colorCount J (fun v => c (BlockAttachment.old v)) k ≤ cap)
    (hbatch : ∀ k, colorCount I (fun w => c (BlockAttachment.fresh i w)) k ≤ batchCap)
    (hhit : ∀ k, threshold ≤ colorCount J (fun v => c (BlockAttachment.old v)) k →
      ∃ v ∈ S i, c (BlockAttachment.old v) = k) :
    ∀ k, colorCount (BlockAttachment.newPool J (S i) i I) c k ≤ cap := by
  classical
  let U := J.image (@BlockAttachment.old V W K)
  let A := (S i).image (@BlockAttachment.old V W K)
  let B := I.image (@BlockAttachment.fresh V W K i)
  have hU : GeneralPoolCounts.ColorCap U c cap := by
    intro k
    change colorCount U c k ≤ cap
    rw [show U = J.image (@BlockAttachment.old V W K) from rfl,
      colorCount_image J _ BlockAttachment.old_injective]
    exact hcap k
  have hB : GeneralPoolCounts.ColorCap B c batchCap := by
    intro k
    change colorCount B c k ≤ batchCap
    rw [show B = I.image (@BlockAttachment.fresh V W K i) from rfl,
      colorCount_image I _ (BlockAttachment.fresh_injective i)]
    exact hbatch k
  have hblocked : ∀ k : C,
      threshold ≤ (U.filter (fun v => c v = k)).card → ∀ w ∈ B, c w ≠ k := by
    intro k hk w hw hwk
    have hlarge : threshold ≤ colorCount J
        (fun v => c (BlockAttachment.old v)) k := by
      change threshold ≤ colorCount U c k at hk
      simpa only [U, colorCount_image J _ BlockAttachment.old_injective] using hk
    obtain ⟨v, hv, hvk⟩ := hhit k hlarge
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    exact hc (BlockAttachment.old v) (BlockAttachment.fresh i z)
      ((BlockAttachment.adj_old_fresh G H S v i z).mpr hv) (hvk.trans hwk.symm)
  have hstep := GeneralPoolCounts.pool_step_cap U A B c threshold batchCap cap
    hbudget hU hB hblocked
  have heq : BlockAttachment.newPool J (S i) i I = (U \ A) ∪ B := by
    dsimp [BlockAttachment.newPool, U, A, B]
    rw [Finset.image_sdiff J (S i) BlockAttachment.old_injective]
  intro k
  rw [heq]
  exact hstep k

theorem expand_balanced {r A j cap q a m h s Q : Nat}
    (G : Gadget r A j cap) (H : Gadget q a m h) (F : Picks G s h Q)
    (hbudget : h+h ≤ cap+1) :
    ∀ (C : Type) (c : G.V ⊕ ((G.P × Fin Q) × H.V) → C),
      Proper (BlockAttachment.attach G.graph (fun _ => H.graph)
        (fun i : G.P × Fin Q => F.pick i.1 i.2)) c →
      ∃ p : (G.P × Fin Q) × H.P, ∀ k : C,
        colorCount (BlockAttachment.newPool (G.pool p.1.1)
          (F.pick p.1.1 p.1.2) p.1 (H.pool p.2)) c k ≤ cap := by
  intro C c hc
  have hold : Proper G.graph (fun v => c (BlockAttachment.old v)) := by
    intro u v huv
    exact hc _ _ ((BlockAttachment.adj_old _ _ _ u v).mpr huv)
  obtain ⟨p, hp⟩ := G.balanced C _ hold
  obtain ⟨b, hb⟩ := F.covers p C (fun v => c (BlockAttachment.old v))
  have hnew : Proper H.graph (fun w => c (BlockAttachment.fresh (p,b) w)) := by
    intro u v huv
    exact hc _ _ ((BlockAttachment.adj_fresh _ _ _ (p,b) (p,b) u v).mpr ⟨rfl, huv⟩)
  obtain ⟨o, ho⟩ := H.balanced C _ hnew
  refine ⟨((p,b),o), ?_⟩
  exact newPool_colorCap G.graph (fun _ => H.graph)
    (fun i : G.P × Fin Q => F.pick i.1 i.2) (G.pool p) (p,b) (H.pool o)
    c hc h h cap hbudget hp ho hb

#print axioms choosePicks
#print axioms newPool_colorCap
#print axioms expand_balanced

end BalancedGadget
