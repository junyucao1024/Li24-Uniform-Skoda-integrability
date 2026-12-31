module

public import UniformSkoda.Reduction.RamifiedFamilyRotations

/-!
# Equality in the separated Kummer space

Over a single old chart, two lifts agree precisely when a tuple of
roots of unity takes one point to the other and transports the phase.
At zero the power and product equations alone need not detect distinct
branches. The proof uses openness of the lifts to approximate any
coincident pair by coincident pairs off the central fibre.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda.Ramification

open Kummer

variable {X : Type*} [TopologicalSpace X]

/-- An equality of images under two open charts can be approximated
by equalities over a dense subset of the first chart. -/
private theorem mem_closed_of_punctured {p q : ℕ} {f g : Ambient p q → X}
    (hf : ContinuousOn f (ball 0 1))
    (hg : ∀ V, IsOpen V → V ⊆ ball 0 1 → IsOpen (g '' V))
    {C : Set (Ambient p q × Ambient p q)} (hC : IsClosed C)
    (h : ∀ z ∈ Branches.punctured p q, ∀ w ∈ ball 0 1, f z = g w → (z, w) ∈ C)
    {z w : Ambient p q} (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) (he : f z = g w) :
    (z, w) ∈ C := by
  apply hC.closure_subset
  apply mem_closure_iff_nhds.mpr
  intro T hT
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hT
  obtain ⟨W, hW, ho, hw'⟩ := _root_.mem_nhds_iff.mp (inter_mem hV (isOpen_ball.mem_nhds hw))
  have him : g '' W ∈ 𝓝 (f z) := by
    rw [he]
    exact (hg W ho (hW.trans inter_subset_right)).mem_nhds (mem_image_of_mem _ hw')
  have hu := inter_mem hU ((hf.continuousAt (isOpen_ball.mem_nhds hz)).preimage_mem_nhds him)
  obtain ⟨a, ⟨ha, b, hb, hb'⟩, ha'⟩ :=
    mem_closure_iff_nhds.mp (Branches.subset_closure_punctured hz) _ hu
  exact ⟨(a, b), hsub ⟨ha, (hW hb).1⟩, h _ ha' _ (hW hb).2 hb'.symm⟩

variable [T2Space X] [CompletelyRegularSpace X] {π : X → ℂ} (R : Ramification π)
    {d : MonomialChart π} (hd : d ∈ R.atlas)

/-- The positive exponents are independent of the phase. -/
@[expose] def exponents : Exponents d.c.p := fun i =>
  ⟨R.N / d.m i, by
    have h := R.pos
    rw [← Nat.div_mul_cancel (R.dvd d hd i)] at h
    exact Nat.pos_of_mul_pos_right h⟩

/-- A lifted parametrization with prescribed phase and the same
coordinate domain as the old chart. -/
@[expose] def phaseMap (b : R.Phases d) : Ambient d.c.p d.c.q → R.Space :=
  (R.chart (R.phase hd b) hd).map

theorem continuousOn_phaseMap (b : R.Phases d) :
    ContinuousOn (R.phaseMap hd b) (ball 0 1) :=
  (R.chart (R.phase hd b) hd).continuous

theorem opens_phaseMap (b : R.Phases d) :
    ∀ V, IsOpen V → V ⊆ ball 0 1 → IsOpen (R.phaseMap hd b '' V) :=
  (R.chart (R.phase hd b) hd).opens

theorem proj_phaseMap (b : R.Phases d) {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1) :
    Branches.proj R.covers (R.phaseMap hd b z) =
      (d.c.map (powerCoordinates (fun i => (R.exponents hd i : ℕ)) z), b.val * ∏ i, z.1 i) :=
  Branches.proj_lift (R.cover_mem (k := R.phase hd b) hd) hz

theorem matching_of_phaseMap_eq {b b' : R.Phases d} {z w : Ambient d.c.p d.c.q}
    (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) (he : R.phaseMap hd b z = R.phaseMap hd b' w) :
    (z, w) ∈ matching (R.exponents hd) b.val b'.val := by
  refine mem_closed_of_punctured (R.continuousOn_phaseMap hd b) (R.opens_phaseMap hd b')
    (isClosed_matching _ _ _) ?_ hz hw he
  intro x hx y hy hxy
  have h := congrArg (Branches.proj R.covers) hxy
  rw [R.proj_phaseMap hd b hx.1, R.proj_phaseMap hd b' hy] at h
  obtain ⟨hp, hb⟩ := Prod.mk.inj h
  have hn : b'.val * ∏ i, y.1 i ≠ 0 := hb ▸ mul_ne_zero
    (show b.val ≠ 0 from (R.phase hd b).b_ne) (Finset.prod_ne_zero_iff.mpr fun i _ => hx.2 i)
  exact mem_matching_of_nonzero hx.2 (fun i => Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul hn) i (Finset.mem_univ i))
    (d.inj (mapsTo_powerCoordinates_ball (fun i => (R.exponents hd i).property) hx.1)
      (mapsTo_powerCoordinates_ball (fun i => (R.exponents hd i).property) hy) hp) hb

/-- A rotation transporting one phase to another preserves the point in
the separated space. At a zero coordinate this follows by continuity
from the corresponding equality on the punctured polydisc. -/
theorem phaseMap_rotate {b b' : R.Phases d} {ζ : Rotations (R.exponents hd)}
    (hζ : b'.val * character (R.exponents hd) ζ = b.val)
    {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1) :
    R.phaseMap hd b z = R.phaseMap hd b' (rotate ζ z) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (Branches.subset_closure_punctured hz)
  have hc := (R.continuousOn_phaseMap hd b).continuousAt (isOpen_ball.mem_nhds hz)
  have hc' := ((R.continuousOn_phaseMap hd b').continuousAt
    (isOpen_ball.mem_nhds ((rotate_mem_ball ζ).mpr hz))).comp
      (continuous_rotate ζ).continuousAt
  refine tendsto_nhds_unique_of_eventuallyEq
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Branches.punctured d.c.p d.c.q)))
    (hc'.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have he : Branches.proj R.covers (R.phaseMap hd b w) =
      Branches.proj R.covers (R.phaseMap hd b' (rotate ζ w)) := by
    rw [R.proj_phaseMap hd b hw.1, R.proj_phaseMap hd b' ((rotate_mem_ball ζ).mpr hw.1),
      rotate_power, prod_rotate, ← mul_assoc, hζ]
  have hm : Branches.proj R.covers (R.phaseMap hd b w) ∈ puncturedChange π R.N := by
    rw [R.proj_phaseMap hd b hw.1]
    exact (R.phase hd b).pair_puncture hw
  have hm' : Branches.proj R.covers (R.phaseMap hd b' (rotate ζ w)) ∈ puncturedChange π R.N := he ▸ hm
  exact Branches.proj_injOn _ hm hm' he

/-- Equality criterion for arbitrary phases, valid on the full
polydisc and in particular at the origin. -/
theorem phaseMap_eq_iff {b b' : R.Phases d} {z w : Ambient d.c.p d.c.q}
    (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) :
    R.phaseMap hd b z = R.phaseMap hd b' w ↔
      ∃ ζ : Rotations (R.exponents hd),
        b'.val * character (R.exponents hd) ζ = b.val ∧ rotate ζ z = w := by
  refine ⟨R.matching_of_phaseMap_eq hd hz hw, ?_⟩
  rintro ⟨ζ, hζ, rfl⟩
  exact R.phaseMap_rotate hd hζ hz

end UniformSkoda.Ramification
