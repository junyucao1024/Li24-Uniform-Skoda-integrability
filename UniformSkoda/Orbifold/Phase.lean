module

public import UniformSkoda.Orbifold.Power

/-!
# Fixing the phase of lifted coordinates

Given a lift through the coordinate powers, choose a single constant
root making the new parameters coincide on a neighbourhood. The
separated maps then coincide by density of the punctured polydisc.
Equality at the prescribed point gives a constant rotation correcting
the chosen root back to the required phase without moving that point.
-/

public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace UniformSkoda.Orbifold

open Reduction Kummer

theorem analyticAt_rotate {p q : ℕ} {e : Exponents p}
    (ζ : Rotations e) (z : Ambient p q) : AnalyticAt ℂ (rotate ζ) z := by
  have h : ContDiff ℂ ω (rotate (q := q) ζ) := by unfold rotate; fun_prop
  exact h.contDiffAt.analyticAt

private theorem analyticAt_product {p q : ℕ} (b : ℂ) (z : Ambient p q) :
    AnalyticAt ℂ (fun v : Ambient p q => b * ∏ j, v.1 j) z := by
  have h : ContDiff ℂ ω (fun v : Ambient p q => b * ∏ j, v.1 j) := by fun_prop
  exact h.contDiffAt.analyticAt

variable {X : Type*} [TopologicalSpace X]
    {π : X → ℂ} (R : Ramification π) {a b : Kummer π R.N}
    {z : Ambient a.d.c.p a.d.c.q} {w : Ambient b.d.c.p b.d.c.q}
    {F : Ambient a.d.c.p a.d.c.q → Ambient b.d.c.p b.d.c.q}

private theorem point_phase (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : a.d.c.map (powerCoordinates a.e z) = b.d.c.map (powerCoordinates b.e w)) :
    ∃ c : R.Phases b.d, a.base z = c.val * ∏ j, w.1 j := by
  have hp : a.base z ^ R.N = b.base w ^ R.N :=
    (a.pair_equation hz).symm.trans ((congrArg π he).trans (b.pair_equation hw))
  change a.base z ^ R.N = (b.b * ∏ j, w.1 j) ^ R.N at hp
  rw [mul_pow, b.pow_eq] at hp
  by_cases h : (∏ j, w.1 j) = 0
  · refine ⟨⟨b.b, b.pow_eq⟩, ?_⟩
    rw [h, mul_zero]
    apply eq_zero_of_pow_eq_zero (n := R.N)
    rw [hp, h, zero_pow R.pos.ne', mul_zero]
  · exact ⟨⟨a.base z / ∏ j, w.1 j, by
        rw [div_pow, hp, mul_div_cancel_right₀ _ (pow_ne_zero _ h)]⟩, (div_mul_cancel₀ _ h).symm⟩

/-- One fixed phase suffices as a germ, including when both new
parameters vanish at the prescribed point. -/
theorem exists_phase (hF : AnalyticAt ℂ F z)
    (hm : ∀ᶠ v in 𝓝 z, v ∈ ball 0 1 ∧ F v ∈ ball 0 1 ∧
      a.d.c.map (powerCoordinates a.e v) = b.d.c.map (powerCoordinates b.e (F v))) :
    ∃ c : R.Phases b.d, ∀ᶠ v in 𝓝 z, a.base v = c.val * ∏ j, (F v).1 j := by
  have := R.finite_phases b.d
  refine analytic_choice (ι := R.Phases b.d) (g := a.base) (fun c v => c.val * ∏ j, (F v).1 j)
    (fun c => (analyticAt_product c.val (F z)).comp hF) (analyticAt_product a.b z) ?_
  filter_upwards [hm] with v hv
  exact point_phase R (a := a) (b := b) hv.1 hv.2.1 hv.2.2

variable [T2Space X] [CompletelyRegularSpace X]

/-- Equality in the separated space follows from equality of the
projected pairs as germs. At points of the central fibre equality of
the pairs at a single point would be insufficient. -/
theorem chart_eq_of_pair_eq (ha : a.d ∈ R.atlas) (hb : b.d ∈ R.atlas)
    (hF : AnalyticAt ℂ F z)
    (hm : ∀ᶠ v in 𝓝 z, v ∈ ball 0 1 ∧ F v ∈ ball 0 1 ∧ a.pair v = b.pair (F v)) :
    ∀ᶠ v in 𝓝 z, (R.chart a ha).map v = (R.chart b hb).map (F v) := by
  filter_upwards [hF.eventually_analyticAt, eventually_eventually_nhds.mpr hm] with v hv he
  have hu := he.self_of_nhds
  have : NeBot (𝓝[Branches.punctured a.d.c.p a.d.c.q] v) :=
    mem_closure_iff_nhdsWithin_neBot.mp (Branches.subset_closure_punctured hu.1)
  have hc := (R.chart a ha).continuous.continuousAt (isOpen_ball.mem_nhds hu.1)
  have hd := ((R.chart b hb).continuous.continuousAt
    (isOpen_ball.mem_nhds hu.2.1)).comp hv.continuousAt
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Branches.punctured a.d.c.p a.d.c.q] v)
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Branches.punctured a.d.c.p a.d.c.q)))
    (hd.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht ht'
  have hs := Branches.proj_lift (R.cover_mem (k := a) ha) ht.1
  have htgt := Branches.proj_lift (R.cover_mem (k := b) hb) ht'.2.1
  have hp := hs.trans (ht'.2.2.trans htgt.symm)
  have hmem : Branches.proj R.covers (Branches.lift (R.cover_mem (k := a) ha) t)
      ∈ puncturedChange π R.N := by
    rw [hs]
    exact a.pair_puncture ht
  exact Branches.proj_injOn R.covers hmem (show Branches.proj R.covers
    (Branches.lift (R.cover_mem (k := b) hb) (F t)) ∈ puncturedChange π R.N from hp ▸ hmem) hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] {n : ℕ}

/-- Holomorphic lift between prescribed points of any two power
charts above the same point of the separated space. -/
theorem exists_chart_lift (h : ∀ c ∈ R.atlas, AnalyticChart E n c)
    (ha : a.d ∈ R.atlas) (hb : b.d ∈ R.atlas) (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : (R.chart a ha).map z = (R.chart b hb).map w) :
    ∃ G : Ambient a.d.c.p a.d.c.q → Ambient b.d.c.p b.d.c.q,
      AnalyticAt ℂ G z ∧ G z = w ∧ ∀ᶠ v in 𝓝 z, v ∈ ball 0 1 ∧ G v ∈ ball 0 1 ∧
        (R.chart a ha).map v = (R.chart b hb).map (G v) := by
  have he' := (R.down_chart a ha hz).symm.trans ((congrArg R.down he).trans (R.down_chart b hb hw))
  obtain ⟨F, hF, hFw, hm⟩ := exists_power_lift (a := a) (b := b) h ha hb hz hw he'
  obtain ⟨c, hc⟩ := exists_phase R (a := a) (b := b) hF hm
  have hmap : ∀ᶠ v in 𝓝 z, (R.chart a ha).map v = R.phaseMap hb c (F v) := by
    refine chart_eq_of_pair_eq R (a := a) (b := R.phase hb c) ha hb hF ?_
    filter_upwards [hm, hc] with v hv hv'
    exact ⟨hv.1, hv.2.1, Prod.ext hv.2.2 hv'⟩
  have hw' : R.phaseMap hb c w = R.phaseMap hb ⟨b.b, b.pow_eq⟩ w :=
    (congrArg (R.phaseMap hb c) hFw.symm).trans (hmap.self_of_nhds.symm.trans he)
  obtain ⟨ζ, hζ, hwζ⟩ := (R.phaseMap_eq_iff hb hw hw).mp hw'
  refine ⟨rotate ζ ∘ F, (analyticAt_rotate ζ (F z)).comp hF,
    (congrArg (rotate ζ) hFw).trans hwζ, ?_⟩
  filter_upwards [hm, hmap] with v hv hv'
  exact ⟨hv.1, (rotate_mem_ball ζ).mpr hv.2.1, hv'.trans
    (R.phaseMap_rotate hb (b := c) (b' := ⟨b.b, b.pow_eq⟩) hζ hv.2.1)⟩

end UniformSkoda.Orbifold
