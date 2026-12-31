module

public import UniformSkoda.Reduction.RamifiedFamilyRegular
public import UniformSkoda.Reduction.RamifiedFamilyHolomorphic

/-!
# Holomorphic changes of coordinates away from the crossings

When only one coordinate of a product chart vanishes, the power map
need not be locally invertible. The new base parameter recovers that
coordinate by division by the product of the remaining nonzero
coordinates. Thus an inverse chart at any point off the crossings
is holomorphic in the other charts, including across the central fibre.
-/

public section
noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace UniformSkoda.Reduction

variable {n p q : ℕ}

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Away from its zeros a continuous choice of a root of an analytic
function is analytic. -/
theorem analyticAt_of_power_ne_zero {f : V → ℂ} {x : V}
    (hc : ContinuousAt f x) (hn : f x ≠ 0) {m : ℕ} (hm : 0 < m)
    (ha : AnalyticAt ℂ (fun y => f y ^ m) x) : AnalyticAt ℂ f x := by
  obtain ⟨a, hsrc, he, hi⟩ := exists_power_branch hm hn
  apply (hi.comp_of_eq ha rfl).congr
  filter_upwards [hc.eventually (a.open_source.eventually_mem hsrc)] with y hy
  exact (congrArg a.symm (congrFun he _).symm).trans (a.left_inv hy)

private theorem analyticAt_prod_finset {ι : Type*} [DecidableEq ι] (f : ι → V → ℂ)
    (s : Finset ι) (x : V) (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := x))
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (h a (Finset.mem_insert_self _ _)).fun_mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The base and all powers together detect analyticity of continuous
maps to a chart wherever at most one coordinate vanishes. -/
theorem analyticAt_of_powerCoordinates_product {e : Option (Fin p) → ℕ}
    (he : ∀ i, 0 < e i) {b : ℂ} (hb : b ≠ 0)
    {f : V → Ambient p q} {x : V} (hc : ContinuousAt f x)
    (hn : ¬ ∃ i j, i ≠ j ∧ (f x).1 i = 0 ∧ (f x).1 j = 0)
    (hp : AnalyticAt ℂ (powerCoordinates e ∘ f) x)
    (ht : AnalyticAt ℂ (fun y => b * ∏ i, (f y).1 i) x) :
    AnalyticAt ℂ f x := by
  have hf (i) (hi : (f x).1 i ≠ 0) : AnalyticAt ℂ (fun y => (f y).1 i) x := by
    apply analyticAt_of_power_ne_zero ((continuous_apply i).continuousAt.comp hc.fst) hi (he i)
    exact (ComplexPoint.analyticAt_proj i _).comp_of_eq (analyticAt_fst.comp_of_eq hp rfl) rfl
  have hs := analyticAt_snd.comp_of_eq hp rfl
  refine AnalyticAt.prod (AnalyticAt.pi (f := fun i y => (f y).1 i) ?_) hs
  intro i
  by_cases hi : (f x).1 i = 0
  · let s := Finset.univ.erase i
    have hnz (j) (hj : j ∈ s) : (f x).1 j ≠ 0 :=
      fun hj' => hn ⟨j, i, (Finset.mem_erase.mp hj).1, hj', hi⟩
    let g : V → ℂ := fun y => b * ∏ j ∈ s, (f y).1 j
    have hg : AnalyticAt ℂ g x :=
      analyticAt_const.fun_mul (analyticAt_prod_finset (fun j y => (f y).1 j) s x
        (fun j hj => hf j (hnz j hj)))
    have hg0 : g x ≠ 0 := mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr hnz)
    apply (ht.fun_div hg hg0).congr
    filter_upwards [hg.continuousAt.eventually_ne hg0] with y hy
    rw [div_eq_iff hy, ← Finset.mul_prod_erase _ (fun j => (f y).1 j) (Finset.mem_univ i)]
    exact mul_left_comm _ _ _
  · exact hf i hi

end

namespace Modification.Uniformization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold ℂ E} {S : Set M} {t : M → ℂ}
    {B : Modification M S t n} (L : B.Uniformization)

/-- A local lift in a regular product chart is analytic if it is
continuous and its two projections are analytic. -/
theorem analyticAt_of_down_base (c : Chart L.R.Space) (hc : c ∈ L.model.atlas)
    {f : Ambient p q → Ambient c.p c.q} {x : Ambient p q}
    (hf : ContinuousAt f x) (hz : f x ∈ ball 0 1) (hn : c.map (f x) ∉ L.model.crossings)
    (hd : ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, Fin n → ℂ) ω (L.R.down ∘ c.map ∘ f) x)
    (ht : AnalyticAt ℂ (L.model.π ∘ c.map ∘ f) x) : AnalyticAt ℂ f x := by
  rw [L.model.crossing c hc _ hz] at hn
  have hball := hf.eventually (isOpen_ball.eventually_mem hz)
  have ht' : AnalyticAt ℂ (fun y => c.a * ∏ i, (f y).1 i) x := by
    apply ht.congr
    filter_upwards [hball] with y hy
    exact L.model.equation c hc _ hy
  rw [L.atlas_eq] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  change Ambient p q → Ambient a.d.c.p a.d.c.q at f
  refine analyticAt_of_powerCoordinates_product a.e_pos a.b_ne hf hn ?_ ht'
  have hp := mapsTo_powerCoordinates_ball (q := a.d.c.q) a.e_pos hz
  have hdown : ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, Fin n → ℂ) ω
      (a.d.c.map ∘ powerCoordinates a.e ∘ f) x := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hball] with y hy
    exact (L.R.down_chart a ha hy).symm
  obtain ⟨g, hg, hleft⟩ := (L.analytic _ ha).2.2 _ hp
  apply (hg.comp x hdown).contDiffAt.analyticAt.congr
  exact ((continuous_powerCoordinates a.e).continuousAt.comp hf).eventually hleft

/-- A genuine inverse chart exists off the crossings. -/
theorem exists_model_chart_inverse {c : Chart L.R.Space} (hc : c ∈ L.model.atlas)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) (hn : c.map z ∉ L.model.crossings) :
    ∃ a : OpenPartialHomeomorph (Ambient c.p c.q) L.R.Space,
      z ∈ a.source ∧ a.source ⊆ ball 0 1 ∧ (a : _ → _) = c.map :=
  L.R.model_chart_local_homeomorph L.atlas_eq hc hz hn

/-- Holomorphicity of every transition into a regular product chart,
including at a point of the central fibre with one zero coordinate. -/
theorem analyticAt_chart_transition {c c' : Chart L.R.Space}
    (hc : c ∈ L.model.atlas) (hc' : c' ∈ L.model.atlas)
    {a : OpenPartialHomeomorph (Ambient c'.p c'.q) L.R.Space}
    (ha : a.source ⊆ ball 0 1) (he : (a : _ → _) = c'.map)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) (hn : c.map z ∉ L.model.crossings)
    (hz' : c.map z ∈ a.target) : AnalyticAt ℂ (a.symm ∘ c.map) z := by
  have h := c.continuous.continuousAt (isOpen_ball.mem_nhds hz)
  have hmap : c'.map ∘ (a.symm ∘ c.map) =ᶠ[𝓝 z] c.map := by
    filter_upwards [h.eventually (a.open_target.eventually_mem hz')] with w hw
    rw [← he]
    exact a.right_inv hw
  have heq : c'.map ((a.symm ∘ c.map) z) = c.map z := hmap.self_of_nhds
  exact L.analyticAt_of_down_base c' hc' ((a.symm.continuousAt hz').comp h)
    (ha (a.map_target hz')) (heq.symm ▸ hn)
    ((L.contMDiffAt_down_chart c hc hz).congr_of_eventuallyEq (hmap.fun_comp _))
    ((L.analyticAt_base_chart c hc hz).congr (hmap.symm.fun_comp _))

end Modification.Uniformization

end UniformSkoda.Reduction
