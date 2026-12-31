module

public import UniformSkoda.Reduction.RamifiedFamilyParam

/-!
# Compatible complex charts on the punctured uniformization

The local sheets of the power map transport holomorphic charts from the
smooth modification. In these coordinates the map to the original
projective family and the homeomorphism with its base change are
holomorphic and have local holomorphic inverses in affine coordinates.
No assertion of smoothness at a central quotient singularity is needed.
-/

public section
noncomputable section

open Set Filter Topology IsManifold
open scoped Manifold ContDiff
open UniformSkoda.Paper

namespace UniformSkoda.Reduction

open Projective

variable {n d k p q : ℕ}

namespace Modification.Uniformization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold ℂ E} {S : Set M} {t : M → ℂ}
    {B : Modification M S t (n + 1)} (L : B.Uniformization)

/-- The part where the new parameter is nonzero. -/
abbrev Punctured := {x // L.model.π x ≠ 0}

/-- A full-dimensional parametrization projected to the smooth
modification. -/
@[expose] def IsPuncturedChart (e : OpenPartialHomeomorph L.Punctured (Ambient 0 n)) : Prop :=
  ∀ z ∈ e.target,
    ContMDiffAt 𝓘(ℂ, Ambient 0 n) 𝓘(ℂ, Vec (n + 1)) ω
      (fun w => L.R.down (e.symm w).val) z ∧
    HasAnalyticLeftInverseAt (Ambient 0 n) (Vec (n + 1))
      (fun w => L.R.down (e.symm w).val) z

/-- Every point of the punctured family admits such a chart. -/
theorem exists_punctured_chart (ht : Continuous t) (x : L.Punctured) :
    ∃ e : OpenPartialHomeomorph L.Punctured (Ambient 0 n), x ∈ e.source ∧ L.IsPuncturedChart e := by
  obtain ⟨D, hx, hD⟩ :=
    exists_punctured_down_chart L.R (B.continuous_π ht) L.base_eq x
  let c := chartAt (Vec (n + 1)) (D x)
  have hc : c ∈ maximalAtlas 𝓘(ℂ, Vec (n + 1)) ω B.X := chart_mem_maximalAtlas _
  let u : Ambient 0 n ≃L[ℂ] Vec (n + 1) :=
    (ambientBasis (p := 0) (q := n) (d := n + 1) (by simp)).equivFun.toContinuousLinearEquiv
  let a := c.trans u.symm.toHomeomorph.toOpenPartialHomeomorph
  let e := D.trans a
  have he : x ∈ e.source := ⟨hx, mem_chart_source _ _, trivial⟩
  have he' (z : Ambient 0 n) (hz : z ∈ e.target) :
      L.R.down (e.symm z).val = c.symm (u z) := by
    rw [← hD]
    exact D.right_inv hz.2
  refine ⟨e, he, ?_⟩
  intro z hz
  have hu : u z ∈ c.target := hz.1.2
  have hdown : ContMDiffAt 𝓘(ℂ, Ambient 0 n) 𝓘(ℂ, Vec (n + 1)) ω
      (fun w => L.R.down (e.symm w).val) z := by
    apply ((contMDiffAt_symm_of_mem_maximalAtlas hc hu).comp z
      u.contDiff.contDiffAt.contMDiffAt).congr_of_eventuallyEq
    exact eventuallyEq_of_mem (e.open_target.mem_nhds hz) he'
  refine ⟨hdown, u.symm ∘ c, ?_, ?_⟩
  · dsimp only
    rw [he' z hz]
    exact u.symm.contDiff.contDiffAt.contMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas hc (c.map_target hu))
  · filter_upwards [e.open_target.eventually_mem hz] with w hw
    rw [Function.comp_apply, he' w hw, c.right_inv (show u w ∈ c.target from hw.1.2), u.symm_apply_apply]

/-- Transition maps are analytic on overlaps, including for charts
chosen on different local sheets of the power map. -/
theorem IsPuncturedChart.transition {L : B.Uniformization}
    {e e' : OpenPartialHomeomorph L.Punctured (Ambient 0 n)}
    (he : L.IsPuncturedChart e) (he' : L.IsPuncturedChart e')
    {z : Ambient 0 n} (hz : z ∈ e.target) (hz' : e.symm z ∈ e'.source) :
    AnalyticAt ℂ (e' ∘ e.symm) z := by
  obtain ⟨h, -⟩ := he z hz
  obtain ⟨_, g, hg, hgf⟩ := he' _ (e'.map_source hz')
  have heq : L.R.down (e.symm z).val =
      L.R.down (e'.symm (e' (e.symm z))).val := by rw [e'.left_inv hz']
  have hc := (e'.continuousAt hz').comp (e.symm.continuousAt hz)
  apply (hg.comp_of_eq h heq).contDiffAt.analyticAt.congr
  filter_upwards [hc.eventually hgf,
    (e.symm.continuousAt hz).eventually (e'.open_source.eventually_mem hz')] with w hw hw'
  simp only [Function.comp_apply, e'.left_inv hw'] at hw
  exact hw

end Modification.Uniformization

namespace Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    (F : AlgebraicFamily s d k) (A : CurveChart s)
    {B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1)}
    (L : B.Uniformization)

/-- A holomorphic immersion into the modification at a point over the
puncture gives a holomorphic immersion into each of the two projective
families, with local holomorphic inverses on ambient neighbourhoods. -/
theorem projectiveParam_of_down (f : Ambient p q → L.R.Space) (z : Ambient p q)
    (hc : ContinuousAt (L.model.π ∘ f) z) (hn : L.model.π (f z) ≠ 0)
    (ha : ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, Vec (n + 1)) ω (L.R.down ∘ f) z)
    (hi : HasAnalyticLeftInverseAt (Ambient p q) (Vec (n + 1)) (L.R.down ∘ f) z) :
    ProjectiveParam (fun w => (L.map (f w)).val.val) z ∧
    ProjectiveParam (fun w => (L.model.π (f w), point (L.map (f w)).val)) z := by
  have he := L.equation (contMDiff_parameter A.U d).continuous
  have hn' : parameter (B.f ((L.R.down ∘ f) z)).val ≠ 0 := by
    change parameter (L.map (f z)).val ≠ 0
    rw [he]
    exact pow_ne_zero _ hn
  have h : ParametrizesAt (bundle A.U d) (L.map ∘ f) z :=
    ⟨(B.analytic _).comp z ha, (B.inverse _ hn').comp hi ha.continuousAt⟩
  have hp := (projectiveParam_iff (L.map ∘ f) z).mpr h
  refine ⟨hp, (projectiveParam_power_iff L.R.pos hn hc).mp ?_⟩
  apply hp.congr
  exact Eventually.of_forall fun w => Prod.ext (he (f w)) rfl

/-- The homeomorphism of punctured families and the original projection
are analytic in each chart, in the ordinary affine coordinates of the
projective embedding. -/
theorem projectiveParam_puncturedHomeomorph
    {e : OpenPartialHomeomorph L.Punctured (Ambient 0 n)} (he : L.IsPuncturedChart e)
    {z : Ambient 0 n} (hz : z ∈ e.target) :
    ProjectiveParam (fun w => (L.map (e.symm w).val).val.val) z ∧
    ProjectiveParam (fun w => (F.puncturedHomeomorph A L (e.symm w)).val) z := by
  have hc := L.model.continuous.continuousAt.comp
    (continuous_subtypeVal.continuousAt.comp (e.symm.continuousAt hz))
  have h := F.projectiveParam_of_down A L (fun w => (e.symm w).val) z hc
    (e.symm z).property (he z hz).1 (he z hz).2
  exact ⟨h.1, h.2.congr (Eventually.of_forall fun w =>
    (F.puncturedHomeomorph_apply A L (e.symm w)).symm)⟩

/-- Local analytic charts with the two projections at every point,
over the whole punctured parameter domain. -/
theorem exists_holomorphic_punctured_chart (x : L.Punctured) :
    ∃ e : OpenPartialHomeomorph L.Punctured (Ambient 0 n),
      x ∈ e.source ∧ L.IsPuncturedChart e ∧ ∀ z ∈ e.target,
        ProjectiveParam (fun w => (L.map (e.symm w).val).val.val) z ∧
        ProjectiveParam (fun w => (F.puncturedHomeomorph A L (e.symm w)).val) z := by
  obtain ⟨e, hx, he⟩ := L.exists_punctured_chart (contMDiff_parameter A.U d).continuous x
  exact ⟨e, hx, he, fun _ hz => F.projectiveParam_puncturedHomeomorph A L he hz⟩

end Projective.AlgebraicFamily

end UniformSkoda.Reduction
