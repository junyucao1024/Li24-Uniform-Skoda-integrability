module

public import UniformSkoda.Forms.Canonical
public import UniformSkoda.Reduction.ProjectiveFamily

/-!
# Parametrizations of a projective family in ordinary affine coordinates

A holomorphic parametrization with a local holomorphic left inverse can
be tested on any affine patch containing the image point. The statement
below uses only the complex parameter and the projective coordinates.
It is insensitive to how a local parametrization is extended off its
neighbourhood of definition.
-/

public section

open Set Filter TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {p q d : ℕ}

/-- The original base coordinate replaces the normalized entry in the
affine coordinates. -/
@[expose] noncomputable def directAffine (i : Fin d) (x : ℂ × Point d) : Vec d :=
  Function.update (lift i x.2) i x.1

theorem directAffine_eq (i : Fin d) : directAffine i = (affine i : ℂ × Point d → Vec d) :=
  funext fun x => (affine_apply i x).symm

/-- A local holomorphic parametrization of the given projective family,
with a holomorphic left inverse in affine coordinates. -/
@[expose] def ProjectiveParam (f : Ambient p q → ℂ × Point d) (w : Ambient p q) : Prop :=
  ContinuousAt f w ∧ ∃ i : Fin d, (f w).2 ∈ patch i ∧
    AnalyticAt ℂ (directAffine i ∘ f) w ∧
    ∃ g : Vec d → Ambient p q, AnalyticAt ℂ g (directAffine i (f w)) ∧
      ∀ᶠ z in 𝓝 w, g (directAffine i (f z)) = z

theorem ProjectiveParam.congr {f g : Ambient p q → ℂ × Point d} {w : Ambient p q}
    (h : ProjectiveParam f w) (he : f =ᶠ[𝓝 w] g) : ProjectiveParam g w := by
  obtain ⟨hc, i, hi, ha, k, hk, hki⟩ := h
  refine ⟨hc.congr he, i, he.self_of_nhds ▸ hi, ha.congr (he.fun_comp _), k,
    he.self_of_nhds ▸ hk, ?_⟩
  filter_upwards [he, hki] with z hz hz'
  rw [← hz, hz']

theorem projectiveParam_congr {f g : Ambient p q → ℂ × Point d} {w : Ambient p q}
    (he : f =ᶠ[𝓝 w] g) : ProjectiveParam f w ↔ ProjectiveParam g w :=
  ⟨fun h => h.congr he, fun h => h.congr he.symm⟩

/-- Agreement of the coordinate definition with parametrizations in the
analytic ambient manifold over an open subset of the parameter line. -/
theorem projectiveParam_iff {U : Opens ℂ} {S : Set (bundle U d)}
    (f : Ambient p q → S) (w : Ambient p q) :
    ProjectiveParam (fun z => (f z).val.val) w ↔ ParametrizesAt (bundle U d) f w := by
  let F : Ambient p q → bundle U d := Subtype.val ∘ f
  let hne : Nonempty (Reduction.Projective.over U d) := ⟨F w⟩
  let e : Fin d → OpenPartialHomeomorph (bundle U d) (Vec d) :=
    fun i => (affine i).subtypeRestr hne
  have he (i : Fin d) : e i ∈ maximalAtlas 𝓘(ℂ, Vec d) ω (bundle U d) :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas
      (show affine i ∈ atlas (Vec d) (Total d) from ⟨i, rfl⟩) hne
  constructor
  · rintro ⟨hc, i, hi, ha, g, hg, hgf⟩
    have hc' : ContinuousAt F w := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hc
    have hi' : F w ∈ (e i).source := ⟨trivial, hi⟩
    have ha' : AnalyticAt ℂ (e i ∘ F) w := ha
    have hg' : AnalyticAt ℂ g (e i (F w)) := hg
    refine ⟨?_, g ∘ e i, hg'.contDiffAt.contMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas (he i) hi'), hgf⟩
    have hs := contMDiffAt_symm_of_mem_maximalAtlas (he i) ((e i).map_source hi')
    apply (hs.comp w ha'.contDiffAt.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hc'.eventually ((e i).open_source.eventually_mem hi')] with z hz
    exact ((e i).left_inv hz).symm
  · rintro ⟨hf, g, hg, hgf⟩
    obtain ⟨i, hi⟩ := Reduction.Projective.cover (point (F w))
    have hi' : F w ∈ (e i).source := ⟨trivial, hi⟩
    have hs := contMDiffAt_symm_of_mem_maximalAtlas (he i) ((e i).map_source hi')
    have h := (contMDiffAt_of_mem_maximalAtlas (he i) hi').comp w hf
    refine ⟨continuous_subtypeVal.continuousAt.comp hf.continuousAt,
      i, hi, h.contDiffAt.analyticAt, g ∘ (e i).symm,
      (hg.comp_of_eq hs ((e i).left_inv hi')).contDiffAt.analyticAt, ?_⟩
    filter_upwards [hf.continuousAt.eventually ((e i).open_source.eventually_mem hi'),
      hgf] with z hz hz'
    exact (congrArg g ((e i).left_inv hz)).trans hz'

end UniformSkoda.Paper
