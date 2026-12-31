module

public import UniformSkoda.Reduction.Curve
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Tactic.TypeStar

/-!
# Complex charts for smooth affine curves

The affine coordinate ring is assumed smooth over the complex numbers,
with relative cotangent module of rank one at the marked point. Both
the principal neighbourhood with a standard smooth presentation and
the regular parameter are obtained from these hypotheses.
-/

public section

open KaehlerDifferential Filter
open scoped Topology

namespace UniformSkoda.Reduction.ComplexPoint

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The closed point of the prime spectrum corresponding to an
evaluation on complex points. -/
@[expose] def prime (p : ComplexPoint R) : PrimeSpectrum R :=
  ⟨RingHom.ker p.toRingHom, inferInstance⟩

theorem prime_restrict {S : Type*} [CommRing S] [Algebra ℂ S]
    [Algebra R S] [IsScalarTower ℂ R S] (q : ComplexPoint S) :
    (restrict R q).prime = PrimeSpectrum.comap (algebraMap R S) q.prime := by
  apply PrimeSpectrum.ext
  rfl

variable [Algebra.Smooth ℂ R]

/-- On a basic open where the algebra is standard smooth, the dimension
is the rank of the original cotangent module at any point in that open. -/
theorem standardSmooth_dimension (f : R) [Algebra.IsStandardSmooth ℂ (Localization.Away f)]
    (q : ComplexPoint (Localization.Away f)) :
    Algebra.IsStandardSmoothOfRelativeDimension
      (Module.rankAtStalk Ω[R⁄ℂ] (restrict R q).prime) ℂ (Localization.Away f) := by
  have : Nontrivial (Localization.Away f) := q.toRingHom.domain_nontrivial
  have hbc : IsBaseChange (Localization.Away f)
      (KaehlerDifferential.map ℂ ℂ R (Localization.Away f)) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) _ _).mp inferInstance
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth, prime_restrict,
    ← Module.rankAtStalk_isBaseChange hbc, Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_eq_rank _ _).symm

/-- The algebraic base may be shrunk to a standard smooth principal
open of dimension one around the missing point. -/
theorem exists_standard_curve (p : ComplexPoint R)
    (hd : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ f : R, p f ≠ 0 ∧
      Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Localization.Away f) := by
  obtain ⟨f, hf, hstd⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ (RingHom.ker p.toRingHom)
  obtain ⟨q, hq⟩ := exists_point_away f p hf
  have h := standardSmooth_dimension f q
  rw [hq, hd] at h
  exact ⟨f, hf, h⟩

/-- A complex coordinate on a smooth affine curve near its marked
point. The coordinate equals the regular function `r / f ^ n` on a
principal algebraic neighbourhood of the point. -/
theorem exists_smooth_curve_chart (p : ComplexPoint R)
    (hd : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ a : OpenPartialHomeomorph ℂ (ComplexPoint R), 0 ∈ a.source ∧ a 0 = p ∧
      (∀ z ∈ a.source, HolomorphicAt (a : ℂ → ComplexPoint R) z) ∧
      ∃ (f r : R) (n : ℕ), ∀ z ∈ a.source, a z f ≠ 0 ∧ a z r = z * a z f ^ n := by
  obtain ⟨f, hf, hstd⟩ := exists_standard_curve p hd
  obtain ⟨a, ha, hp, hh, r, n, hfr⟩ := exists_curve_chart_of_local p f hf
  exact ⟨a, ha, hp, hh, f, r, n, hfr⟩

/-- In fact the parameter itself can be taken in the original ring.
Multiplying by the unit `f ^ n` gives a function with nonzero derivative
at the centre, and we use its analytic inverse to change coordinates. -/
theorem exists_regular_parameter (p : ComplexPoint R)
    (hd : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ (s : R) (a : OpenPartialHomeomorph ℂ (ComplexPoint R)),
      0 ∈ a.source ∧ a 0 = p ∧ p s = 0 ∧
      (∀ z ∈ a.source, HolomorphicAt (a : ℂ → ComplexPoint R) z) ∧
      (∀ z ∈ a.source, a z s = z) ∧ ∀ q, a.symm q = q s := by
  obtain ⟨a, ha, hp, hh, f, s, n, hfs⟩ := exists_smooth_curve_chart p hd
  let u : ℂ → ℂ := fun z => a z f ^ n
  let v : ℂ → ℂ := fun z => z * u z
  have hu : AnalyticAt ℂ u 0 := (hh 0 ha f).fun_pow n
  have hv : AnalyticAt ℂ v 0 := analyticAt_id.fun_mul hu
  have he (z : ℂ) (hz : z ∈ a.source) : a z s = v z := (hfs z hz).2
  have hv0 : v 0 = 0 := zero_mul _
  have hs0 : p s = 0 := by rw [← hp, he 0 ha, hv0]
  have hdv : deriv v 0 ≠ 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).mul hu.differentiableAt.hasDerivAt
    have h' : deriv v 0 = 1 * u 0 + 0 * deriv u 0 := h.deriv
    rw [h', one_mul, zero_mul, add_zero]
    exact pow_ne_zero n (hfs 0 ha).1
  obtain ⟨e, he0, hev, hei⟩ := analytic_parameter hv hdv
  have he00 : e 0 = 0 := by rw [hev, hv0]
  have he0' : e.symm 0 = 0 := by simpa only [he00] using e.left_inv he0
  have het : (0 : ℂ) ∈ e.target := he00 ▸ e.map_source he0
  rw [hv0] at hei
  let b := a ∘ e.symm
  have hb0 : b 0 = p := by simp only [b, Function.comp_apply, he0', hp]
  let g := fun q : ComplexPoint R => q s
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [he0'] using hei.continuousAt.tendsto
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), HolomorphicAt b z ∧ ContinuousAt b z ∧ g (b z) = z := by
    filter_upwards [e.open_target.eventually_mem het, hei.eventually_analyticAt,
      ht.eventually (a.open_source.eventually_mem ha)] with z hz hzi hza
    have h : HolomorphicAt b z := fun r => (hh _ hza r).comp_of_eq hzi rfl
    refine ⟨h, h.continuousAt, ?_⟩
    change a (e.symm z) s = z
    rw [he _ hza, ← hev, e.right_inv hz]
  have hpt : p ∈ a.target := hp ▸ a.map_source ha
  have hpa : a.symm p = 0 := by rw [← hp, a.left_inv ha]
  have ht' : Tendsto a.symm (𝓝 p) (𝓝 0) := hpa ▸ (a.symm.continuousAt hpt).tendsto
  have hg : ∀ᶠ q in 𝓝 p, True ∧ ContinuousAt g q ∧ b (g q) = q := by
    filter_upwards [a.open_target.eventually_mem hpt,
      ht'.eventually (e.open_source.eventually_mem he0)] with q hq hqe
    refine ⟨trivial, (continuous_eval s).continuousAt, ?_⟩
    have heq : g q = e (a.symm q) := by
      rw [hev, ← he _ (a.map_target hq), a.right_inv hq]
    simp only [b, Function.comp_apply, heq, e.left_inv hqe, a.right_inv hq]
  obtain ⟨c, hc, hcb, hcg, hhol, -⟩ := chart_of_eventual_inverse hb0 hf hg
  refine ⟨s, c, hc, by rw [hcb, hb0], hs0, ?_, ?_, fun q => by rw [hcg]⟩
  · rw [hcb]
    exact hhol
  · intro z hz
    exact (congrFun hcg (c z)).symm.trans (c.left_inv hz)

end UniformSkoda.Reduction.ComplexPoint
