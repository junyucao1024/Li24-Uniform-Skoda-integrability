module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Analytic coordinates for §3.2 of Li's uniform Skoda theorem

The finite map of smooth complex curves is locally a positive integral power
in suitable analytic parameters. We prove this for a nonconstant analytic
germ, then prove the same unit absorption in one coordinate of a
monomial-times-unit map in arbitrarily many variables.

The implicit function statement below is also used to pass from algebraic
étale presentations to analytic coordinates on the complex points.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace UniformSkoda.Reduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Solve a scalar holomorphic equation near a simple zero. Local uniqueness
is asserted on a neighbourhood of the *pair* of coordinates. -/
theorem holomorphic_implicit [CompleteSpace E] {F : E × ℂ → ℂ}
    {x : E} {y d : ℂ} (hF : AnalyticAt ℂ F (x, y))
    (he : F (x, y) = 0) (hd : HasDerivAt (fun z => F (x, z)) d y)
    (hne : d ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g x = y ∧
      (∀ᶠ z in 𝓝 x, F (z, g z) = 0) ∧
      ∀ᶠ p in 𝓝 (x, y), F p = 0 ↔ g p.1 = p.2 := by
  have ht := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have h1 : fderiv ℂ F (x, y) (0, 1) = d := ht.unique hd
  have hinv : (fderiv ℂ F (x, y) ∘L .inr ℂ E ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 d hne),
      ContinuousLinearMap.ext_ring ?_⟩
    simpa using h1.symm
  have hC : ContDiffAt ℂ ω F (x, y) := hF.contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hC.implicitFunction hω hinv, (hC.contDiffAt_implicitFunction hω hinv).analyticAt,
    hC.implicitFunction_apply_self hω hinv,
    by simpa only [he] using hC.eventually_apply_implicitFunction hω hinv,
    by simpa only [he] using hC.eventually_apply_eq_iff_implicitFunction hω hinv⟩

/-- A nonvanishing analytic germ has local analytic roots of every
positive integral degree. No choice of a global argument is required. -/
theorem analytic_root {u : E → ℂ} {x : E} (hu : AnalyticAt ℂ u x)
    (hu0 : u x ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, g y ^ m = u y := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (u x) hm
  have ha0 : a ≠ 0 := by
    intro e
    subst a
    rw [zero_pow hm.ne'] at ha
    exact hu0 ha.symm
  let f : ℂ → ℂ := fun z => z ^ m
  have hf : AnalyticAt ℂ f a := analyticAt_id.fun_pow _
  have hd : deriv f a ≠ 0 := by
    rw [show deriv f a = (m : ℂ) * a ^ (m - 1) from deriv_pow_field m]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ ha0)
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℂ g (f a) := hf.analyticAt_localInverse hd
  have hi : ∀ᶠ z in 𝓝 (f a), g z ^ m = z := hf.hasStrictDerivAt.eventually_right_inverse hd
  have ht : Tendsto u (𝓝 x) (𝓝 (f a)) := by
    rw [show f a = u x from ha]
    exact hu.continuousAt.tendsto
  refine ⟨g ∘ u, hg.comp_of_eq hu ha.symm, ?_, ht.eventually hi⟩
  intro he
  have hz : g (u x) ^ m = u x := (ht.eventually hi).self_of_nhds
  apply hu0
  exact hz.symm.trans (by rw [show g (u x) = 0 from he, zero_pow hm.ne'])

/-- A germ with nonzero derivative supplies a local analytic parameter and
a local analytic inverse. -/
theorem analytic_parameter {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hd : deriv f a ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧ (e : ℂ → ℂ) = f ∧
      AnalyticAt ℂ (e.symm : ℂ → ℂ) (f a) := by
  let i := ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 (deriv f a) hd)
  have ht : HasStrictFDerivAt f i.toContinuousLinearMap a := hf.hasStrictDerivAt
  let e := ht.toOpenPartialHomeomorph _
  have ha : a ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  exact ⟨e, ha, rfl, e.analyticAt_symm' ha hf ht.hasFDerivAt.fderiv⟩

/-- The local analytic normal form of a nonconstant base change at a
point over zero. The source parameter vanishes there and is invertible
on a neighbourhood. The exponent is determined before a fibre is chosen. -/
theorem ramification_normal_form {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hz : f a = 0) (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = 0) :
    ∃ (m : ℕ) (e : OpenPartialHomeomorph ℂ ℂ), 0 < m ∧
      a ∈ e.source ∧ e a = 0 ∧ AnalyticAt ℂ (e : ℂ → ℂ) a ∧
      AnalyticAt ℂ (e.symm : ℂ → ℂ) 0 ∧
      (∀ᶠ z in 𝓝 a, f z = e z ^ m) ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), f (e.symm s) = s ^ m := by
  obtain ⟨m, u, hu, hu0, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnc
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => by
    have ht := he.self_of_nhds
    simp [hm, hz, Ne.symm hu0] at ht
  obtain ⟨g, hg, hg0, hgm⟩ := analytic_root hu hu0 hm
  let v : ℂ → ℂ := fun z => (z - a) * g z
  have hv : AnalyticAt ℂ v a := (analyticAt_id.fun_sub analyticAt_const).fun_mul hg
  have hd : deriv v a ≠ 0 := by
    have ht := ((hasDerivAt_id a).sub_const a).mul hg.differentiableAt.hasDerivAt
    have he : deriv v a = (1 : ℂ) * g a + (a - a) * deriv g a := ht.deriv
    rwa [he, one_mul, sub_self, zero_mul, add_zero]
  obtain ⟨e, ha, hve, hi⟩ := analytic_parameter hv hd
  have hv0 : v a = 0 := by simp [v]
  have he0 : e a = 0 := by rw [hve, hv0]
  rw [hv0] at hi
  have hform : ∀ᶠ z in 𝓝 a, f z = e z ^ m := by
    filter_upwards [he, hgm] with z hz' hm'
    rw [hz', hve, show v z = _ from rfl, mul_pow, hm', smul_eq_mul]
  refine ⟨m, e, hm, ha, he0, hve.symm ▸ hv, hi, hform, ?_⟩
  have h0 : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source ha
  have hia : e.symm 0 = a := by rw [← he0, e.left_inv ha]
  have ht : Tendsto e.symm (𝓝 0) (𝓝 a) := hia ▸ hi.continuousAt.tendsto
  filter_upwards [ht.eventually hform, e.open_target.eventually_mem h0] with s hs hs'
  rw [hs, e.right_inv hs']

/-- Unit absorption for a normal crossings map in §3.2. Suppose the
distinguished local coordinate vanishes at the centre and has multiplicity
`m > 0`. Multiplication by a local `m`th root of the unit is invertible
analytically, keeps the remaining coordinates fixed and removes the unit.
The function `P` represents the remaining monomial. -/
theorem absorb_analytic_unit [CompleteSpace E] {x : E} {m : ℕ} (hm : 0 < m)
    {u : E × ℂ → ℂ} (hu : AnalyticAt ℂ u (x, 0)) (hu0 : u (x, 0) ≠ 0)
    {t : E × ℂ → ℂ} {P : E → ℂ}
    (ht : ∀ᶠ z in 𝓝 (x, (0 : ℂ)), t z = u z * z.2 ^ m * P z.1) :
    ∃ e : OpenPartialHomeomorph (E × ℂ) (E × ℂ),
      (x, 0) ∈ e.source ∧ e (x, 0) = (x, 0) ∧
      AnalyticAt ℂ (e : E × ℂ → E × ℂ) (x, 0) ∧
      AnalyticAt ℂ (e.symm : E × ℂ → E × ℂ) (x, 0) ∧
      (∀ᶠ z in 𝓝 (x, (0 : ℂ)), (e z).1 = z.1 ∧ ((e z).2 = 0 ↔ z.2 = 0)) ∧
      ∀ᶠ z in 𝓝 (x, (0 : ℂ)), t (e.symm z) = z.2 ^ m * P z.1 := by
  obtain ⟨g, hg, hg0, hgu⟩ := analytic_root hu hu0 hm
  let v : E × ℂ → E × ℂ := fun z => (z.1, g z * z.2)
  have hv : AnalyticAt ℂ v (x, 0) := analyticAt_fst.prod (hg.fun_mul analyticAt_snd)
  let i := (ContinuousLinearEquiv.refl ℂ E).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 (g (x, 0)) hg0))
  have hD : HasStrictFDerivAt v i.toContinuousLinearMap (x, 0) := by
    apply (hasStrictFDerivAt_fst.prodMk (hg.hasStrictFDerivAt.mul
      hasStrictFDerivAt_snd)).congr_fderiv
    refine ContinuousLinearMap.ext (fun z => Prod.ext ?_ ?_)
    · rfl
    · simp [i, mul_comm]
  let e := hD.toOpenPartialHomeomorph _
  have hx : (x, (0 : ℂ)) ∈ e.source := hD.mem_toOpenPartialHomeomorph_source
  have he : (e : E × ℂ → E × ℂ) = v := rfl
  have he0 : e (x, 0) = (x, 0) := by simp [he, v]
  have hi := e.analyticAt_symm' hx hv hD.hasFDerivAt.fderiv
  rw [he0] at hi
  refine ⟨e, hx, he0, hv, hi, ?_, ?_⟩
  · filter_upwards [hg.continuousAt.eventually_ne hg0] with z hz
    simp [he, v, hz]
  · have h0 : (x, (0 : ℂ)) ∈ e.target := he0 ▸ e.map_source hx
    have hi0 : e.symm (x, 0) = (x, 0) := by
      simpa only [he0] using e.left_inv hx
    have hT : Tendsto e.symm (𝓝 (x, 0)) (𝓝 (x, 0)) := by
      simpa only [hi0] using hi.continuousAt.tendsto
    have hform : ∀ᶠ z in 𝓝 (x, (0 : ℂ)), t z = (e z).2 ^ m * P (e z).1 := by
      filter_upwards [ht, hgu] with z hz hz'
      simp only [he, v, mul_pow, hz', hz]
    filter_upwards [hT.eventually hform, e.open_target.eventually_mem h0] with z hz hz'
    rw [hz, e.right_inv hz']

end UniformSkoda.Reduction
