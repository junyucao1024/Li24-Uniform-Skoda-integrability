module

public import UniformSkoda.LogDomain
import UniformSkoda.LogSimplex
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-!
# Logarithmic volume in the independent coordinates of Li (4)

For each independent divisorial coordinate write `zⱼ = exp (-ζⱼ)`.
The real Jacobian factor `‖zⱼ‖²` cancels the logarithmic density
`‖zⱼ‖⁻²`. The transverse coordinates carry their ordinary Euclidean volume.
We first use one half-open angular period to get injectivity. A null-face
argument then gives the same formula for the closed boxes used in the
covering. The integral identity includes arbitrary nonnegative extended
functions and retains the infinite values at poles.
-/

public section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Real

namespace UniformSkoda

variable {p q : ℕ}

/-- Projection from logarithmic and transverse coordinates to the ordinary
independent fibre coordinates. -/
@[expose] def polarProjection (ζ : LogSpace p q) : LogSpace p q :=
  (fun j => Complex.exp (-ζ.1 j), ζ.2)

/-- One closed angular period in each independent logarithmic coordinate. -/
@[expose] def angularBox (p q : ℕ) : Set (LogSpace p q) :=
  {ζ | ∀ j, |(ζ.1 j).im| ≤ π}

/-- The density of logarithmic volume with respect to Cartesian volume in
the independent coordinates. -/
@[expose] def polarDensity (z : LogSpace p q) : ℝ≥0∞ :=
  ∏ j, (ENNReal.ofReal ‖z.1 j‖ ^ 2)⁻¹

/-- The independent-coordinate image of the inner chart. The dependent
coordinate is controlled by the inequality for index `none`. -/
@[expose] def independentBox (p q : ℕ) (T : ℝ) : Set (LogSpace p q) :=
  {z | (∀ i, (p : ℝ) + 4 ≤ depth T (fun j => -Real.log ‖z.1 j‖) i) ∧
    (∀ j, z.1 j ≠ 0) ∧ ‖z.2‖ ≤ 1/4}

@[fun_prop] theorem continuous_polarProjection :
    Continuous (polarProjection (p := p) (q := q)) := by
  unfold polarProjection
  fun_prop

@[fun_prop] theorem measurable_polarDensity :
    Measurable (polarDensity (p := p) (q := q)) := by
  unfold polarDensity
  fun_prop

theorem measurableSet_independentBox (p q : ℕ) (T : ℝ) :
    MeasurableSet (independentBox p q T) := by
  rw [independentBox, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter ?_).inter ((MeasurableSet.iInter ?_).inter
    (measurableSet_le (by fun_prop) measurable_const))
  · intro i
    refine measurableSet_le measurable_const ?_
    cases i <;> simp only [depth] <;> fun_prop
  · intro j
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl

private def halfAngularBox (p q : ℕ) : Set (LogSpace p q) :=
  {ζ | ∀ j, (-ζ.1 j).im ∈ Ioc (-π) π}

private theorem measurableSet_halfAngularBox (p q : ℕ) :
    MeasurableSet (halfAngularBox p q) := by
  rw [halfAngularBox, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_Ioc.preimage (by fun_prop)

private theorem ae_independent {P : ℂ → Prop} (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z : LogSpace p q ∂volume, ∀ i, P (z.1 i) := by
  apply ae_all_iff.mpr
  intro i
  have hpi : ∀ᵐ y : Fin p → ℂ ∂volume, P (y i) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin p => (volume : Measure ℂ)) i).ae h
  exact Measure.quasiMeasurePreserving_fst.ae hpi

private theorem halfAngularBox_ae_eq (p q : ℕ) :
    halfAngularBox p q =ᵐ[volume] angularBox p q := by
  have hR : ∀ᵐ w : ℝ × ℝ ∂volume, w.2 ≠ π :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume π)
  have hC : ∀ᵐ z : ℂ ∂volume, z.im ≠ π :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hR
  filter_upwards [ae_independent (p := p) (q := q) hC] with ζ hζ
  change (∀ j, (-ζ.1 j).im ∈ Ioc (-π) π) ↔ ∀ j, |(ζ.1 j).im| ≤ π
  apply forall_congr'
  intro j
  rw [Complex.neg_im, mem_Ioc, abs_le]
  constructor
  · intro h; constructor <;> linarith [h.1, h.2]
  · intro h; exact ⟨by linarith [lt_of_le_of_ne h.2 (hζ j)], by linarith [h.1]⟩

private theorem injOn_polarProjection (p q : ℕ) :
    InjOn polarProjection (halfAngularBox p q) := by
  intro x hx y hy h
  apply Prod.ext
  · funext i
    apply neg_injective
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (hx i).1 (hx i).2 (hy i).1 (hy i).2
      (congrFun (congrArg Prod.fst h) i)
  · exact (congrArg Prod.snd h : (polarProjection x).2 = (polarProjection y).2)

private theorem image_halfAngularBox_ae_eq_univ (p q : ℕ) :
    polarProjection '' halfAngularBox p q =ᵐ[volume] univ := by
  filter_upwards [ae_independent (p := p) (q := q) (Measure.ae_ne volume (0 : ℂ))] with z hz
  refine iff_of_true ?_ (mem_univ z)
  refine ⟨(fun i => -Complex.log (z.1 i), z.2), ?_, ?_⟩
  · intro i
    simp only [neg_neg, Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  · ext1
    · funext i
      simp [polarProjection, Complex.exp_log (hz i)]
    · rfl

private def expBlock (x : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (-Complex.exp (-x))).restrictScalars ℝ

private theorem hasFDerivAt_expBlock (x : ℂ) :
    HasFDerivAt (fun y => Complex.exp (-y)) (expBlock x) x := by
  have h : HasDerivAt (fun y : ℂ => Complex.exp (-y)) (-Complex.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.cexp
  exact h.hasFDerivAt.restrictScalars ℝ

private theorem det_expBlock (x : ℂ) : (expBlock x).det = ‖Complex.exp (-x)‖ ^ 2 := by
  simp [expBlock, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

open ContinuousLinearMap in
private def expBlocks (x : Fin p → ℂ) : (Fin p → ℂ) →L[ℝ] (Fin p → ℂ) :=
  pi fun i => (expBlock (x i)).comp (proj i)

private theorem hasFDerivAt_expBlocks (x : Fin p → ℂ) :
    HasFDerivAt (fun y i => Complex.exp (-y i)) (expBlocks x) x := by
  rw [expBlocks, hasFDerivAt_pi]
  exact fun i => (hasFDerivAt_expBlock _).comp _ (hasFDerivAt_apply i _)

private def polarDeriv (ζ : LogSpace p q) : LogSpace p q →L[ℝ] LogSpace p q :=
  (expBlocks ζ.1).prodMap (.id ℝ _)

private theorem hasFDerivAt_polarProjection (ζ : LogSpace p q) :
    HasFDerivAt polarProjection (polarDeriv ζ) ζ :=
  (hasFDerivAt_expBlocks ζ.1).prodMap ζ (hasFDerivAt_id _)

private theorem det_polarDeriv (ζ : LogSpace p q) :
    (polarDeriv ζ).det = ∏ i, ‖(polarProjection ζ).1 i‖ ^ 2 := by
  have h : (polarDeriv ζ).det = (expBlocks ζ.1).det * LinearMap.det
      (LinearMap.id : (Fin q → ℂ) →ₗ[ℝ] (Fin q → ℂ)) :=
    LinearMap.det_prodMap (expBlocks ζ.1).toLinearMap LinearMap.id
  rw [h, LinearMap.det_id, mul_one, expBlocks, ContinuousLinearMap.det_pi]
  exact Finset.prod_congr rfl fun i _ => det_expBlock _

private theorem jacobian_cancel (ζ : LogSpace p q) :
    ENNReal.ofReal |(polarDeriv ζ).det| * polarDensity (polarProjection ζ) = 1 := by
  rw [det_polarDeriv, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _), polarDensity,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  have hp : 0 < ENNReal.ofReal ‖(polarProjection ζ).1 i‖ :=
    ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (Complex.exp_ne_zero _))
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ hp.ne') (by finiteness)

/-- Change of variables on one full angular box, including both faces.
The density is infinite at zero, a Cartesian null set. -/
theorem lintegral_polarProjection (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ ζ in angularBox p q, f (polarProjection ζ)) = ∫⁻ z, polarDensity z * f z := by
  let := logSpace_haar p q
  rw [← setLIntegral_congr (halfAngularBox_ae_eq p q),
    ← setLIntegral_univ (fun z => polarDensity z * f z),
    ← setLIntegral_congr (image_halfAngularBox_ae_eq_univ p q),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_halfAngularBox p q)
      (fun x _ => (hasFDerivAt_polarProjection x).hasFDerivWithinAt) (injOn_polarProjection p q)]
  simp_rw [← mul_assoc, jacobian_cancel, one_mul]

private theorem map_eq_density_of_lintegral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {F : X → Y} (hF : Measurable F) {ρ : Y → ℝ≥0∞}
    (h : ∀ f : Y → ℝ≥0∞, (∫⁻ x, f (F x) ∂μ) = ∫⁻ y, ρ y * f y ∂ν) :
    μ.map F = ν.withDensity ρ := by
  ext s hs
  rw [withDensity_apply ρ hs, ← lintegral_indicator hs]
  have hi : (s.indicator ρ) = fun y => ρ y * s.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    ext y
    by_cases hy : y ∈ s <;> simp [hy]
  rw [hi, ← h (s.indicator (fun _ => 1)), ← lintegral_map (measurable_const.indicator hs) hF,
    lintegral_indicator hs, setLIntegral_const, one_mul]

/-- Logarithmic volume is precisely the pushforward of Cartesian volume
on one closed angular period. -/
theorem map_angularBox (p q : ℕ) :
    (volume.restrict (angularBox p q)).map polarProjection = volume.withDensity polarDensity :=
  map_eq_density_of_lintegral continuous_polarProjection.measurable lintegral_polarProjection

theorem preimage_independentBox_inter_angularBox (p q : ℕ) (T : ℝ) :
    polarProjection ⁻¹' independentBox p q T ∩ angularBox p q = innerBox p q T := by
  ext ζ
  simp only [mem_inter_iff, mem_preimage, independentBox, polarProjection, angularBox, innerBox,
    mem_ofPred_eq, Complex.norm_exp, Real.log_exp, Complex.neg_re, neg_neg]
  constructor
  · rintro ⟨⟨hd, _, hw⟩, ha⟩
    exact ⟨hd, ha, hw⟩
  · rintro ⟨hd, ha, hw⟩
    exact ⟨⟨hd, fun _ => Complex.exp_ne_zero _, hw⟩, ha⟩

/-- Restricting the change of variables by any measurable condition on
the Cartesian fibre coordinates preserves the equality for every integrand. -/
theorem lintegral_polarProjection_restrict {s : Set (LogSpace p q)}
    (hs : MeasurableSet s) (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ ζ in polarProjection ⁻¹' s ∩ angularBox p q, f (polarProjection ζ)) =
      ∫⁻ z in s, polarDensity z * f z := by
  rw [← setLIntegral_indicator (hs.preimage continuous_polarProjection.measurable),
    ← lintegral_indicator hs]
  have h₁ : (polarProjection ⁻¹' s).indicator (fun ζ => f (polarProjection ζ)) =
      fun ζ => s.indicator f (polarProjection ζ) := by
    ext ζ
    by_cases hz : polarProjection ζ ∈ s <;> simp [hz]
  rw [h₁, lintegral_polarProjection (s.indicator f)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ s <;> simp [hz]

/-- The exact change of variables on the inner chart, with no regularity
or finiteness assumptions on the nonnegative integrand. -/
theorem lintegral_polarProjection_innerBox (T : ℝ) (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ ζ in innerBox p q T, f (polarProjection ζ)) =
      ∫⁻ z in independentBox p q T, polarDensity z * f z := by
  rw [← preimage_independentBox_inter_angularBox, lintegral_polarProjection_restrict
    (measurableSet_independentBox p q T)]

/-- Pushforward equation for the locally restricted logarithmic volume. -/
theorem map_innerBox (p q : ℕ) (T : ℝ) :
    (volume.restrict (innerBox p q T)).map polarProjection =
      (volume.restrict (independentBox p q T)).withDensity polarDensity :=
  map_eq_density_of_lintegral continuous_polarProjection.measurable
    (lintegral_polarProjection_innerBox T)

end UniformSkoda
