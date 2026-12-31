module

public import UniformSkoda.Polar
public import UniformSkoda.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cartesian and logarithmic expressions for Li (4)

The coefficient in the local equation `t = c z₀ … zₚ` is accounted for by
using `s = t / c`. No integrality, positivity or normalization of the real
orders is needed for this change of variables. The factor depending only on
the base parameter can be applied to either side.
-/

public section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace UniformSkoda

variable {p q : ℕ}

/-- Recover the full ambient point of the chart from the independent
coordinates, for the local equation `z₀ … zₚ = s`. -/
@[expose] def cartesianFibre (s : ℂ) (z : LogSpace p q) : Ambient p q :=
  (fun i => match i with
    | none => s / ∏ j, z.1 j
    | some j => z.1 j, z.2)

theorem cartesianFibre_polarProjection (s : ℂ) (ζ : LogSpace p q) :
    cartesianFibre s (polarProjection ζ) = logParam s ζ := by
  ext1
  · funext i
    cases i with
    | some j => rfl
    | none =>
      change s / (∏ j, Complex.exp (-ζ.1 j)) = s * Complex.exp (∑ j, ζ.1 j)
      rw [← Complex.exp_sum, Finset.sum_neg_distrib, Complex.exp_neg, div_inv_eq_mul]
  · rfl

/-- A principal representative preserves all the coordinates of the
point in the fibre, including the dependent coordinate. -/
theorem exists_angular_representative (ζ : LogSpace p q) :
    ∃ w, radial w = radial ζ ∧ w.2 = ζ.2 ∧ (∀ j, |(w.1 j).im| ≤ Real.pi) ∧
      ∀ s, logParam s w = logParam s ζ := by
  let w : LogSpace p q := (fun j => -Complex.log (Complex.exp (-ζ.1 j)), ζ.2)
  refine ⟨w, ?_, rfl, ?_, ?_⟩
  · funext j
    simp [w, radial, Complex.log_re, Complex.norm_exp]
  · intro j
    simp only [w, Complex.neg_im, abs_neg, Complex.log_im]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  · have h : polarProjection w = polarProjection ζ := by
      ext1
      · funext j
        simp [w, polarProjection, Complex.exp_log (Complex.exp_ne_zero _)]
      · rfl
    intro s
    rw [← cartesianFibre_polarProjection, ← cartesianFibre_polarProjection, h]

theorem prod_cartesianFibre (s : ℂ) {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0) :
    (∏ i, (cartesianFibre s z).1 i) = s := by
  rw [Fintype.prod_option]
  exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr (fun j _ => hz j))

/-- A Cartesian spelling of the local monomial factor `∏ᵢ |zᵢ|^(2aᵢ)`. -/
@[expose] def independentWeight (s : ℂ) (a : Option (Fin p) → ℝ)
    (z : LogSpace p q) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, ‖(cartesianFibre s z).1 i‖ ^ (2 * a i))

theorem cartesianFibre_ne_zero {s : ℂ} (hs : s ≠ 0) {z : LogSpace p q}
    (hz : ∀ j, z.1 j ≠ 0) (i : Option (Fin p)) : (cartesianFibre s z).1 i ≠ 0 := by
  cases i with
  | none => exact div_ne_zero hs (Finset.prod_ne_zero_iff.mpr (fun j _ => hz j))
  | some j => exact hz j

/-- The dependent depth is the remaining sum of logarithms. -/
theorem neg_log_norm_cartesianFibre {s : ℂ} (hs : s ≠ 0) {z : LogSpace p q}
    (hz : ∀ j, z.1 j ≠ 0) (i : Option (Fin p)) :
    -Real.log ‖(cartesianFibre s z).1 i‖ =
      depth (-Real.log ‖s‖) (fun j => -Real.log ‖z.1 j‖) i := by
  cases i with
  | some j => rfl
  | none =>
    have hn (j : Fin p) (_ : j ∈ Finset.univ) := norm_ne_zero_iff.mpr (hz j)
    simp only [cartesianFibre, depth, norm_div, norm_prod,
      Real.log_div (norm_ne_zero_iff.mpr hs) (Finset.prod_ne_zero_iff.mpr hn),
      Real.log_prod hn, Finset.sum_neg_distrib]
    ring

/-- In logarithmic variables the original monomial is precisely the
exponential of the negative weighted depth sum, including index `none`. -/
theorem independentWeight_polarProjection {s : ℂ} (hs : s ≠ 0)
    (a : Option (Fin p) → ℝ) (ζ : LogSpace p q) :
    independentWeight s a (polarProjection ζ) = logWeight (-Real.log ‖s‖) a ζ := by
  have hz (j : Fin p) : (polarProjection ζ).1 j ≠ 0 := Complex.exp_ne_zero _
  have hrad : (fun j => -Real.log ‖(polarProjection ζ).1 j‖) = radial ζ := by
    funext j
    simp [polarProjection, Complex.norm_exp, radial]
  unfold independentWeight logWeight
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  have hdepth := neg_log_norm_cartesianFibre hs hz i
  rw [hrad] at hdepth
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr (cartesianFibre_ne_zero hs hz i)), ← hdepth]
  congr 1
  ring

/-- Equality of the weighted nonnegative integrals in Li (4).
It holds for every integrand, in particular the extended exponential of a
potential with arbitrary negative-infinite poles. -/
theorem lintegral_weighted_innerBox {s : ℂ} (hs : s ≠ 0) (a : Option (Fin p) → ℝ)
    (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ ζ in innerBox p q (-Real.log ‖s‖),
      logWeight (-Real.log ‖s‖) a ζ * f (polarProjection ζ)) =
    ∫⁻ z in independentBox p q (-Real.log ‖s‖), independentWeight s a z * polarDensity z * f z := by
  simp_rw [← independentWeight_polarProjection hs]
  rw [lintegral_polarProjection_innerBox _ (fun z => independentWeight s a z * f z)]
  exact lintegral_congr fun _ => by ac_rfl

/-- The two weighted measures in (4) agree under the projection. A
fibrewise scalar multiple, for instance `C / |log |t||^m`, is unchanged. -/
theorem map_weighted_innerBox (q : ℕ) {s : ℂ} (hs : s ≠ 0) (a : Option (Fin p) → ℝ) :
    ((volume.restrict (innerBox p q (-Real.log ‖s‖))).withDensity
      (logWeight (-Real.log ‖s‖) a)).map polarProjection =
    (volume.restrict (independentBox p q (-Real.log ‖s‖))).withDensity
      (fun z => independentWeight s a z * polarDensity z) := by
  ext A hA
  rw [Measure.map_apply continuous_polarProjection.measurable hA,
    withDensity_apply _ (hA.preimage continuous_polarProjection.measurable), withDensity_apply _ hA,
    ← lintegral_indicator (hA.preimage continuous_polarProjection.measurable),
    ← lintegral_indicator hA]
  have h := lintegral_weighted_innerBox hs a (A.indicator (fun _ => 1))
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro ζ
    by_cases hζ : polarProjection ζ ∈ A <;> simp [hζ]
  · apply lintegral_congr
    intro z
    by_cases hz : z ∈ A <;> simp [hz]

/-- Cartesian version of the integral in (4) for an ambient integrand. -/
theorem lintegral_logParam_innerBox {s : ℂ} (hs : s ≠ 0) (a : Option (Fin p) → ℝ)
    (f : Ambient p q → ℝ≥0∞) :
    (∫⁻ ζ in innerBox p q (logLength s),
      logWeight (logLength s) a ζ * f (logParam s ζ)) =
    ∫⁻ z in independentBox p q (logLength s),
      independentWeight s a z * polarDensity z * f (cartesianFibre s z) := by
  simpa only [cartesianFibre_polarProjection, logLength] using
    lintegral_weighted_innerBox hs a (fun z => f (cartesianFibre s z))

variable {X : Type*} [TopologicalSpace X]

namespace Chart
variable (c : Chart X)

theorem lift_angular (t : ℂ) (u : X → EReal) (z : LogSpace c.p c.q) :
    ∃ w, radial w = radial z ∧ w.2 = z.2 ∧ (∀ j, |(w.1 j).im| ≤ Real.pi) ∧
      u (c.lift t w) = u (c.lift t z) := by
  obtain ⟨w, hr, hw, hθ, he⟩ := exists_angular_representative z
  exact ⟨w, hr, hw, hθ, congrArg (u ∘ c.map) (he (t / c.a))⟩

/-- The independent domain is exactly the part of the monomial fibre in
the core, with the independent divisorial coordinates nonzero. -/
theorem independentBox_eq {t : ℂ} (ht : t ≠ 0) :
    independentBox c.p c.q (c.length t) =
      {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre (t / c.a) z ∈ c.coreDomain} := by
  ext z
  have hs := div_ne_zero ht c.a_ne
  by_cases hz : ∀ j, z.1 j ≠ 0
  · have he (i : Option (Fin c.p)) :
        (c.p : ℝ) + 4 ≤ depth (c.length t) (fun j => -Real.log ‖z.1 j‖) i ↔
        ‖(cartesianFibre (t / c.a) z).1 i‖ ≤ Real.exp (-(c.p + 4 : ℝ)) := by
      rw [length, logLength, ← neg_log_norm_cartesianFibre hs hz,
        ← Real.log_le_iff_le_exp (norm_pos_iff.mpr (cartesianFibre_ne_zero hs hz i))]
      constructor <;> intro h <;> linarith
    simp only [independentBox, coreDomain, Set.mem_ofPred_eq, he]
    exact and_left_comm
  · simp [independentBox, hz]

theorem lintegral_lift_innerBox {t : ℂ} (ht : t ≠ 0) (a : Option (Fin c.p) → ℝ)
    (f : X → ℝ≥0∞) :
    (∫⁻ ζ in innerBox c.p c.q (c.length t),
      logWeight (c.length t) a ζ * f (c.lift t ζ)) =
    ∫⁻ z in independentBox c.p c.q (c.length t),
      independentWeight (t / c.a) a z * polarDensity z * f (c.map (cartesianFibre (t / c.a) z)) :=
  lintegral_logParam_innerBox (div_ne_zero ht c.a_ne) a (f ∘ c.map)

end Chart

/-- Equivalence of the chart hypothesis with Li (4) in ordinary
independent coordinates. All constants and the base normalization are
preserved. No injectivity of the parametrization of the total space is used. -/
theorem Model.classUpper_iff_cartesian (M : Model X) [MeasurableSpace X]
    (μ : ℂ → Measure X) (m : ℕ) (a : (c : Chart X) → Option (Fin c.p) → ℝ) :
    M.ClassUpper μ m a ↔
      ∀ c ∈ M.atlas, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        ∀ f : X → ℝ≥0∞, Measurable f →
          (∫⁻ x in M.fibre t ∩ c.core, f x ∂μ t) ≤
            ENNReal.ofReal (C / logLength t ^ m) *
              ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre (t / c.a) z ∈ c.coreDomain},
                independentWeight (t / c.a) (a c) z * polarDensity z *
                  f (c.map (cartesianFibre (t / c.a) z)) := by
  refine forall_congr' fun c => forall_congr' fun _ => exists_congr fun C =>
    and_congr_right fun _ => eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  rw [c.lintegral_lift_innerBox ht, c.independentBox_eq ht]

end UniformSkoda
