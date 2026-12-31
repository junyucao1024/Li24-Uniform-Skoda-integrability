module

public import UniformSkoda.Paper.Density

/-!
# A change of the base function in graph coordinates

Li §§1, 3.2. On any measurable target, replacing the base function by
a local analytic reparametrization multiplies the vertical derivative
by the parameter derivative. Hence the relative measure acquires the
inverse norm squared. Only one sheet over the specified value may meet
the tested chart.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {Y : Type*} {a b : ℕ} {f : Ambient a b → Y} {r : Y → ℂ}
    {ρ : ℂ → ℂ} {w : Ambient a b} {t : ℂ}

/-- Chain rule for the vertical derivative, without a choice of target coordinates. -/
theorem basePartial_comp_parameter (hr : DifferentiableAt ℂ (r ∘ f) w)
    (hρ : DifferentiableAt ℂ ρ (r (f w))) :
    basePartial (ρ ∘ r) f w = deriv ρ (r (f w)) * basePartial r f w := by
  let L (z : ℂ) : Ambient a b := (Function.update w.1 none z, w.2)
  have hL : L (w.1 none) = w := Prod.ext (Function.update_eq_self _ _) rfl
  have hd : DifferentiableAt ℂ L (w.1 none) := by
    unfold L
    exact (differentiableAt_pi.mpr fun i => by cases i <;> simp).prodMk
      (differentiableAt_const _)
  let u := (r ∘ f) ∘ L
  have hu : u (w.1 none) = r (f w) := by simp [u, hL]
  have hd' : DifferentiableAt ℂ u (w.1 none) :=
    DifferentiableAt.comp (f := L) (g := r ∘ f) _ (by rw [hL]; exact hr) hd
  change deriv (ρ ∘ u) (w.1 none) = deriv ρ (r (f w)) * deriv u (w.1 none)
  rw [deriv_comp _ (hu ▸ hρ : DifferentiableAt ℂ ρ (u (w.1 none))) hd', hu]

variable [MeasurableSpace Y] {ν : Measure Y} {V : Set (Ambient a b)}
    {c : Ambient a b → ℂ}

/-- The transformation law of relative graph volume on a single sheet.
The base map is required to be differentiable only after composition
with the parametrization. -/
theorem GraphDensityAt.parameter_iff (hρ : DifferentiableAt ℂ ρ t) (hd : deriv ρ t ≠ 0)
    (hr : ∀ w ∈ V, DifferentiableAt ℂ (r ∘ f) w)
    (hsheet : ∀ w ∈ V, ρ (r (f w)) = ρ t → r (f w) = t) :
    GraphDensityAt (ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν) (ρ ∘ r) (ρ t) f V c ↔
      GraphDensityAt ν r t f V c := by
  let d := ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2)
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (inv_ne_zero hd)) 2)).ne'
  have hdf : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hv (w) (hw : w ∈ V) (ht : r (f w) = t) :
      basePartial (ρ ∘ r) f w = deriv ρ t * basePartial r f w := by
    rw [basePartial_comp_parameter (hr w hw) (ht ▸ hρ), ht]
  have he {U : Set (LogSpace a b)} {σ : LogSpace a b → Ambient a b} (ho : IsOpen U)
      (hm : MapsTo σ U V) (hs : ∀ z ∈ U, r (f (σ z)) = t) (H : Y → ℝ≥0∞) :
      (∫⁻ z in U, ENNReal.ofReal (‖c (σ z) / basePartial (ρ ∘ r) f (σ z)‖ ^ 2) *
        H (f (σ z))) =
      d * ∫⁻ z in U, ENNReal.ofReal (‖c (σ z) / basePartial r f (σ z)‖ ^ 2) *
        H (f (σ z)) := by
    rw [← lintegral_const_mul' _ _ hdf]
    apply setLIntegral_congr_fun ho.measurableSet
    intro z hz
    dsimp [d]
    rw [hv _ (hm hz) (hs z hz), ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← mul_pow, ← norm_mul]
    congr 4
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  constructor
  · intro h U ho σ hσ hm hp hs hn H hH
    have h' := h U ho σ hσ hm hp (fun z hz => congrArg ρ (hs z hz))
      (fun z hz => by rw [hv _ (hm hz) (hs z hz)]; exact mul_ne_zero hd (hn z hz)) H hH
    rw [setLIntegral_smul_measure, he ho hm hs] at h'
    change d * _ = d * _ at h'
    simpa only [ENNReal.inv_mul_cancel_left hd0 hdf] using congrArg (d⁻¹ * ·) h'
  · intro h U ho σ hσ hm hp hs hn H hH
    have ht (z) (hz : z ∈ U) := hsheet _ (hm hz) (hs z hz)
    have hn' (z) (hz : z ∈ U) : basePartial r f (σ z) ≠ 0 :=
      right_ne_zero_of_mul ((hv _ (hm hz) (ht z hz)).symm.trans_ne (hn z hz))
    rw [setLIntegral_smul_measure, he ho hm ht, h U ho σ hσ hm hp ht hn' H hH]
    rfl

end UniformSkoda
