module

public import UniformSkoda.WeightedPowerRelative
public import UniformSkoda.TransportKummer
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Graphs in a fibre with multiplicities

Li, §3.2. We express the original fibre volume in the independent
Cartesian coordinates on each holomorphic graph of the dependent
coordinate. Such a graph exists locally at every point of a reduced
power chart over a nonzero parameter. The inverses of the independent
powers are chosen only on these local patches.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Forget the dependent coordinate of the original chart. -/
@[expose] def independentProjection (w : Ambient p q) : LogSpace p q :=
  (fun j => w.1 (some j), w.2)

/-- The local definition of the fibre volume on holomorphic graphs of
the original chart, at a fixed parameter. -/
@[expose] def GraphVolumeAt (vol : Measure Y) (f : Ambient p q → Y)
    (a : ℂ) (m : Option (Fin p) → ℕ) (g : Ambient p q → ℂ) (t : ℂ) : Prop :=
  ∀ U : Set (LogSpace p q), IsOpen U → ∀ σ : LogSpace p q → Ambient p q,
    DifferentiableOn ℂ σ U → MapsTo σ U (Branches.punctured p q) →
    (∀ z ∈ U, independentProjection (σ z) = z) →
    (∀ z ∈ U, a * (∏ i, (σ z).1 i ^ m i) = t) →
    ∀ h : Y → ℝ≥0∞, Measurable h →
      (∫⁻ y in (f ∘ σ) '' U, h y ∂vol) =
        ∫⁻ z in U, ENNReal.ofReal (‖nonreducedCoefficient a m g (σ z)‖ ^ 2) * h (f (σ z))

/-- The graph formula is local in the original base parameter. -/
@[expose] def GraphVolume (vol : ℂ → Measure Y) (f : Ambient p q → Y)
    (a : ℂ) (m : Option (Fin p) → ℕ) (g : Ambient p q → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[≠] (0 : ℂ), GraphVolumeAt (vol t) f a m g t

/-- The pulled-back density of the original fibre volume, before the
factor contributed by the base derivative. -/
@[expose] def powerFibreDensity (a : ℂ) (m e : Option (Fin p) → ℕ)
    (g : Ambient p q → ℂ) (s : ℂ) (z : LogSpace p q) : ℝ≥0∞ :=
  ENNReal.ofReal |(fderiv ℝ (independentPowers e) z).det| *
    ENNReal.ofReal (‖nonreducedCoefficient a m g (powerCoordinates e (cartesianFibre s z))‖ ^ 2)

variable {e m : Option (Fin p) → ℕ} {s a b τ : ℂ} {N : ℕ}

theorem independentProjection_powerFibre (e : Option (Fin p) → ℕ) (s : ℂ)
    (z : LogSpace p q) :
    independentProjection (powerCoordinates e (cartesianFibre s z)) = independentPowers e z := rfl

theorem isOpenMap_independentPowers (he : ∀ i, 0 < e i) :
    IsOpenMap (independentPowers (q := q) e) := by
  have h : IsOpenMap (Pi.map (fun i (z : ℂ) => z ^ e (some i))) :=
    IsOpenMap.piMap (fun i => isOpenMap_complex_pow (he (some i)))
      (.of_forall fun i w => IsAlgClosed.exists_pow_nat_eq w (he (some i)))
  exact h.prodMap IsOpenMap.id

private theorem root_inverse {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) :
    ∃ r : ℂ → ℂ, ∀ᶠ w in 𝓝 z, r (w ^ n) = w ∧ DifferentiableAt ℂ r (w ^ n) := by
  let f := fun w : ℂ => w ^ n
  have h : AnalyticAt ℂ f z := analyticAt_id.fun_pow _
  have hd : deriv f z ≠ 0 := by
    rw [show deriv f z = (n : ℂ) * z ^ (n - 1) from deriv_pow_field n]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz)
  refine ⟨h.hasStrictDerivAt.localInverse f _ _ hd, ?_⟩
  filter_upwards [h.hasStrictDerivAt.eventually_left_inverse hd,
    h.continuousAt.tendsto.eventually (h.analyticAt_localInverse hd).eventually_analyticAt]
    with w hw hw'
  exact ⟨hw, hw'.differentiableAt⟩

/-- Local inverse of the independent powers throughout the domain. -/
theorem local_inverse_independentPowers (he : ∀ i, 0 < e i) {z : LogSpace p q}
    (hz : z ∈ independentDomain p q s) :
    ∃ (V : Set (LogSpace p q)) (r : LogSpace p q → LogSpace p q), z ∈ V ∧
      IsOpen V ∧ V ⊆ independentDomain p q s ∧ LeftInvOn r (independentPowers e) V ∧
        DifferentiableOn ℂ r (independentPowers e '' V) := by
  choose r hr using fun j => root_inverse (he (some j)) (hz.1 j)
  let R : LogSpace p q → LogSpace p q := fun y => (fun j => r j (y.1 j), y.2)
  have ht : ∀ᶠ w in 𝓝 z, ∀ j,
      r j ((independentPowers e w).1 j) = w.1 j ∧
        DifferentiableAt ℂ (r j) ((independentPowers e w).1 j) :=
    eventually_all.mpr fun j =>
      (((continuous_apply j).comp continuous_fst).tendsto z).eventually (hr j)
  obtain ⟨V, hV, ho, hzV⟩ := _root_.mem_nhds_iff.mp
    (ht.and ((isOpen_independentDomain _ _ _).eventually_mem hz))
  refine ⟨V, R, hzV, ho, fun _ hw => (hV hw).2, ?_, ?_⟩
  · intro w hw
    exact Prod.ext (funext fun j => ((hV hw).1 j).1) rfl
  · rintro _ ⟨w, hw, rfl⟩
    apply DifferentiableAt.differentiableWithinAt
    refine DifferentiableAt.prodMk (differentiableAt_pi.mpr fun j => ?_) differentiableAt_snd
    exact ((hV hw).1 j).2.comp _ (f := fun y : LogSpace p q => y.1 j) (by fun_prop)

/-- On a local inverse patch the lifted fibre is a graph in the original
independent coordinates. -/
theorem powerFibre_graph (he : ∀ i, 0 < e i) (hem : ∀ i, e i * m i = N)
    (hab : b ^ N = a) (hb : b ≠ 0) (hτ : τ ≠ 0)
    {V : Set (LogSpace p q)} (hV : V ⊆ independentDomain p q (τ / b))
    {r : LogSpace p q → LogSpace p q} (hinv : LeftInvOn r (independentPowers e) V)
    (hr : DifferentiableOn ℂ r (independentPowers e '' V)) :
    let σ := powerCoordinates e ∘ cartesianFibre (τ / b) ∘ r
    let U := independentPowers e '' V
    DifferentiableOn ℂ σ U ∧ MapsTo σ U (Branches.punctured p q) ∧
      (∀ z ∈ U, independentProjection (σ z) = z) ∧
      (∀ z ∈ U, a * (∏ i, (σ z).1 i ^ m i) = τ ^ N) := by
  have H : MapsTo r (independentPowers e '' V) (independentDomain p q (τ / b)) :=
    (hinv.mapsTo (show SurjOn (independentPowers e) V (independentPowers e '' V)
      from Subset.rfl)).mono_right hV
  refine ⟨(differentiableOn_powerFibre _ _ _ _).comp hr H,
    (mapsTo_powerFibre (div_ne_zero hτ hb) he).comp H, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    simp only [Function.comp_apply, hinv hw, independentProjection_powerFibre]
  · intro z hz
    exact powerCoordinates_fibre (H hz).1 hb hem hab τ

end UniformSkoda
