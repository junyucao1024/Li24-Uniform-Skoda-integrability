module

public import UniformSkoda.WeightedGraph

/-!
# From the graph definition of a relative volume to product coordinates

Li, §§3.1–3.2. On a holomorphic graph in an arbitrary chart the relative
coefficient is obtained by dividing the ambient coefficient by the
vertical partial derivative of the base function. If this function is a
monomial on the punctured polydisc, the graph formula reduces to
`GraphVolumeAt`. The original coordinate map need only be valid away
from the vertical hyperplanes.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {Y : Type*}

/-- Vertical partial derivative of the base map in an ambient chart. -/
@[expose] def basePartial (t : Y → ℂ) (f : Ambient p q → Y) (w : Ambient p q) : ℂ :=
  deriv (fun u : ℂ => t (f (Function.update w.1 none u, w.2))) (w.1 none)

variable {t : Y → ℂ} {f : Ambient p q → Y} {V W : Set (Ambient p q)}
    {a s : ℂ} {m : Option (Fin p) → ℕ} {g : Ambient p q → ℂ}

/-- The vertical partial can be computed on any neighbourhood of the
evaluation point. -/
theorem basePartial_eq (hV : IsOpen V) {w : Ambient p q} (hw : w ∈ V)
    (heq : ∀ y ∈ V, t (f y) = a * ∏ i, y.1 i ^ m i) :
    basePartial t f w = weightedVerticalDerivative a m w := by
  let L (u : ℂ) : Ambient p q := (Function.update w.1 none u, w.2)
  have hL : Continuous L := by
    unfold L
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    cases i <;> simp <;> fun_prop
  have h0 : L (w.1 none) = w := Prod.ext (Function.update_eq_self _ _) rfl
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(hL.tendsto (w.1 none)).eventually
    (hV.eventually_mem (show L (w.1 none) ∈ V from h0.symm ▸ hw))] with u hu
  exact heq (L u) hu

variable [MeasurableSpace Y] {ν : Measure Y} {vol : ℂ → Measure Y}

/-- Local coordinate definition of the positive volume of the fibre
form in (2), on every graph over the independent complex coordinates.
Here `t` is the base map, `s` a base value, `f` the coordinate map on
`V` and `g` the coefficient of the ambient top form. -/
@[expose] def GraphDensityAt (vol : Measure Y) (t : Y → ℂ) (s : ℂ)
    (f : Ambient p q → Y) (V : Set (Ambient p q)) (g : Ambient p q → ℂ) : Prop :=
  ∀ U : Set (LogSpace p q), IsOpen U → ∀ σ : LogSpace p q → Ambient p q,
    DifferentiableOn ℂ σ U → MapsTo σ U V →
    (∀ z ∈ U, independentProjection (σ z) = z) → (∀ z ∈ U, t (f (σ z)) = s) →
    (∀ z ∈ U, basePartial t f (σ z) ≠ 0) →
    ∀ h : Y → ℝ≥0∞, Measurable h →
      (∫⁻ y in (f ∘ σ) '' U, h y ∂vol) =
        ∫⁻ z in U, ENNReal.ofReal (‖g (σ z) / basePartial t f (σ z)‖ ^ 2) * h (f (σ z))

theorem GraphDensityAt.mono (hv : GraphDensityAt ν t s f V g) (hsub : W ⊆ V) :
    GraphDensityAt ν t s f W g :=
  fun U hU σ hd hσ => hv U hU σ hd (hσ.mono_right hsub)

/-- The product equation ensures that the vertical derivative is nonzero
on every graph in a nonzero fibre. -/
theorem GraphDensityAt.graphVolumeAt
    (hv : GraphDensityAt ν t s f (Branches.punctured p q) g) (hs : s ≠ 0)
    (hm : 0 < m none)
    (heq : ∀ y ∈ Branches.punctured p q, t (f y) = a * ∏ i, y.1 i ^ m i) :
    GraphVolumeAt ν f a m g s := by
  intro U hU σ hd hσ hp hπ h hh
  have he (z) (hz : z ∈ U) := basePartial_eq (Branches.isOpen_punctured p q)
    (hσ hz) heq
  have hn (z) (hz : z ∈ U) : basePartial t f (σ z) ≠ 0 := by
    rw [he z hz]
    apply left_ne_zero_of_mul (b := (σ z).1 none)
    rw [weightedVerticalDerivative_mul _ hm, hπ z hz]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hs
  rw [hv U hU σ hd hσ hp (fun z hz => (heq _ (hσ hz)).trans (hπ z hz)) hn h hh]
  refine setLIntegral_congr_fun hU.measurableSet ?_
  intro z hz
  simp only [he z hz, nonreducedCoefficient]

/-- In an adapted original chart the graph definition gives the volume
formula used for descent, for all sufficiently small nonzero base values. -/
theorem graphVolume_of_graphDensity
    (hv : ∀ᶠ s in 𝓝[≠] (0 : ℂ), GraphDensityAt (vol s) t s f (Branches.punctured p q) g)
    (hm : 0 < m none)
    (heq : ∀ y ∈ Branches.punctured p q, t (f y) = a * ∏ i, y.1 i ^ m i) :
    GraphVolume vol f a m g := by
  filter_upwards [hv, self_mem_nhdsWithin] with s h hs
  exact h.graphVolumeAt hs hm heq

end UniformSkoda
