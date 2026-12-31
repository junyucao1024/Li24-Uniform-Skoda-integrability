module

public import UniformSkoda.LogConvex
public import UniformSkoda.Skoda.Statement
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The local data of a semistable family

Li, §2, before Lemma 2.1. We use unit polydiscs and permit the constant
factor in `t = a z₀ ⋯ zₚ` that results from rescaling. We only need the
total space over a neighbourhood of zero. Each point of the central fibre
has a centred chart. The charts need only be open parametrizations, so the
argument also works for compatible finite local covers.

The local potentials are fixed on the total space. Their sign, their
derivatives and global projectivity play no role in the analytic argument.
On a smooth fibre the definition uses the genuine germwise PSH criterion in
logarithmic coordinates. These are holomorphic local coordinates because
the divisorial coordinates are nonzero.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda

/-- Positive on the punctured unit disc, equal there to `|log |t||`. -/
@[expose] def logLength (t : ℂ) : ℝ := -Real.log ‖t‖

theorem tendsto_logLength : Tendsto logLength (𝓝[≠] (0 : ℂ)) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)

theorem logLength_div {t a : ℂ} (ht : t ≠ 0) (ha : a ≠ 0) :
    logLength (t / a) = logLength t + Real.log ‖a‖ := by
  unfold logLength
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ha)]
  ring

theorem exp_neg_logLength {t : ℂ} (ht : t ≠ 0) :
    Real.exp (-logLength t) = ‖t‖ := by
  rw [logLength, neg_neg, Real.exp_log (norm_pos_iff.mpr ht)]

/-- The full (n+1)-dimensional point above the independent logarithms.
The dependent coordinate is determined by the product equation. -/
@[expose] def logParam {p q : ℕ} (s : ℂ) (z : LogSpace p q) : Ambient p q :=
  (fun i => i.elim (s * Complex.exp (∑ j, z.1 j)) (fun j => Complex.exp (-z.1 j)), z.2)

/-- An adapted parametrization on the unit polydisc. The potential is
continuous up to the boundary after shrinking the original chart. -/
structure Chart (X : Type*) [TopologicalSpace X] where
  /-- Number of independent punctured coordinates. -/
  p : ℕ
  /-- Number of transverse coordinates. -/
  q : ℕ
  /-- Fixed nonzero factor of the local monomial. -/
  a : ℂ
  a_ne : a ≠ 0
  /-- Map from coordinates to the total space. -/
  map : Ambient p q → X
  continuous : ContinuousOn map (ball 0 1)
  opens : ∀ V, IsOpen V → V ⊆ ball 0 1 → IsOpen (map '' V)
  /-- Unscaled local potential for the fixed background form. -/
  pot : Ambient p q → ℝ
  pot_cont : ContinuousOn pot (closedBall 0 1)

variable {X : Type*} [TopologicalSpace X]

namespace Chart
variable (c : Chart X)

/-- Total radial length in this chart. -/
@[expose] def length (t : ℂ) : ℝ := logLength (t / c.a)

/-- The map from the logarithmic tube of the fibre to the total space. -/
@[expose] def lift (t : ℂ) (z : LogSpace c.p c.q) : X := c.map (logParam (t / c.a) z)

/-- The closed inner polydisc in the ambient coordinates. -/
@[expose] def coreDomain : Set (Ambient c.p c.q) :=
  {z | (∀ j, ‖z.1 j‖ ≤ Real.exp (-(c.p + 4 : ℝ))) ∧ ‖z.2‖ ≤ 1/4}

/-- A fixed closed region inside the open chart, used in (4). -/
@[expose] def core : Set X := c.map '' c.coreDomain

/-- The open stratum of a local component. -/
@[expose] def face (i : Option (Fin c.p)) : Set (Ambient c.p c.q) :=
  {z | z ∈ ball 0 1 ∧ z.1 i = 0 ∧ ∀ j, j ≠ i → z.1 j ≠ 0}

/-- The central points on that component away from all other components. -/
@[expose] def patch (i : Option (Fin c.p)) : Set X := c.map '' c.face i

/-- Plurisubharmonicity of the corrected potential in independent logarithmic
and transverse coordinates. The power of the logarithm is precisely one. -/
@[expose] def IsPsh (t : ℂ) (u : X → EReal) : Prop :=
  PlurisubharmonicOn
    (fun z => u (c.lift t z) + ((c.pot (logParam (t / c.a) z) / logLength t : ℝ) : EReal))
    (tube c.p c.q (c.length t))

theorem length_eq {t : ℂ} (ht : t ≠ 0) :
    c.length t = logLength t + Real.log ‖c.a‖ := logLength_div ht c.a_ne

theorem eventually_length (B : ℝ) : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    B ≤ c.length t ∧ logLength t / 2 ≤ c.length t - B ∧ c.length t ≤ 2 * logLength t := by
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_ge_atTop (2 * |B| + 2 * |Real.log ‖c.a‖|))] with t ht he
  rw [c.length_eq ht]
  constructor
  · linarith [le_abs_self B, neg_le_abs (Real.log ‖c.a‖), abs_nonneg B,
      abs_nonneg (Real.log ‖c.a‖)]
  constructor
  · linarith [le_abs_self B, neg_le_abs (Real.log ‖c.a‖)]
  · linarith [abs_nonneg B, le_abs_self (Real.log ‖c.a‖), abs_nonneg (Real.log ‖c.a‖)]

theorem exists_potential_bound :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P := by
  obtain ⟨P, hP⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn c.pot_cont
  exact ⟨max P 0, le_max_right _ _, fun z hz => by
    simpa only [Real.norm_eq_abs] using (hP z hz).trans (le_max_left P 0)⟩

end Chart

/-- Geometric input for the analytic estimate. The singular set in the
central fibre is given by the simultaneous vanishing of at least two
coordinates. No estimates on PSH functions or measures are part of the data. -/
structure Model (X : Type*) [TopologicalSpace X] where
  /-- Map to the base disc in a local parameter. -/
  π : X → ℂ
  continuous : Continuous π
  proper : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ)
  connected : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t})
  /-- Locus of crossings on the central fibre. -/
  crossings : Set X
  /-- Adapted coordinate atlas with fixed potentials. -/
  atlas : Set (Chart X)
  centred : ∀ x, π x = 0 → ∃ c ∈ atlas, c.map 0 = x
  equation : ∀ c ∈ atlas, ∀ z ∈ ball 0 1, π (c.map z) = c.a * ∏ i, z.1 i
  crossing : ∀ c ∈ atlas, ∀ z ∈ ball 0 1,
    c.map z ∈ crossings ↔ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0

namespace Model
variable (M : Model X)

/-- A fibre as a subset of the total space. -/
@[expose] def fibre (t : ℂ) : Set X := M.π ⁻¹' {t}

/-- The complement of the crossings in the central fibre. -/
@[expose] def regular : Set X := M.fibre 0 \ M.crossings

/-- The normalized potentials in (1), with negative-infinite poles allowed. -/
@[expose] def Normalized (t : ℂ) (u : X → EReal) : Prop :=
  UpperSemicontinuousOn u (M.fibre t) ∧ sSup (u '' M.fibre t) = 0 ∧
    ∀ c ∈ M.atlas, c.IsPsh t u

/-- Uniform Skoda integrability, with the constants chosen before `t` and `u`. -/
@[expose] def HasSkodaEstimate [MeasurableSpace X] (μ : ℂ → Measure X) : Prop :=
  ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
    ∀ u : X → EReal, M.Normalized t u →
      (∫⁻ x in M.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A

/-- Li (4) expressed in independent logarithms. The coordinate density
identity with ordinary Lebesgue measure is proved in the polar modules.
We allow a separate constant and base radius for each fixed chart. -/
@[expose] def ClassUpper [MeasurableSpace X] (μ : ℂ → Measure X) (m : ℕ)
    (a : (c : Chart X) → Option (Fin c.p) → ℝ) : Prop :=
  ∀ c ∈ M.atlas, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x in M.fibre t ∩ c.core, f x ∂μ t) ≤
        ENNReal.ofReal (C / logLength t ^ m) *
          ∫⁻ z in innerBox c.p c.q (c.length t), logWeight (c.length t) (a c) z * f (c.lift t z)

/-- The two local numerical conditions implied by the intersection
definition of the normalization exponent. -/
@[expose] def Orders (m : ℕ) (a : (c : Chart X) → Option (Fin c.p) → ℝ) : Prop :=
  ∀ c ∈ M.atlas, (∀ i, 0 ≤ a c i) ∧
    (Finset.univ.filter (fun i => a c i = 0)).card ≤ m + 1

end Model

end UniformSkoda
