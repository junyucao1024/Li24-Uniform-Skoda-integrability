module

public import UniformSkoda.Polarization.RelativePotential
public import UniformSkoda.Intrinsic.DiscPsh
public import UniformSkoda.Intrinsic.Measure
public import UniformSkoda.TransportPsh

/-!
# Changing the Fubini–Study metric in the Skoda estimate

Li §3.2. Add the relative potential and subtract its normalization
constant. In local projective charts the remaining difference between
the two disc tests is harmonic, including along a disc in the pole
locus of the singular potential. The exponential integral changes by
at most the factor `exp (2 * α * K)` where `K` bounds the scaled
relative potential. Neither the measure nor the exponent changes.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter
open scoped Topology
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre

namespace UniformSkoda.Polarization.Sheaf.Embedding

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {L : Z.Modules} [IsInvertibleModule Z L]
    {m n : ℕ} (e : Embedding L (complexBase π) m) (f : Embedding L (complexBase π) n)

    {t : ℂ} {u : ComplexFibre π q → EReal}

open MeasureTheory PshLines InnerProductSpace
open scoped ENNReal

/-- The difference between the two corrected disc tests is harmonic
where the chosen projective charts are both defined. -/
theorem harmonic_relative (hn : 0 < n) {U : Set ℂ} (hU : IsOpen U)
    {x : ℂ → ComplexFibre π q} (hx : HolomorphicOn x U)
    {i : Fin e.d} {j : Fin f.d} (hi : ∀ z ∈ U, toProjective e.map e.projection_eq (x z) ∈ patch i)
    (hj : ∀ z ∈ U, toProjective f.map f.projection_eq (x z) ∈ patch j) :
    HarmonicOnNhd (fun z => Real.log ‖SchemePoint.value (e.relative f i j) (x z).val‖) U := by
  have hd : DifferentiableOn ℂ (fun z => SchemePoint.value (e.relative f i j) (x z).val) U :=
    fun z hz => (hx.2 _ _ z hz (e.mem_relative f hn (hi z hz))).differentiableWithinAt
  exact fun z hz => (hd.analyticAt (hU.mem_nhds hz)).harmonicAt_log_norm
    (e.relative_ne_zero f hn (hi z hz) (hj z hz))

/-- It is enough to fix one chart for the target test. The source
chart can be chosen separately at each point of the disc. -/
theorem changeMetric_disc (hm : 0 < m) (hn : 0 < n)
    (hu : ComplexFibre.Normalized f.map f.projection_eq n t u) (C : ℝ)
    {U : Set ℂ} (hU : IsOpen U) {x : ℂ → ComplexFibre π q} (hx : HolomorphicOn x U)
    {i : Fin e.d} (hi : ∀ z ∈ U, toProjective e.map e.projection_eq (x z) ∈ patch i) :
    CircleSubmeanOn (fun z => u (x z) +
      ((e.relativePotential f (x z) / logLength t - C : ℝ) : EReal) +
      ((fsPotential m (lift i (toProjective e.map e.projection_eq (x z))) /
        logLength t : ℝ) : EReal)) U := by
  apply circleSubmeanOn_of_psh
  intro w hw
  obtain ⟨j, hj⟩ := Projective.cover (toProjective f.map f.projection_eq (x w))
  have hc := ((continuous_toProjective f.map f.projection_eq).comp_continuousOn hx.1).continuousAt
    (hU.mem_nhds hw)
  obtain ⟨W, hW, ho, hw'⟩ := _root_.eventually_nhds_iff.mp ((hU.eventually_mem hw).and
    (hc.eventually ((open_patch j).eventually_mem hj)))
  have hsub : W ⊆ U := fun z hz => (hW z hz).1
  have hj' : ∀ z ∈ W, toProjective f.map f.projection_eq (x z) ∈ patch j :=
    fun z hz => (hW z hz).2
  have hpsh := hu.pshOn_lift ho (hx.mono hsub) hj'
  let a : ℝ := 2 / ((m : ℝ) * n) / logLength t
  let ψ := fun z => Real.log ‖SchemePoint.value (e.relative f i j) (x z).val‖
  have hh : HarmonicOnNhd (a • ψ) W := fun z hz =>
    (e.harmonic_relative f hn ho (hx.mono hsub) (fun z hz => hi z (hsub hz)) hj' z hz).const_smul
  apply (plurisubharmonicOn_add_const (hpsh.add_harmonic hh) (-C) w hw').congr
  filter_upwards [ho.eventually_mem hw'] with z hz
  simp only [Pi.smul_apply, smul_eq_mul, add_assoc, ← EReal.coe_add]
  rw [e.relativePotential_eq f hm hn (hi z (hsub hz)) (hj' z hz)]
  dsimp only [a, ψ]
  congr 2
  ring

/-- After changing metric, subtract a real constant bounded by the
same `K` as the scaled potential. This works for EReal-valued potentials. -/
theorem changeMetric_normalized [IsProper π] (hq : q ≠ p) (hm : 0 < m) (hn : 0 < n)
    (hu : ComplexFibre.Normalized f.map f.projection_eq n t u)
    {K : ℝ} (hK : ∀ x : ComplexFibre π q, |e.relativePotential f x / logLength t| ≤ K) :
    ∃ C : ℝ, |C| ≤ K ∧ ComplexFibre.Normalized e.map e.projection_eq m t
      (fun x => u x + ((e.relativePotential f x / logLength t - C : ℝ) : EReal)) := by
  have := compactSpace_of_immersion e.map e.projection_eq hq
  have hh := (e.continuous_relativePotential (q := q) f hm hn).div_const (logLength t)
  have hc := upperSemicontinuousOn_univ_iff.mpr hu.1
  obtain ⟨C, hC, hsup⟩ := exists_normalizing_constant isCompact_univ hc
    (by rw [image_univ, hu.2.1]) zero_lt_one hh.continuousOn (fun x _ => hK x)
  refine ⟨C, hC, upperSemicontinuousOn_univ_iff.mp (upperSemicontinuousOn_add_coe hc
    (hh.sub continuous_const).continuousOn), ?_, ?_⟩
  · simpa only [image_univ, EReal.coe_one, one_mul] using hsup
  · exact fun _ hU _ hx _ hi => e.changeMetric_disc f hm hn hu C hU hx hi

/-- Single-fibre transfer preserves the exponent and the measure. -/
theorem changeMetric_integral [IsProper π] (hq : q ≠ p) (hm : 0 < m) (hn : 0 < n)
    {K : ℝ} (hK : ∀ x : ComplexFibre π q, |e.relativePotential f x / logLength t| ≤ K)
    {α A : ℝ} (hα : 0 < α) (μ : Measure (ComplexFibre π q))
    (he : ∀ v : ComplexFibre π q → EReal, ComplexFibre.Normalized e.map e.projection_eq m t v →
      (∫⁻ x, Skoda.exponentialWeight α (v x) ∂μ) ≤ ENNReal.ofReal A)
    (hu : ComplexFibre.Normalized f.map f.projection_eq n t u) :
    (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal (Real.exp (2 * α * K) * A) := by
  obtain ⟨C, hC, h⟩ := e.changeMetric_normalized f hq hm hn hu hK
  let v := fun x => u x + ((e.relativePotential f x / logLength t - C : ℝ) : EReal)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (2 * α * K)) *
          Skoda.exponentialWeight α (v x) ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [v, one_mul, EReal.coe_one] using
        exponentialWeight_le_scaled zero_lt_one hα (hK x) hC (u x)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right (he v h) _

end UniformSkoda.Polarization.Sheaf.Embedding
