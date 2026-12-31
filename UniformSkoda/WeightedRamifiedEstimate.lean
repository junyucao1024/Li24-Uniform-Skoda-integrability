module

public import UniformSkoda.TransportMeasure
public import UniformSkoda.WeightedGrowthOrders
import UniformSkoda.Fibre

/-!
# Uniform Skoda integrability via the global denominator

Li, §§3.1–3.2. Starting from the two-sided mass growth, use equation
(4) on the normalized image charts. Lift the measures to the ramified
space, apply the model formulation of Theorem 2.9 there and descend
the uniform estimate to the original fibres.
This supplies a second proof through the global exponent, in addition
to the chartwise cancellation in Forms.Uniform.
-/

public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal Manifold ContDiff

namespace UniformSkoda

namespace Reduction.Modification

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d n : ℕ}
  {B : Modification M S t d} {L : B.Uniformization} {A : FSFamily S}
  {Ω : CanonicalForm M S t d} [MeasurableSpace S] [BorelSpace S]
  {vol : ℂ → Measure S}

namespace Uniformization

section

variable [MeasurableSpace L.R.Space] [BorelSpace L.R.Space]

/-- The actual measure on the ramified model, for a fixed choice of
original raw volumes. The new parameter is `τ`. -/
@[expose] def liftedProbability (L : B.Uniformization) [MeasurableSpace L.R.Space]
    (vol : ℂ → Measure S) (τ : ℂ) : Measure L.R.Space :=
  L.model.liftMeasure L.map τ (normalizedMeasure (vol (τ ^ L.R.N)))

/-- The conclusions needed to apply Theorem 2.9 after base change.
The largest zero count is attained. Every small lifted probability
is the unique measure on its fibre pushing forward to (2). -/
theorem Subordinate.lift_classUpper (h : L.Subordinate Ω) (hv : Ω.IsVolume vol)
    (ht : Continuous t) (hA : A.π = fun y : S => t y)
    (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (A.fibre s).Nonempty) :
    ∃ (m : ℕ) (a : (c : Chart L.R.Space) → Option (Fin c.p) → ℝ), m < d ∧
      L.model.Orders m a ∧
      (∃ c ∈ L.model.atlas, (Finset.univ.filter fun i => a c i = 0).card = m + 1) ∧
      L.model.ClassUpper (L.liftedProbability vol) m a ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < vol s univ ∧ vol s univ < ⊤ ∧
        IsProbabilityMeasure (normalizedMeasure (vol s)) ∧
        normalizedMeasure (vol s) (A.fibre s)ᶜ = 0) ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), IsProbabilityMeasure (L.liftedProbability vol τ) ∧
        A.FibreMap L.model τ L.R.N L.map (L.liftedProbability vol τ)
          (normalizedMeasure (vol (τ ^ L.R.N))) ∧
        ∀ ν : Measure L.R.Space,
          ν.restrict (L.model.fibre τ) = L.liftedProbability vol τ ↔
          (ν.restrict (L.model.fibre τ)).map L.map = normalizedMeasure (vol (τ ^ L.R.N)) := by
  have hf : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), BijOn L.map (L.model.fibre τ) (A.fibre (τ ^ L.R.N)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [FSFamily.fibre, hA]
    exact L.fibre_bij ht hτ
  have hs : ∀ᶠ s in 𝓝[≠] (0 : ℂ), vol s (A.fibre s)ᶜ = 0 := by
    rw [show A.fibre = fun s => (fun y : S => t y) ⁻¹' {s} by unfold FSFamily.fibre; rw [hA]]
    exact hv.mono fun _ hvol => hvol.1
  simp only [FSFamily.fibre, hA] at hne
  obtain ⟨l, c₀, hc₀, hd, hmass, _, ho, hcard, hclass⟩ := h.ramified_classUpper hv ht hne
  have hμ := hmass.positive_finite
  refine ⟨_, _, hd, ho, ⟨c₀, hc₀, hcard⟩, ?_, ?_, ?_⟩
  · exact Model.classUpper_liftMeasure L.continuous_map (hf.mono fun _ h => h.injOn) hclass
  · filter_upwards [hμ, hs] with s hms hs'
    exact ⟨hms.1, hms.2, normalizedMeasure_probability hms.1 hms.2, normalizedMeasure_null hs'⟩
  filter_upwards [hf, L.model.eventually_isCompact_fibre,
    (tendsto_pow_punctured L.R.pos).eventually (hμ.and hs)] with τ hbij hk hτ
  let μ := normalizedMeasure (vol (τ ^ L.R.N))
  have : IsProbabilityMeasure μ := normalizedMeasure_probability hτ.1.1 hτ.1.2
  have hr : μ.restrict (L.map '' L.model.fibre τ) = μ := by
    rw [hbij.image_eq]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (normalizedMeasure_null hτ.2))
  have hm := Model.map_liftMeasure L.continuous_map hk hbij.injOn μ
  refine ⟨⟨?_⟩, ⟨L.continuous_map.continuousOn, hbij.image_eq, ?_⟩, fun ν => ?_⟩
  · exact (Model.liftMeasure_mass L.continuous_map hk hbij.injOn μ).trans
      ((Measure.restrict_apply_univ _).symm.trans ((congrArg (· univ) hr).trans measure_univ))
  · rw [hbij.image_eq] at hm
    exact hm
  · rw [liftedProbability, Model.eq_liftMeasure_iff L.continuous_map hk hbij.injOn, hr]

end

/-- The common shift and equation (4) give the uniform estimate for
the original normalized measure after passing back through the finite
base map. The degree only enters the final exponent and constants. -/
theorem transfer_of_classUpper (ht : Continuous t) (hA : A.π = fun y : S => t y)
    (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (A.fibre s).Nonempty)
    (hframe : L.Framed A) (h : L.Subordinate Ω) (hv : Ω.IsVolume vol) :
    A.HasSkodaEstimate (fun s => normalizedMeasure (vol s)) ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < vol s univ ∧ vol s univ < ⊤ ∧
        IsProbabilityMeasure (normalizedMeasure (vol s)) ∧
        normalizedMeasure (vol s) (A.fibre s)ᶜ = 0 := by
  let : MeasurableSpace L.R.Space := borel _
  let : BorelSpace L.R.Space := ⟨rfl⟩
  obtain ⟨m, a, _, ha, _, hclass, hμ, hf⟩ := h.lift_classUpper hv ht hA hne
  have hu := Model.uniformSkoda_of_orders ha hclass
  refine ⟨hu.transport_pullback (F := fun _ => L.map) L.R.pos (hf.mono fun _ h => h.2.1) ?_, hμ⟩
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact hframe.compares hτ

end Uniformization

/-- Li §3.2 from equation (4), including construction and uniqueness
of the unnormalized volume from the given top form. -/
theorem estimate_of_classUpper (B : Modification M S t (n + 1)) (A : FSFamily S)
    (Ω : CanonicalForm M S t (n + 1)) (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hA : A.π = fun y : S => t y)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected (A.fibre s))
    (hframe : FSFamily.HasFrames M A) : Ω.Estimate A := by
  have hc := hconn.mono fun _ hs => hs.isPreconnected
  simp only [FSFamily.fibre, hA] at hc
  obtain ⟨L, hf, h⟩ := B.exists_framed A Ω ht.continuous hp hc hframe
  have hu := L.volume_unique Ω ht hp
  have hv : Ω.IsVolume Ω.volume := hu.mono fun _ => Ω.isVolumeAt_volume
  obtain ⟨⟨δ, α, C, hδ, hα, hC, hbound⟩, hm⟩ :=
    Uniformization.transfer_of_classUpper ht.continuous hA (hconn.mono fun _ hs => hs.nonempty)
      hf h hv
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp (hu.and hm)
  refine ⟨min δ ε, α, C, lt_min hδ hε, hα, hC, ?_⟩
  intro s hs hsmall
  obtain ⟨hsδ, hsε⟩ := lt_min_iff.mp hsmall
  obtain ⟨huniq, hn, hfin, hprob, hsupp⟩ :=
    he (show s ∈ ball 0 ε ∩ ({0}ᶜ : Set ℂ) from ⟨mem_ball_zero_iff.mpr hsε, norm_pos_iff.mp hs⟩)
  exact ⟨Ω.volume_eq_iff huniq, hn, hfin, hprob, hsupp, hbound s hs hsδ⟩

end Reduction.Modification

open Reduction Reduction.Projective KaehlerDifferential

/-- The global denominator and (4) give the estimate for the analytic
family, including uniqueness and finiteness of the original volume. -/
theorem estimate_via_classUpper {R : Type*} [CommRing R] [Algebra ℂ R]
    {s : R} (A : CurveChart s) {d k n : ℕ}
    (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    (η.analyticForm A).Estimate ((F.equations A).fsFamily m hm) := by
  have hd := F.add_one_le_ambient A hs hr hc
  have hsub := F.submersive_of_smooth (Nat.add_sub_of_le hd) hs hr
  let D := F.equations A
  obtain ⟨B⟩ := D.modification (Nat.sub_sub_self hd) (F.jacobianCondition A hsub)
  exact B.estimate_of_classUpper (D.fsFamily m hm)
    (η.analyticForm A) (contMDiff_parameter A.U d) (D.fsFamily_parameter m hm)
    (D.fsFamily_proper m hm A.zero) (F.eventually_isConnected_fibre A m hm hc)
    (D.fsFamily_hasFrames m hm)

/-- Theorem 1.3 with the same original algebraic input and projective
fibre as in Theorem.lean, obtained by first proving the common global
order, the lower bound of §3.1 and the image inequalities (4). -/
theorem theorem_1_3_via_classUpper {R : Type*} [CommRing R] [Algebra ℂ R]
    {s : R} (A : CurveChart s) {d k n : ℕ}
    (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.U ∧
        IsProbabilityMeasure (η.measure A t) ∧
        η.measure A t (F.fibre (A.away t))ᶜ = 0 ∧
        ∀ u : Point d → EReal, Normalized (F.fibre (A.away t)) m t u →
          (∫⁻ x in F.fibre (A.away t), Skoda.exponentialWeight α (u x) ∂η.measure A t) ≤
            ENNReal.ofReal C :=
  η.projective_of_estimate A m hm (estimate_via_classUpper A F m hm hs hr hc η)

end UniformSkoda
