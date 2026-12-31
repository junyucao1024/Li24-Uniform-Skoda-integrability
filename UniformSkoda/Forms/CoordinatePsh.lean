module

public import UniformSkoda.Forms.Disc
public import UniformSkoda.IndependentDomain
public import UniformSkoda.Uniform

/-!
# Disc tests in the original coordinates of a semistable fibre

Li §2, (4) and Theorem 2.9. Solve the product equation for the dependent
coordinate. On the remaining ordinary coordinates, before taking any
logarithms, test the corrected potential on holomorphic discs. Pulling
these tests back along the coordinate exponentials gives the PSH
condition on the logarithmic tube used in the proof of the estimate.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Plurisubharmonicity tested by holomorphic discs in a coordinate
domain, with the circle inequality valid also at negative-infinite poles. -/
@[expose] def HolomorphicDiscPshOn (φ : E → EReal) (U : Set E) : Prop :=
  (∀ x ∈ U, φ x ≠ ⊤) ∧ UpperSemicontinuousOn φ U ∧
    ∀ V : Set ℂ, IsOpen V → ∀ f : ℂ → E, DifferentiableOn ℂ f V → MapsTo f V U →
      CircleSubmeanOn (φ ∘ f) V

theorem HolomorphicDiscPshOn.comp {φ : E → EReal} {U : Set E}
    {V : Set F} {f : F → E} (hφ : HolomorphicDiscPshOn φ U)
    (hf : DifferentiableOn ℂ f V) (hm : MapsTo f V U) :
    HolomorphicDiscPshOn (φ ∘ f) V :=
  ⟨fun _ hz => hφ.1 _ (hm hz), hφ.2.1.comp hf.continuousOn hm,
    fun W hW g hg hmg => hφ.2.2 W hW (f ∘ g) (hf.comp hg hmg) (hm.comp hmg)⟩

theorem HolomorphicDiscPshOn.psh {φ : E → EReal} {U : Set E}
    (hφ : HolomorphicDiscPshOn φ U) (hU : IsOpen U) : PlurisubharmonicOn φ U := by
  apply psh_of_circleSubmeanOn_lines hU hφ.1 hφ.2.1
  intro x y
  let L : ℂ → E := fun z => x + z • y
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  exact hφ.2.2 _ (hU.preimage hL.continuous) L hL.differentiableOn (fun _ hz => hz)

variable {X : Type*} [TopologicalSpace X]

namespace Chart

/-- The corrected potential after solving for the dependent coordinate. -/
@[expose] def coordinatePotential (c : Chart X) (t : ℂ) (u : X → EReal)
    (z : LogSpace c.p c.q) : EReal :=
  u (c.map (cartesianFibre (t / c.a) z)) +
    ((c.pot (cartesianFibre (t / c.a) z) / logLength t : ℝ) : EReal)

/-- The usual holomorphic disc tests on the Cartesian coordinate domain. -/
@[expose] def CoordinatePsh (c : Chart X) (t : ℂ) (u : X → EReal) : Prop :=
  HolomorphicDiscPshOn (c.coordinatePotential t u) (independentDomain c.p c.q (t / c.a))

theorem CoordinatePsh.isPsh {c : Chart X} {t : ℂ} {u : X → EReal}
    (hu : c.CoordinatePsh t u) (ht : t ≠ 0) : c.IsPsh t u := by
  have hm : MapsTo polarProjection (polarProjection ⁻¹' independentDomain c.p c.q (t / c.a))
      (independentDomain c.p c.q (t / c.a)) := fun _ hz => hz
  have h := HolomorphicDiscPshOn.comp hu differentiable_polarProjection.differentiableOn hm
  have h' := h.psh ((isOpen_independentDomain _ _ _).preimage continuous_polarProjection)
  rw [polarProjection_preimage_independentDomain _ _ (div_ne_zero ht c.a_ne)] at h'
  simpa only [IsPsh, length, lift, Function.comp_def, coordinatePotential,
    cartesianFibre_polarProjection] using h'

end Chart

/-- The normalized fibre potentials in ordinary local coordinates. -/
@[expose] def Model.CoordinateNormalized (M : Model X) (t : ℂ) (u : X → EReal) : Prop :=
  UpperSemicontinuousOn u (M.fibre t) ∧ sSup (u '' M.fibre t) = 0 ∧
    ∀ c ∈ M.atlas, c.CoordinatePsh t u

theorem Model.CoordinateNormalized.normalized {M : Model X} {t : ℂ} {u : X → EReal}
    (hu : M.CoordinateNormalized t u) (ht : t ≠ 0) : M.Normalized t u :=
  ⟨hu.1, hu.2.1, fun c hc => (hu.2.2 c hc).isPsh ht⟩

/-- Li, Theorem 2.9 with both the measure bound and the tests for
singular potentials written in ordinary independent coordinates. -/
theorem theorem_2_9_coordinate {I : Type*} [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype I]
    {M : Model X} (D : M.Components I) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (hμ : ∀ c ∈ M.atlas, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in M.fibre t ∩ c.core, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ D.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre (t / c.a) z ∈ c.coreDomain},
              independentWeight (t / c.a) (D.weights a c) z * polarDensity z *
                f (c.map (cartesianFibre (t / c.a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, M.CoordinateNormalized t u →
        (∫⁻ x in M.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨δ, α, A, hδ, hα, hA, h⟩ := theorem_2_9 D a ha hz μ hμ
  exact ⟨δ, α, A, hδ, hα, hA, fun t ht hlt u hu =>
    h t ht hlt u (hu.normalized (norm_pos_iff.mp ht))⟩

end UniformSkoda
