module

public import UniformSkoda.Punctured.Estimate
public import UniformSkoda.Paper.Parameter
import UniformSkoda.Reduction.Analytic

/-!
# Parameter changes for the volume of the given punctured scheme

Li §3.2. In a new coordinate `ρ(t)` the denominator in the graph
formula is the partial derivative of that coordinate. Points, affine
sections and tangent evaluations all remain on the original scheme.
The change of variable in each graph determines the scalar multiplying
the raw volume. It cancels upon normalization.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)
    (A : CurveChart s) (η : GlobalGenerator (toComplex f) (n + 1))

/-- The raw fibre measure computed with parameter `ρ(t)` on the
original total space. Test the graph on the local sheet through `t`.
The map `ρ` may have other sheets and arbitrary values away from `t`. -/
@[expose] def VolumeIn (t : ℂ) (ρ : ℂ → ℂ) (ν : Measure (ℂ × Point d)) : Prop :=
  ν ({t} ×ˢ fibre f (A.chart t))ᶜ = 0 ∧
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (g : Ambient a b → ℂ × Point d)
    (V : Set (Ambient a b)) (c : Ambient a b → ℂ),
    IsOpen V → InjOn g V → (∀ w ∈ V, g w ∈ locus f A ∧
      Paper.ProjectiveParam g w ∧ HasCoefficient f A η h g w (c w)) →
    (∀ w ∈ V, ρ (g w).1 = ρ t → (g w).1 = t) →
    GraphDensityAt ν (ρ ∘ Prod.fst) (ρ t) g V c

variable {f A η} {ρ : ℂ → ℂ} {t : ℂ} {ν : Measure (ℂ × Point d)}

/-- A graph in the old parameter can always be tested in the new one:
shrink its ambient open set into a neighbourhood on which `ρ` is
injective. The whole tested graph remains in the shrunken open set. -/
theorem volumeIn_smul_iff (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0) :
    VolumeIn f A η t ρ (ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν) ↔
      VolumeAt f A η t ν := by
  have h0 := (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (inv_ne_zero hd)) 2)).ne'
  constructor
  · rintro ⟨hs, hv⟩
    rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right h0] at hs
    refine ⟨hs, ?_⟩
    intro a b dim g V c ho hi htest U hU σ hσ hm hp ht
    obtain ⟨e, he, heρ, _⟩ := analytic_parameter hρ hd
    let D := V ∩ (Prod.fst ∘ g) ⁻¹' e.source
    have hsub : D ⊆ V := inter_subset_left
    have hopen : IsOpen D := by
      refine isOpen_iff_mem_nhds.mpr fun w hw => inter_mem (ho.mem_nhds hw.1) ?_
      exact (htest w hw.1).2.1.analyticAt_fst.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hw.2)
    have hsheet : ∀ w ∈ D, ρ (g w).1 = ρ t → (g w).1 = t :=
      fun _ hw heq => e.injOn hw.2 he (by rw [heρ]; exact heq)
    have htest' := hv dim g D c hopen (hi.mono hsub)
      (fun w hw => htest w (hsub hw)) hsheet
    have h := (Paper.graphDensity_parameter hρ hd
      (fun w hw => (htest w (hsub hw)).2.1) hsheet).mp htest'
    apply h U hU σ hσ _ hp ht
    exact fun z hz => ⟨hm hz, show (g (σ z)).1 ∈ e.source from (ht z hz).symm ▸ he⟩
  · rintro ⟨hs, hv⟩
    refine ⟨by rw [smul_apply, hs, smul_zero], ?_⟩
    intro a b dim g V c ho hi htest hsheet
    exact (Paper.graphDensity_parameter hρ hd (fun w hw => (htest w hw).2.1) hsheet).mpr
      (hv dim g V c ho hi htest)

/-- The graph tests determine the original measure as well as the
transformed one, without assuming a coordinate comparison. -/
theorem volumeIn_iff (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0) :
    VolumeIn f A η t ρ ν ↔ VolumeAt f A η t (ENNReal.ofReal (‖deriv ρ t‖ ^ 2) • ν) := by
  rw [← volumeIn_smul_iff hρ hd, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, ← norm_mul, inv_mul_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]

/-- Exact formula for the new raw measure and invariance of (2). -/
theorem volumeIn_unique (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0)
    (hv : ∀ ν', VolumeAt f A η t ν' ↔ ν' = ν) :
    (∀ ν', VolumeIn f A η t ρ ν' ↔ ν' = ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν) ∧
      Paper.projectVolume (ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν) =
        Paper.projectVolume ν := by
  constructor
  · intro ν'
    rw [volumeIn_iff hρ hd, hv]
    constructor
    · intro he
      rw [← he, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← mul_pow, ← norm_mul, inv_mul_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]
    · intro he
      rw [he, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← mul_pow, ← norm_mul, mul_inv_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]
  · unfold Paper.projectVolume
    rw [normalizedMeasure_norm_sq_smul ν (inv_ne_zero hd)]

end UniformSkoda.Punctured
