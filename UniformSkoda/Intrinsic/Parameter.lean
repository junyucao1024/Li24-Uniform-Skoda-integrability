module

public import UniformSkoda.Intrinsic.Volume
public import UniformSkoda.Intrinsic.ParameterGraph
public import UniformSkoda.Paper.BaseChange
import UniformSkoda.Reduction.Analytic

/-!
# Intrinsic fibre volumes under holomorphic base change

Li §1, (2), and §3.2. For a local inverse branch `ρ` of `t = φ τ`,
use the vertical derivative of the coordinate `ρ(t)` on each graph.
The fibre, its parametrizations and the evaluations of the generator
remain on the original scheme. On the sheet through `τ` the new volume
is the old volume multiplied by the norm squared of the derivative of
`φ`. No projective embedding enters this change of parameter.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.ComplexFibre

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {n : ℕ} {π : Z ⟶ (curve p).toScheme} (A : CurveChart s)

/-- Unnormalized volume in the local parameter `ρ(t)`. The additional
graph condition selects the sheet through the original value `t`. -/
@[expose] def RawVolumeIn (η : GlobalGenerator (complexBase π) (n + 1)) (t : ℂ)
    (ρ : ℂ → ℂ) (ν : Measure (ComplexFibre π (A.chart t))) : Prop :=
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (r : Ambient a b → ℂ)
    (x : Ambient a b → SchemePoint Z) (V : Set (Ambient a b)) (c : Ambient a b → ℂ),
    IsOpen V → InjOn (fun z => (r z, x z)) V → OverChart π A r x V →
    (∀ w ∈ V, SchemePoint.ParamAt r x w ∧ SchemePoint.Evaluates η x w (ambientBasis h) (c w)) →
    (∀ w ∈ V, ρ (r w) = ρ t → r w = t) →
    GraphDensityAt (ν.map (inclusion A t)) (ρ ∘ Prod.fst) (ρ t) (fun z => (r z, x z)) V c

variable {A} {η : GlobalGenerator (complexBase π) (n + 1)} {ρ : ℂ → ℂ}

section Coordinate

variable {t : ℂ} {ν : Measure (ComplexFibre π (A.chart t))}

/-- On the old fibre a graph stays in the chart obtained by restricting
the base to an injectivity neighbourhood of the new coordinate. This
recovers every old test from a test on a single sheet. -/
theorem rawVolumeIn_smul_iff (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0) :
    RawVolumeIn A η t ρ (ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν) ↔
      RawVolume A η t ν := by
  have hi := (measurableEmbedding_inclusion (π := π) A t).measurable
  constructor
  · intro hv a b dim r x V c ho hj hb hx U hU σ hσ hm hp ht
    obtain ⟨e, he, heρ, _⟩ := analytic_parameter hρ hd
    let D := V ∩ r ⁻¹' e.source
    have hsub : D ⊆ V := inter_subset_left
    have hopen : IsOpen D := by
      refine isOpen_iff_mem_nhds.mpr fun w hw => inter_mem (ho.mem_nhds hw.1) ?_
      exact (hx w hw.1).1.analyticAt.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hw.2)
    have hsheet : ∀ w ∈ D, ρ (r w) = ρ t → r w = t :=
      fun _ hw heq => e.injOn hw.2 he (by rw [heρ]; exact heq)
    have hv' := hv dim r x D c hopen (hj.mono hsub) (fun w hw => hb w (hsub hw))
      (fun w hw => hx w (hsub hw)) hsheet
    rw [Measure.map_smul _ hi.aemeasurable] at hv'
    have h := (GraphDensityAt.parameter_iff (r := Prod.fst) (f := fun z => (r z, x z))
      hρ.differentiableAt hd (fun w hw => (hx w (hsub hw)).1.analyticAt.differentiableAt)
      hsheet).mp hv'
    apply h U hU σ hσ _ hp ht
    intro z hz
    have htz : r (σ z) = t := ht z hz
    exact ⟨hm hz, show r (σ z) ∈ e.source from htz.symm ▸ he⟩
  · intro hv a b dim r x V c ho hj hb hx hsheet
    rw [Measure.map_smul _ hi.aemeasurable]
    exact (GraphDensityAt.parameter_iff (r := Prod.fst) (f := fun z => (r z, x z))
      hρ.differentiableAt hd (fun w hw => (hx w hw).1.analyticAt.differentiableAt) hsheet).mpr
      (hv dim r x V c ho hj hb hx)

/-- Recover the old volume from the graph tests in the new coordinate. -/
theorem rawVolumeIn_iff (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0) :
    RawVolumeIn A η t ρ ν ↔ RawVolume A η t (ENNReal.ofReal (‖deriv ρ t‖ ^ 2) • ν) := by
  rw [← rawVolumeIn_smul_iff hρ hd, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, ← norm_mul, inv_mul_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]

end Coordinate

variable {φ : ℂ → ℂ} {τ : ℂ} {ν : Measure (ComplexFibre π (A.chart (φ τ)))}

/-- Pullback along an unramified point of a possibly ramified germ. -/
theorem rawVolumeIn_baseChange_smul_iff (hf : AnalyticAt ℂ φ τ) (hd : deriv φ τ ≠ 0)
    (hρ : Paper.InverseAt φ ρ τ) :
    RawVolumeIn A η (φ τ) ρ (ENNReal.ofReal (‖deriv φ τ‖ ^ 2) • ν) ↔
      RawVolume A η (φ τ) ν := by
  have hder := hρ.deriv_eq hf hd
  have h := rawVolumeIn_smul_iff (A := A) (η := η) (ν := ν) hρ.1 (hder ▸ inv_ne_zero hd)
  rwa [hder, inv_inv] at h

/-- The inverse transformation of the raw measure. -/
theorem rawVolumeIn_baseChange_iff (hf : AnalyticAt ℂ φ τ) (hd : deriv φ τ ≠ 0)
    (hρ : Paper.InverseAt φ ρ τ) :
    RawVolumeIn A η (φ τ) ρ ν ↔
      RawVolume A η (φ τ) (ENNReal.ofReal (‖(deriv φ τ)⁻¹‖ ^ 2) • ν) := by
  have hder := hρ.deriv_eq hf hd
  have h := rawVolumeIn_iff (A := A) (η := η) (ν := ν) hρ.1 (hder ▸ inv_ne_zero hd)
  rwa [hder] at h

/-- Change of parameter on the original complex fibre, in every branch. -/
theorem RawVolume.baseChange (h : RawVolume A η (φ τ) ν) (hf : AnalyticAt ℂ φ τ)
    (hd : deriv φ τ ≠ 0) (hρ : Paper.InverseAt φ ρ τ) :
    RawVolumeIn A η (φ τ) ρ (ENNReal.ofReal (‖deriv φ τ‖ ^ 2) • ν) :=
  (rawVolumeIn_baseChange_smul_iff hf hd hρ).mpr h

/-- All inverse branches yield the same unique volume at the chosen point. -/
theorem rawVolumeIn_unique (hf : AnalyticAt ℂ φ τ) (hd : deriv φ τ ≠ 0)
    (hρ : Paper.InverseAt φ ρ τ) (hv : ∀ ν', RawVolume A η (φ τ) ν' ↔ ν' = ν) :
    ∀ ν', RawVolumeIn A η (φ τ) ρ ν' ↔ ν' = ENNReal.ofReal (‖deriv φ τ‖ ^ 2) • ν := by
  intro ν'
  constructor
  · intro h
    have he := (hv _).mp ((rawVolumeIn_baseChange_iff hf hd hρ).mp h)
    rw [← he, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← norm_mul,
      mul_inv_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]
  · rintro rfl
    exact RawVolume.baseChange ((hv ν).mpr rfl) hf hd hρ

/-- The same intrinsic probability computes (2) for every absolute
generator and every inverse branch. The common raw measure in the new
coordinate is positive, finite and unique separately in each branch. -/
theorem CalabiYau.baseChange {μ : Measure (ComplexFibre π (A.chart (φ τ)))}
    (h : CalabiYau π A n (φ τ) μ) (hf : AnalyticAt ℂ φ τ) (hd : deriv φ τ ≠ 0) :
    IsProbabilityMeasure μ ∧
    ∀ η : GlobalGenerator (complexBase π) (n + 1),
      ∃ ν ντ : Measure (ComplexFibre π (A.chart (φ τ))),
        (∀ ν', RawVolume A η (φ τ) ν' ↔ ν' = ν) ∧
        (∀ ρ, Paper.InverseAt φ ρ τ → ∀ ν', RawVolumeIn A η (φ τ) ρ ν' ↔ ν' = ντ) ∧
        ντ = ENNReal.ofReal (‖deriv φ τ‖ ^ 2) • ν ∧
        0 < ν univ ∧ ν univ < ∞ ∧ 0 < ντ univ ∧ ντ univ < ∞ ∧
        normalizedMeasure ν = μ ∧ normalizedMeasure ντ = μ := by
  refine ⟨h.1, ?_⟩
  intro η
  obtain ⟨ν, hv, hpos, hfin, he⟩ := h.2.2 η
  refine ⟨ν, ENNReal.ofReal (‖deriv φ τ‖ ^ 2) • ν, hv,
    fun _ hρ => rawVolumeIn_unique hf hd hρ hv, rfl, hpos, hfin, ?_, ?_, he, ?_⟩
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hd) 2)).ne' hpos.ne'
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · rw [normalizedMeasure_norm_sq_smul ν hd]
    exact he

end UniformSkoda.Punctured.ComplexFibre
