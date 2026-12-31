module

public import UniformSkoda.Punctured.Parameter
public import UniformSkoda.Paper.BaseChange

/-!
# Uniform Skoda estimates after arbitrary holomorphic base change

Li, Theorem 1.3 and §3.2. Starting on the full punctured curve, choose
one family of probability measures indexed by the original base
parameter. The very same probabilities apply simultaneously to every
nonconstant holomorphic germ through zero, every local inverse branch
off zero and every absolute canonical generator. The neighbourhood and
exponent may depend on the germ, including its ramification order.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n m : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme) (A : CurveChart s)

/-- Formula (2) on one original fibre, simultaneously for all absolute
canonical generators of the given scheme. -/
@[expose] def ProbabilityAt (n : ℕ) (t : ℂ) (μ : Measure (Point d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (fibre f (A.chart t))ᶜ = 0 ∧
    ∀ η : GlobalGenerator (toComplex f) (n + 1), ∃ ν : Measure (ℂ × Point d),
      (∀ ν', VolumeAt f A η t ν' ↔ ν' = ν) ∧
      0 < ν univ ∧ ν univ < ⊤ ∧ Paper.projectVolume ν = μ

/-- At `t = φ τ`, in every inverse branch through `τ`, the raw
volume of a fixed generator is multiplied by `‖φ'(τ)‖²`. Its
normalization gives the specified probability on the original fibre. -/
@[expose] def BaseChangeVolume (n : ℕ) (φ : ℂ → ℂ) (τ : ℂ)
    (μ : Measure (Point d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (fibre f (A.chart (φ τ)))ᶜ = 0 ∧
    ∀ η : GlobalGenerator (toComplex f) (n + 1),
      ∃ ν ντ : Measure (ℂ × Point d),
        (∀ ν', VolumeAt f A η (φ τ) ν' ↔ ν' = ν) ∧
        (∀ ρ, Paper.InverseAt φ ρ τ → ∀ ν', VolumeIn f A η (φ τ) ρ ν' ↔ ν' = ντ) ∧
        ντ = ENNReal.ofReal (‖deriv φ τ‖ ^ 2) • ν ∧
        0 < ν univ ∧ ν univ < ⊤ ∧ 0 < ντ univ ∧ ντ univ < ⊤ ∧
        Paper.projectVolume ν = μ ∧ Paper.projectVolume ντ = μ

/-- After base change the potential is scaled by `b / logLength τ`.
The fixed constant `b > 0` allows different conventions for the
Fubini–Study form. The probability depends only on `φ τ`. -/
@[expose] def BaseChangeEstimate (n m : ℕ) (μ : ℂ → Measure (Point d))
    (φ : ℂ → ℂ) (b : ℝ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ τ : ℂ, 0 < ‖τ‖ → ‖τ‖ < δ →
      φ τ ≠ 0 ∧ φ τ ∈ A.chart.source ∧ A.chart (φ τ) ≠ p ∧
      deriv φ τ ≠ 0 ∧ (∃ ρ, Paper.InverseAt φ ρ τ) ∧
      BaseChangeVolume f A n φ τ (μ (φ τ)) ∧
      ∀ u : Point d → EReal, ScaledNormalized (fibre f (A.chart (φ τ))) m (b / logLength τ) u →
        (∫⁻ x in fibre f (A.chart (φ τ)), Skoda.exponentialWeight α (u x) ∂μ (φ τ)) ≤
          ENNReal.ofReal C

variable {f A} {φ : ℂ → ℂ} {τ : ℂ} {μ : Measure (Point d)}

/-- The probability is unique on the original fibre if the canonical
bundle admits a generating section. -/
theorem ProbabilityAt.unique {t : ℂ} {μ' : Measure (Point d)}
    (hμ : ProbabilityAt f A n t μ) (hμ' : ProbabilityAt f A n t μ')
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) : μ = μ' := by
  obtain ⟨η⟩ := he
  obtain ⟨ν, hv, _, _, heq⟩ := hμ.2.2 η
  obtain ⟨ν', hv', _, _, heq'⟩ := hμ'.2.2 η
  exact heq.symm.trans ((congrArg Paper.projectVolume
    ((hv' ν).mp ((hv ν).mpr rfl))).trans heq')

/-- Compute the base-changed volume for each generator at a point where
the germ is unramified. Every inverse branch at that point gives the
same measure, independently of the branch away from the tested graph. -/
theorem ProbabilityAt.baseChange (hμ : ProbabilityAt f A n (φ τ) μ)
    (hf : AnalyticAt ℂ φ τ) (hd : deriv φ τ ≠ 0) :
    BaseChangeVolume f A n φ τ μ := by
  refine ⟨hμ.1, hμ.2.1, fun η => ?_⟩
  obtain ⟨ν, hv, hpos, hfin, heq⟩ := hμ.2.2 η
  let a := ENNReal.ofReal (‖deriv φ τ‖ ^ 2)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hd) 2)
  refine ⟨ν, a • ν, hv, ?_, rfl, hpos, hfin, ?_, ?_, heq, ?_⟩
  · intro ρ hρ
    have hder := hρ.deriv_eq hf hd
    have h := (volumeIn_unique hρ.1 (hder ▸ inv_ne_zero hd) hv).1
    rw [hder, inv_inv] at h
    exact h
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos ha.ne' hpos.ne'
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · unfold Paper.projectVolume a
    rw [normalizedMeasure_norm_sq_smul ν hd]
    exact heq

/-- The transformed probability is an original fibre probability. -/
theorem BaseChangeVolume.probabilityAt (h : BaseChangeVolume f A n φ τ μ) :
    ProbabilityAt f A n (φ τ) μ := by
  refine ⟨h.1, h.2.1, fun η => ?_⟩
  obtain ⟨ν, _, hv, _, _, hp, hf, _, _, he, _⟩ := h.2.2 η
  exact ⟨ν, hv, hp, hf, he⟩

/-- Two sheets with the same base value give the same probability,
even when the analytic germs and their derivatives differ. -/
theorem BaseChangeVolume.same_probability {ψ : ℂ → ℂ} {σ : ℂ}
    {μ' : Measure (Point d)} (h : BaseChangeVolume f A n φ τ μ)
    (h' : BaseChangeVolume f A n ψ σ μ') (heq : φ τ = ψ σ)
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) : μ = μ' := by
  have hμ := h.probabilityAt
  rw [heq] at hμ
  exact hμ.unique h'.probabilityAt he

/-- Select the probabilities on the original base once, before choosing
any new base parameter. The values away from the small punctured
neighbourhood play no role. -/
theorem Estimate.probabilities (h : Estimate f A n m) :
    ∃ (μ : ℂ → Measure (Point d)) (α C : ℝ), 0 < α ∧ 0 < C ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        ProbabilityAt f A n t (μ t) ∧
        ∀ u : Point d → EReal, Normalized (fibre f (A.chart t)) m t u →
          (∫⁻ x in fibre f (A.chart t), Skoda.exponentialWeight α (u x) ∂μ t) ≤
            ENNReal.ofReal C := by
  obtain ⟨δ, α, C, hδ, hα, hC, he⟩ := h
  choose! μ hμ hs hv hu using fun t ht ht' => (he t ht ht').2.2
  refine ⟨μ, α, C, hα, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) hδ)] with t ht ht'
  have hn := norm_pos_iff.mpr (show t ≠ 0 from ht)
  have hl := mem_ball_zero_iff.mp ht'
  exact ⟨(he t hn hl).1, (he t hn hl).2.1, ⟨hμ t hn hl, hs t hn hl, hv t hn hl⟩, hu t hn hl⟩

/-- One probability family for every holomorphic germ and every choice
of positive scale. The estimate for each germ is uniform on its whole
small punctured source disc. -/
theorem Estimate.all_baseChanges (h : Estimate f A n m) :
    ∃ μ : ℂ → Measure (Point d), ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → ∀ b : ℝ, 0 < b →
        BaseChangeEstimate f A n m μ φ b := by
  obtain ⟨μ, α, C, hα, hC, he⟩ := h.probabilities
  refine ⟨μ, ?_⟩
  intro φ hf h0 hn b hb
  obtain ⟨B, hB, hc⟩ := Paper.eventual_rescaling hf h0 hn hb
  have ht := (Paper.punctured_regular hf h0 hn).1
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp (hc.and (ht.eventually he))
  refine ⟨δ, α / B, C, hδ, div_pos hα hB, hC, ?_⟩
  intro τ hτ hτ'
  obtain ⟨⟨haf, hd, hne, hL, hP, hcomp⟩, hU, hp, hμ, hu⟩ := hsmall (a := τ)
    ⟨mem_ball_zero_iff.mpr hτ', norm_pos_iff.mp hτ⟩
  exact ⟨hne, hU, hp, hd, Paper.exists_inverseAt haf hd, hμ.baseChange haf hd,
    fun _ hnorm => hnorm.integral_le hμ.2.1 hα hP (div_pos hb hL) hcomp hu⟩

variable (f) [IsClosedImmersion f]

/-- Li §3.2 for a specified regular parameter on the marked curve.
This estimate permits ramification of any positive order. -/
theorem theorem_1_3_baseChange_parameter [Algebra.Smooth ℂ R]
    [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ μ : ℂ → Measure (Point d), ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → ∀ b : ℝ, 0 < b →
        BaseChangeEstimate f A n m μ φ b :=
  (theorem_1_3_parameter f A hA m hm hc he).all_baseChanges

/-- Li, Theorem 1.3 with arbitrary holomorphic base change. The regular
parameter and the probability measures on the given family are selected
before the germ, any ramification and the normalization convention. -/
theorem theorem_1_3_baseChange
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n (family f)]
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ (s : R) (A : CurveChart s) (μ : ℂ → Measure (Point d)),
      A.chart 0 = p ∧ p s = 0 ∧ ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
        (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → ∀ b : ℝ, 0 < b →
          BaseChangeEstimate f A n m μ φ b := by
  obtain ⟨s, A, hA, h0, h⟩ := theorem_1_3 f m hm hc he
  obtain ⟨μ, hμ⟩ := h.all_baseChanges
  exact ⟨s, A, μ, hA, h0, hμ⟩

end UniformSkoda.Punctured
