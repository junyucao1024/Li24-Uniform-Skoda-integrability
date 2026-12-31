module

public import UniformSkoda.Punctured.BaseChange
import UniformSkoda.Reduction.Analytic

/-!
# Li's estimate in any fixed local holomorphic coordinate

We give both directions of the parameter change in §3.2. For
`t = φ τ` with nonzero derivative at zero, a single analytic inverse
branch suffices on the small disc. When a coordinate `τ = ρ t` is
specified instead, the estimate is stated directly on the original
fibre over `t`, with the graph formula and the scale in the coordinate
`ρ t`. Both forms use the usual Fubini–Study correction of (1).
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

/-- Normalized measure of the graph volume calculated in the new
coordinate, with positivity, finite mass and uniqueness of every
generator's unnormalized measure. -/
@[expose] def ProbabilityIn (n : ℕ) (t : ℂ) (ρ : ℂ → ℂ) (μ : Measure (Point d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (fibre f (A.chart t))ᶜ = 0 ∧
    ∀ η : GlobalGenerator (toComplex f) (n + 1), ∃ ν : Measure (ℂ × Point d),
      (∀ ν', VolumeIn f A η t ρ ν' ↔ ν' = ν) ∧
      0 < ν univ ∧ ν univ < ⊤ ∧ Paper.projectVolume ν = μ

/-- Reparametrize the family by `t = φ τ` and use one fixed inverse
germ `ρ` throughout. All absolute generating sections give the same
probability. -/
@[expose] def UnramifiedEstimate (n m : ℕ) (μ : ℂ → Measure (Point d)) (φ ρ : ℂ → ℂ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ τ : ℂ, 0 < ‖τ‖ → ‖τ‖ < δ → ρ (φ τ) = τ ∧
      φ τ ≠ 0 ∧ φ τ ∈ A.chart.source ∧ A.chart (φ τ) ≠ p ∧
      ProbabilityAt f A n (φ τ) (μ (φ τ)) ∧
      ProbabilityIn f A n (φ τ) ρ (μ (φ τ)) ∧
      ∀ u : Point d → EReal, Normalized (fibre f (A.chart (φ τ))) m τ u →
        (∫⁻ x in fibre f (A.chart (φ τ)), Skoda.exponentialWeight α (u x) ∂μ (φ τ)) ≤
          ENNReal.ofReal C

/-- Evaluate the estimate at the original point with an arbitrary
holomorphic coordinate `τ = ρ t` in both (1) and (2). -/
@[expose] def CoordinateEstimate (n m : ℕ) (μ : ℂ → Measure (Point d)) (ρ : ℂ → ℂ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → ρ t ≠ 0 ∧ deriv ρ t ≠ 0 ∧
      t ∈ A.chart.source ∧ A.chart t ≠ p ∧
      ProbabilityAt f A n t (μ t) ∧ ProbabilityIn f A n t ρ (μ t) ∧
      ∀ u : Point d → EReal, Normalized (fibre f (A.chart t)) m (ρ t) u →
        (∫⁻ x in fibre f (A.chart t), Skoda.exponentialWeight α (u x) ∂μ t) ≤
          ENNReal.ofReal C

variable {f A} {φ ρ : ℂ → ℂ} {μ : ℂ → Measure (Point d)}

theorem BaseChangeVolume.probabilityIn {τ : ℂ} {ν : Measure (Point d)}
    (h : BaseChangeVolume f A n φ τ ν) (hρ : Paper.InverseAt φ ρ τ) :
    ProbabilityIn f A n (φ τ) ρ ν := by
  refine ⟨h.1, h.2.1, fun η => ?_⟩
  obtain ⟨_, ντ, _, hv, _, _, _, hp, hf, _, he⟩ := h.2.2 η
  exact ⟨ντ, hv ρ hρ, hp, hf, he⟩

private theorem germ_not_zero (hd : deriv φ 0 ≠ 0) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0 := by
  intro h
  have he : φ =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := h
  exact hd (he.deriv_eq.trans (deriv_const _ _))

/-- A fixed inverse germ at the origin works at every nearby point. -/
theorem BaseChangeEstimate.unramified (h : BaseChangeEstimate f A n m μ φ 1)
    (hf : AnalyticAt ℂ φ 0) (hρ : Paper.InverseAt φ ρ 0) :
    UnramifiedEstimate f A n m μ φ ρ := by
  obtain ⟨δ, α, C, hδ, hα, hC, hest⟩ := h
  have hinv : ∀ᶠ τ in 𝓝 (0 : ℂ), Paper.InverseAt φ ρ τ :=
    (hf.continuousAt.eventually hρ.1.eventually_analyticAt).and hρ.2.eventually_nhds
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp hinv
  refine ⟨min r δ, α, C, lt_min hr hδ, hα, hC, ?_⟩
  intro τ hτ hτ'
  obtain ⟨hr', hδ'⟩ := lt_min_iff.mp hτ'
  have hρτ := he (mem_ball_zero_iff.mpr hr')
  obtain ⟨hne, hU, hmark, _, _, hv, hu⟩ := hest τ hτ hδ'
  refine ⟨hρτ.2.self_of_nhds, hne, hU, hmark, hv.probabilityAt, hv.probabilityIn hρτ, ?_⟩
  intro u hnorm
  exact hu u (by simpa only [one_div] using normalized_iff_scaled.mp hnorm)

/-- For a holomorphic local coordinate on the original curve, construct
the inverse map in the other direction and apply the base-change result. -/
theorem coordinateEstimate_of_baseChanges
    (h : ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → BaseChangeEstimate f A n m μ φ 1)
    (hρ : AnalyticAt ℂ ρ 0) (h0 : ρ 0 = 0) (hd : deriv ρ 0 ≠ 0) :
    CoordinateEstimate f A n m μ ρ := by
  obtain ⟨e, he, heρ, ha⟩ := analytic_parameter hρ hd
  let φ := (e.symm : ℂ → ℂ)
  have hφρ : Paper.InverseAt ρ φ 0 := by
    refine ⟨ha, ?_⟩
    filter_upwards [e.open_source.eventually_mem he] with t ht
    rw [← heρ]
    exact e.left_inv ht
  have hf0 : φ 0 = 0 := by simpa only [h0] using hφρ.2.self_of_nhds
  have hf : AnalyticAt ℂ φ 0 := by simpa only [h0] using hφρ.1
  have hfd : deriv φ 0 ≠ 0 := by
    have heq := hφρ.deriv_eq hρ hd
    rw [h0] at heq
    exact heq.trans_ne (inv_ne_zero hd)
  have hρφ : Paper.InverseAt φ ρ 0 := by
    refine ⟨by rwa [hf0], ?_⟩
    have ht : 0 ∈ e.target := by simpa only [heρ, h0] using e.map_source he
    filter_upwards [e.open_target.eventually_mem ht] with τ hτ
    rw [← heρ]
    exact e.right_inv hτ
  obtain ⟨δ, α, C, hδ, hα, hC, hest⟩ :=
    (h φ hf hf0 (germ_not_zero hfd)).unramified hf hρφ
  obtain ⟨ht, hder⟩ := Paper.punctured_regular hρ h0 (germ_not_zero hd)
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ρ t ∈ {0}ᶜ ∩ ball (0 : ℂ) δ :=
    ht.eventually (inter_mem_nhdsWithin _ (ball_mem_nhds _ hδ))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp
    (hsmall.and (hder.and (hφρ.2.filter_mono nhdsWithin_le_nhds)))
  refine ⟨r, α, C, hr, hα, hC, ?_⟩
  intro t hpos hlt
  obtain ⟨⟨hne, hb⟩, hd', hback⟩ := hs (a := t)
    ⟨mem_ball_zero_iff.mpr hlt, norm_pos_iff.mp hpos⟩
  have hi := hest (ρ t) (norm_pos_iff.mpr hne) (mem_ball_zero_iff.mp hb)
  rw [hback] at hi
  exact ⟨hne, hd', hi.2.2⟩

/-- A specified unramified map from the new disc admits one inverse
branch through zero. Use this branch for all its small nonzero fibres. -/
theorem Estimate.unramified (h : Estimate f A n m) (hf : AnalyticAt ℂ φ 0)
    (h0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0) :
    ∃ (μ : ℂ → Measure (Point d)) (ρ : ℂ → ℂ), AnalyticAt ℂ ρ 0 ∧ ρ 0 = 0 ∧
      deriv ρ 0 = (deriv φ 0)⁻¹ ∧ Paper.InverseAt φ ρ 0 ∧
      UnramifiedEstimate f A n m μ φ ρ := by
  obtain ⟨μ, hμ⟩ := h.all_baseChanges
  obtain ⟨ρ, hρ⟩ := Paper.exists_inverseAt hf hd
  exact ⟨μ, ρ, by simpa only [h0] using hρ.1, by simpa only [h0] using hρ.2.self_of_nhds,
    by simpa only [h0] using hρ.deriv_eq hf hd, hρ,
    (hμ φ hf h0 (germ_not_zero hd) 1 zero_lt_one).unramified hf hρ⟩

/-- One family of probabilities works in every unramified local
coordinate on the original curve. -/
theorem Estimate.coordinates (h : Estimate f A n m) :
    ∃ μ : ℂ → Measure (Point d), ∀ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
      deriv ρ 0 ≠ 0 → CoordinateEstimate f A n m μ ρ := by
  obtain ⟨μ, hμ⟩ := h.all_baseChanges
  exact ⟨μ, fun _ => coordinateEstimate_of_baseChanges
    (fun φ hf h0 hn => hμ φ hf h0 hn 1 zero_lt_one)⟩

variable (f) [IsClosedImmersion f]

/-- Li's Theorem 1.3 with the parameter given in the direction
`t = φ τ` and nonzero derivative at the origin. -/
theorem theorem_1_3_unramified [Algebra.Smooth ℂ R]
    [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1)))
    (hf : AnalyticAt ℂ φ 0) (h0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0) :
    ∃ (μ : ℂ → Measure (Point d)) (ρ : ℂ → ℂ), AnalyticAt ℂ ρ 0 ∧ ρ 0 = 0 ∧
      deriv ρ 0 = (deriv φ 0)⁻¹ ∧ Paper.InverseAt φ ρ 0 ∧
      UnramifiedEstimate f A n m μ φ ρ :=
  (theorem_1_3_parameter f A hA m hm hc he).unramified hf h0 hd

/-- Given a regular parameter on the original curve, change to an
arbitrary holomorphic local coordinate `τ = ρ t`. -/
theorem theorem_1_3_coordinate_parameter [Algebra.Smooth ℂ R]
    [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ μ : ℂ → Measure (Point d), ∀ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
      deriv ρ 0 ≠ 0 → CoordinateEstimate f A n m μ ρ :=
  (theorem_1_3_parameter f A hA m hm hc he).coordinates

/-- Li's Theorem 1.3 on the full punctured base. Choose a regular
parameter on the original curve internally. The estimate then holds
in every holomorphic local coordinate based at the marked point. -/
theorem theorem_1_3_coordinate
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n (family f)]
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ (s : R) (A : CurveChart s) (μ : ℂ → Measure (Point d)),
      A.chart 0 = p ∧ p s = 0 ∧ ∀ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
        deriv ρ 0 ≠ 0 → CoordinateEstimate f A n m μ ρ := by
  obtain ⟨s, A, hA, h0, h⟩ := theorem_1_3 f m hm hc he
  obtain ⟨μ, hμ⟩ := h.coordinates
  exact ⟨s, A, μ, hA, h0, hμ⟩

end UniformSkoda.Punctured
