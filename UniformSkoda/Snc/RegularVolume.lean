module

public import UniformSkoda.Snc.RegularRegions
public import UniformSkoda.ScaleAverageMargin
public import Mathlib.Analysis.Matrix.PosDef
import UniformSkoda.Skoda.Limit

/-!
# The background volume on the regular part of an SNC fibre

Li §2.3, formula (3). In a one-branch chart the dependent coordinate
is fixed by the base parameter. The restriction of a continuous
Hermitian form is therefore its transverse block. We obtain the local
measure comparison from continuity on the closed polydisc. Applying
the propagated logarithmic estimates with no independent logarithmic
coordinates gives both local bounds uniformly for small parameters.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ComplexOrder

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}

namespace Polydisc

variable (P : S.Polydisc)

/-- Ordinary independent coordinates on the fibre inside the smaller
polydisc. Used below only for one-branch charts. -/
@[expose] def regularDomain (t : ℂ) : Set (LogSpace P.p P.q) :=
  {z | ‖cartesianFibre (t / P.a) z‖ < 1 / 2}

/-- Density of the transverse block of an ambient Hermitian form.
We use `ω = i ∑ Gⱼₖ dzⱼ ∧ d z̄ₖ` and ordinary Lebesgue volume. -/
@[expose] def transverseDensity
    (G : Matrix (Option (Fin P.p) ⊕ Fin P.q) (Option (Fin P.p) ⊕ Fin P.q) ℂ) : ℝ :=
  (2 : ℝ) ^ P.q * P.q.factorial * ((G.submatrix Sum.inr Sum.inr).det).re

theorem continuous_transverseDensity : Continuous P.transverseDensity := by
  unfold transverseDensity
  exact continuous_const.mul (continuous_id.matrix_submatrix Sum.inr Sum.inr).matrix_det.re

theorem transverseDensity_nonneg
    {G : Matrix (Option (Fin P.p) ⊕ Fin P.q) (Option (Fin P.p) ⊕ Fin P.q) ℂ}
    (hG : G.PosSemidef) : 0 ≤ P.transverseDensity G := by
  unfold transverseDensity
  exact mul_nonneg (by positivity)
    (Complex.nonneg_iff.mp (hG.submatrix (Sum.inr : Fin P.q → _)).det_nonneg).1

variable [MeasurableSpace X]

/-- Local expression of a measure in ordinary graph coordinates. -/
@[expose] def regularMeasure (g : Ambient P.p P.q → ℝ) (t : ℂ) : Measure X :=
  Measure.map (P.param t) ((volume.restrict (P.regularDomain t)).withDensity
    fun z => ENNReal.ofReal (g (cartesianFibre (t / P.a) z)))

end Polydisc

variable [MeasurableSpace X] (S)

/-- A fixed continuous local density in every one-branch chart, restricted
to the smooth fibres. The expression is required only near the origin. -/
@[expose] def RegularVolume (μ : ℂ → Measure X) : Prop :=
  ∀ P : S.Polydisc, P.Framed → P.p = 0 →
    ∃ g : Ambient P.p P.q → ℝ, ContinuousOn g (closedBall 0 1) ∧
      (∀ w ∈ closedBall 0 1, 0 ≤ g w) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (μ t).restrict (S.fibre t ∩ P.small) = P.regularMeasure g t

/-- Coordinate description of the restriction of a fixed Hermitian
volume. Positive semidefinite forms are sufficient. -/
@[expose] def HermitianVolume (μ : ℂ → Measure X) : Prop :=
  ∀ P : S.Polydisc, P.Framed → P.p = 0 →
    ∃ G : Ambient P.p P.q → Matrix (Option (Fin P.p) ⊕ Fin P.q)
        (Option (Fin P.p) ⊕ Fin P.q) ℂ,
      ContinuousOn G (closedBall 0 1) ∧ (∀ w ∈ closedBall 0 1, (G w).PosSemidef) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (μ t).restrict (S.fibre t ∩ P.small) =
        P.regularMeasure (P.transverseDensity ∘ G) t

variable {S} {μ : ℂ → Measure X}

theorem HermitianVolume.regularVolume (hμ : S.HermitianVolume μ) : S.RegularVolume μ := by
  intro P hP hp
  obtain ⟨G, hg, hG, he⟩ := hμ P hP hp
  exact ⟨_, P.continuous_transverseDensity.comp_continuousOn hg,
    fun w hw => P.transverseDensity_nonneg (hG w hw), he⟩

variable [BorelSpace X]

/-- On the fibre a normalized potential is measurable, including at
its poles. No measurability away from the fibre is required. -/
theorem Normalized.aemeasurable {t : ℂ} {u : X → EReal} (hu : S.Normalized t u)
    (ν : Measure X) : AEMeasurable u (ν.restrict (S.fibre t)) := by
  have hsc : UpperSemicontinuousOn (fun x : S.fibre t => u x) univ :=
    hu.1.comp continuous_subtypeVal.continuousOn (fun x _ => x.property)
  exact aemeasurable_restrict_of_measurable_subtype
    (S.continuous.measurable (measurableSet_singleton _))
    (upperSemicontinuousOn_univ_iff.mp hsc).measurable

theorem measurable_ereal_abs : Measurable EReal.abs := by
  apply EReal.measurable_of_measurable_real
  simp_rw [EReal.abs_def]
  exact ENNReal.measurable_ofReal.comp (show Continuous (fun x : ℝ => |x|) from continuous_id.abs).measurable

namespace Polydisc

variable (P : S.Polydisc)

omit [MeasurableSpace X] [BorelSpace X] in
/-- For a single branch the independent polar projection is the identity. -/
theorem cartesianFibre_eq_logParam (hp : P.p = 0) (s : ℂ) :
    (cartesianFibre s : LogSpace P.p P.q → _) = logParam s := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  funext z
  have h : polarProjection z = z := Prod.ext (Subsingleton.elim _ _) rfl
  simpa only [h] using cartesianFibre_polarProjection s z

omit [MeasurableSpace X] [BorelSpace X] in
theorem regularDomain_measurable (hp : P.p = 0) (t : ℂ) :
    MeasurableSet (P.regularDomain t) := by
  unfold regularDomain
  rw [P.cartesianFibre_eq_logParam hp]
  exact (isOpen_lt (continuous_logParam _).norm continuous_const).measurableSet

omit [MeasurableSpace X] [BorelSpace X] in
theorem regularDomain_mapsTo (t : ℂ) :
    MapsTo (cartesianFibre (t / P.a)) (P.regularDomain t) (closedBall 0 1) :=
  fun _ hz => mem_closedBall_zero_iff.mpr
    (le_trans (le_of_lt hz) (by norm_num : (1 : ℝ) / 2 ≤ 1))

omit [MeasurableSpace X] [BorelSpace X] in
theorem regularDomain_subset_scale (hp : P.p = 0) (t : ℂ)
    (hT : 1 ≤ logLength (t / P.a)) :
    P.regularDomain t ⊆ marginScale P.q (logLength (t / P.a)) 1 (1 / 2) 0
      (0 : Fin P.p → ℝ) := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  intro z hz
  refine ⟨?_, fun j => isEmptyElim j, ?_⟩
  · rintro (_|j)
    · simp [hT]
    · exact isEmptyElim j
  · exact (norm_snd_le (cartesianFibre (t / P.a) z)).trans (le_of_lt hz)

/-- Comparing graph measures by the maximum of a fixed density on the
closed unit polydisc gives a uniform local integral inequality. -/
theorem regularMeasure_bound (hp : P.p = 0)
    {g : Ambient P.p P.q → ℝ} (hg : ContinuousOn g (closedBall 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ f : X → ℝ≥0∞,
      AEMeasurable f (P.regularMeasure g t) →
      (∫⁻ x, f x ∂P.regularMeasure g t) ≤ ENNReal.ofReal C *
        ∫⁻ z in P.regularDomain t, f (P.param t z) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hg
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro t f hf
  let ν := (volume : Measure (LogSpace P.p P.q)).restrict (P.regularDomain t)
  let w := fun z => ENNReal.ofReal (g (cartesianFibre (t / P.a) z))
  have hc : Continuous (cartesianFibre (t / P.a) : LogSpace P.p P.q → _) :=
    (P.cartesianFibre_eq_logParam hp _).symm ▸ continuous_logParam _
  have ha : AEMeasurable (P.param t) ν :=
    ((P.map.continuousOn.mono P.source).comp hc.continuousOn
      (P.regularDomain_mapsTo t)).aemeasurable (P.regularDomain_measurable hp t)
  have hle : ν.withDensity w ≤ ENNReal.ofReal (max 1 C) • ν := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := volume) (P.regularDomain_measurable hp t)] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      ((hC _ (P.regularDomain_mapsTo t hz)).trans (le_max_right _ _)))
  unfold regularMeasure at hf ⊢
  rw [lintegral_map' hf (ha.mono_ac (withDensity_absolutelyContinuous ν w))]
  exact (lintegral_mono' hle le_rfl).trans_eq (lintegral_smul_measure _ _)

end Polydisc

/-- One-branch specialization of Li's scale estimates. The chart,
density and potential frame are fixed before the fibre parameter.
There is no logarithmic volume factor on this locus. -/
theorem RegularVolume.uniform_polydisc (hμ : S.RegularVolume μ) (P : S.Polydisc)
    (hP : P.Framed) (hp : P.p = 0) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ β ≤ α, (∫⁻ x in S.fibre t ∩ P.small, (u x).abs ∂μ t) ≤ ENNReal.ofReal A ∧
        (∫⁻ x in S.fibre t ∩ P.small, Skoda.exponentialWeight β (u x) ∂μ t) ≤
          ENNReal.ofReal A := by
  obtain ⟨g, hg, _, he⟩ := hμ P hP hp
  obtain ⟨C, hC, hvol⟩ := P.regularMeasure_bound hp hg
  obtain ⟨V, hV, hm⟩ := hP
  let c := P.toChart V hm
  have hc : c ∈ S.model.atlas := P.mem_atlas hV hm
  obtain ⟨α, A, hα, hA, hest⟩ := S.model.uniform_marginScale hc zero_lt_one
    (by norm_num : (1 : ℝ) / 2 < 1) (le_refl 0)
  refine ⟨α, C * A, hα, mul_pos hC hA, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he, hest, c.eventually_length 1] with t ht he he' hT
  intro u hu β hβ
  let : IsEmpty (Fin c.p) := by change IsEmpty (Fin P.p); rw [hp]; infer_instance
  have hr : ∀ j, 0 ≤ depth (c.length t) (0 : Fin c.p → ℝ) j := by
    rintro (_|j)
    · simpa using zero_le_one.trans hT.1
    · exact isEmptyElim j
  obtain ⟨h₁, h₂⟩ := he' u (hu.model ht) β hβ 0 hr
  have heq : P.param t = c.lift t := by
    unfold Polydisc.param
    rw [P.cartesianFibre_eq_logParam hp]
    rfl
  have bound (f : EReal → ℝ≥0∞) (hf : Measurable f)
      (hi : (∫⁻ z in marginScale c.q (c.length t) 1 (1 / 2) 0 (0 : Fin c.p → ℝ),
        f (u (c.lift t z))) ≤ ENNReal.ofReal A) :
      (∫⁻ x in S.fibre t ∩ P.small, f (u x) ∂μ t) ≤ ENNReal.ofReal (C * A) := by
    have hf' : AEMeasurable (f ∘ u) ((μ t).restrict (S.fibre t ∩ P.small)) :=
      (hf.comp_aemeasurable (hu.aemeasurable (μ t))).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    rw [he] at hf' ⊢
    apply (hvol t _ hf').trans
    rw [heq, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right ((lintegral_mono_set (P.regularDomain_subset_scale hp t hT.1)).trans
      hi) _
  exact ⟨bound _ measurable_ereal_abs h₁,
    bound _ (Skoda.continuous_exponentialWeight β).measurable h₂⟩

/-- Sum local estimates over finitely many regular charts, allowing
overlap. Both constants and the exponent are uniform for the collection. -/
theorem RegularVolume.uniform_union (hμ : S.RegularVolume μ) (s : Finset S.Polydisc)
    (hs : ∀ P ∈ s, P.Framed ∧ P.p = 0) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ β ≤ α, (∫⁻ x in S.fibre t ∩ ⋃ P ∈ s, P.small, (u x).abs ∂μ t) ≤ ENNReal.ofReal A ∧
        (∫⁻ x in S.fibre t ∩ ⋃ P ∈ s, P.small, Skoda.exponentialWeight β (u x) ∂μ t) ≤
          ENNReal.ofReal A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun t u _ β _ => ?_⟩
    simp
  | @insert P s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨α, A, hα, hA, h⟩ := hμ.uniform_polydisc P hs.1.1 hs.1.2
    obtain ⟨γ, B, hγ, hB, h'⟩ := ih hs.2
    refine ⟨min α γ, A + B, lt_min hα hγ, add_pos hA hB, ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro u hu β hβ
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, ENNReal.ofReal_add hA.le hB.le]
    obtain ⟨h₁, h₂⟩ := ht u hu β (le_min_iff.mp hβ).1
    obtain ⟨h₃, h₄⟩ := ht' u hu β (le_min_iff.mp hβ).2
    exact ⟨(lintegral_union_le _ _ _).trans (add_le_add h₁ h₃),
      (lintegral_union_le _ _ _).trans (add_le_add h₂ h₄)⟩

variable [Fintype I] {ρ : Finset I → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
/-- The regular regions are covered simultaneously by the one-branch
charts in the finite adapted cover. -/
theorem AdaptedRadii.regular_cover (hρ : S.AdaptedRadii ρ) :
    ∃ s : Finset S.Polydisc, (∀ P ∈ s, P.Framed ∧ P.p = 0) ∧
      ∀ i, S.region ρ {i} ⊆ ⋃ P ∈ s, P.small := by
  classical
  obtain ⟨s, hs, hreg, _⟩ := hρ.exists_finite
  refine ⟨s.filter (fun P => P.p = 0), ?_, ?_⟩
  · intro P hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    exact ⟨hs P hm, he⟩
  intro i x hx
  obtain ⟨P, hp, h⟩ := mem_iUnion₂.mp (hreg {i} (S.singleton_mem_strata i) hx)
  obtain ⟨he, hpx⟩ := mem_iUnion.mp h
  have h0 : P.p = 0 := by
    simpa [Polydisc.labels] using congrArg Finset.card he
  exact mem_iUnion₂.mpr ⟨P, Finset.mem_filter.mpr ⟨hp, h0⟩, hpx.1⟩

/-- Li (3), integral estimates on the regular strata. The same
constants work for every branch, potential and small nonzero fibre. -/
theorem RegularVolume.uniform_regions (hμ : S.RegularVolume μ) (hρ : S.AdaptedRadii ρ) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ i, (∫⁻ x in S.fibre t ∩ S.region ρ {i}, (u x).abs ∂μ t) ≤ ENNReal.ofReal A ∧
        (∫⁻ x in S.fibre t ∩ S.region ρ {i}, Skoda.exponentialWeight α (u x) ∂μ t) ≤
          ENNReal.ofReal A := by
  obtain ⟨s, hs, hcov⟩ := hρ.regular_cover
  obtain ⟨α, A, hα, hA, h⟩ := hμ.uniform_union s hs
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [h] with t ht
  intro u hu i
  have hsub := inter_subset_inter_right (S.fibre t) (hcov i)
  obtain ⟨h₁, h₂⟩ := ht u hu α le_rfl
  exact ⟨(lintegral_mono_set hsub).trans h₁, (lintegral_mono_set hsub).trans h₂⟩

end UniformSkoda.Snc.Family
