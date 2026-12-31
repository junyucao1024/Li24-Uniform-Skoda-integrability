module

public import UniformSkoda.TestFunction.NeighbourGeometry
public import UniformSkoda.Snc.RegularVolume

/-!
# A fixed transverse ball of positive volume

In a one-branch chart the transverse coordinates range over a fixed
closed ball for all sufficiently small parameters. The image of this
ball has uniformly positive volume for any strictly positive continuous
density in the ordinary graph coordinates. For a positive definite
ambient Hermitian metric this follows from positivity of the principal
minor on the transverse directions.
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

/-- The fixed transverse ball is chosen strictly inside the smaller chart. -/
@[expose] def regularBall : Set (LogSpace P.p P.q) := closedBall 0 (1 / 4)

/-- Image of the fixed transverse ball in the fibre chart. -/
@[expose] def regularPatch (t : ℂ) : Set X := P.param t '' P.regularBall

theorem eventually_regularBall_subset (hp : P.p = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), P.regularBall ⊆ P.regularDomain t := by
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t / P.a‖ < 1 / 2 :=
    (show ContinuousAt (fun t : ℂ => ‖t / P.a‖) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  filter_upwards [he] with t ht
  intro z hz
  change ‖cartesianFibre (t / P.a) z‖ < 1 / 2
  rw [Prod.norm_def, max_lt_iff, pi_norm_lt_iff (by norm_num)]
  constructor
  · rintro (_ | j)
    · simpa [cartesianFibre, Fintype.prod_empty] using ht
    · exact isEmptyElim j
  · have hz' : ‖z‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hz
    exact ((norm_snd_le z).trans hz').trans_lt (by norm_num)

/-- In the one-branch case the graph has no punctured coordinates. -/
theorem regularDomain_param (hp : P.p = 0) (t : ℂ) :
    MapsTo (P.param t) (P.regularDomain t) (S.fibre t ∩ P.small) := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  intro z hz
  have hw : ‖cartesianFibre (t / P.a) z‖ < 1 / 2 := hz
  exact ⟨P.param_mem t ⟨fun i => isEmptyElim i,
      mem_ball_zero_iff.mpr (hw.trans (by norm_num))⟩,
    mem_image_of_mem P.map (mem_ball_zero_iff.mpr hw)⟩

theorem continuousOn_regularDomain (hp : P.p = 0) (t : ℂ) :
    ContinuousOn (P.param t) (P.regularDomain t) := by
  have hc : Continuous (cartesianFibre (t / P.a) : LogSpace P.p P.q → _) :=
    (P.cartesianFibre_eq_logParam hp _).symm ▸ continuous_logParam _
  exact (P.map.continuousOn.mono P.source).comp hc.continuousOn (P.regularDomain_mapsTo t)

theorem isCompact_regularPatch (hp : P.p = 0) {t : ℂ}
    (ht : P.regularBall ⊆ P.regularDomain t) : IsCompact (P.regularPatch t) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((P.continuousOn_regularDomain hp t).mono ht)

theorem regularPatch_subset (hp : P.p = 0) {t : ℂ} (ht : P.regularBall ⊆ P.regularDomain t) :
    P.regularPatch t ⊆ S.fibre t ∩ P.closedImage := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hf, hs⟩ := P.regularDomain_param hp t (ht hz)
  exact ⟨hf, P.small_subset_closedImage hs⟩

theorem transverseDensity_pos
    {G : Matrix (Option (Fin P.p) ⊕ Fin P.q) (Option (Fin P.p) ⊕ Fin P.q) ℂ}
    (hG : G.PosDef) : 0 < P.transverseDensity G := by
  unfold transverseDensity
  exact mul_pos (by positivity)
    (Complex.pos_iff.mp (hG.submatrix (Sum.inr_injective (α := Option (Fin P.p)))).det_pos).1

end Polydisc

variable [MeasurableSpace X] (S)

/-- Positive continuous volume densities on each framed one-branch chart. -/
@[expose] def PositiveRegularVolume (μ : ℂ → Measure X) : Prop :=
  ∀ P : S.Polydisc, P.Framed → P.p = 0 →
    ∃ g : Ambient P.p P.q → ℝ, ContinuousOn g (closedBall 0 1) ∧
      (∀ w ∈ closedBall 0 1, 0 < g w) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (μ t).restrict (S.fibre t ∩ P.small) = P.regularMeasure g t

/-- The coordinate volume of an ambient positive definite Hermitian form.
Only its restrictions in the one-branch charts enter this condition. -/
@[expose] def PositiveHermitianVolume (μ : ℂ → Measure X) : Prop :=
  ∀ P : S.Polydisc, P.Framed → P.p = 0 →
    ∃ G : Ambient P.p P.q → Matrix (Option (Fin P.p) ⊕ Fin P.q)
        (Option (Fin P.p) ⊕ Fin P.q) ℂ,
      ContinuousOn G (closedBall 0 1) ∧ (∀ w ∈ closedBall 0 1, (G w).PosDef) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (μ t).restrict (S.fibre t ∩ P.small) =
        P.regularMeasure (P.transverseDensity ∘ G) t

variable {S} {μ : ℂ → Measure X}

theorem PositiveHermitianVolume.hermitianVolume (hμ : S.PositiveHermitianVolume μ) :
    S.HermitianVolume μ := by
  intro P hP hp
  obtain ⟨G, hc, hg, he⟩ := hμ P hP hp
  exact ⟨G, hc, fun w hw => (hg w hw).posSemidef, he⟩

theorem PositiveHermitianVolume.positiveRegularVolume (hμ : S.PositiveHermitianVolume μ) :
    S.PositiveRegularVolume μ := by
  intro P hP hp
  obtain ⟨G, hc, hg, he⟩ := hμ P hP hp
  exact ⟨_, P.continuous_transverseDensity.comp_continuousOn hc,
    fun w hw => P.transverseDensity_pos (hg w hw), he⟩

theorem PositiveRegularVolume.regularVolume (hμ : S.PositiveRegularVolume μ) :
    S.RegularVolume μ := by
  intro P hP hp
  obtain ⟨g, hc, hg, he⟩ := hμ P hP hp
  exact ⟨g, hc, fun w hw => (hg w hw).le, he⟩

variable [BorelSpace X]

namespace Polydisc

variable (P : S.Polydisc)

/-- A positive lower bound on the density gives the same multiple of
the volume of the fixed ball as a lower bound on its image measure. -/
theorem regularMeasure_patch_ge (hp : P.p = 0) {g : Ambient P.p P.q → ℝ} {m : ℝ}
    (hg : ∀ w ∈ closedBall 0 1, m ≤ g w) {t : ℂ} (ht : P.regularBall ⊆ P.regularDomain t) :
    ENNReal.ofReal m * volume P.regularBall ≤ P.regularMeasure g t (P.regularPatch t) := by
  let ν := (volume : Measure (LogSpace P.p P.q)).restrict (P.regularDomain t)
  let w := fun z => ENNReal.ofReal (g (cartesianFibre (t / P.a) z))
  have hm : AEMeasurable (P.param t) ν :=
    (P.continuousOn_regularDomain hp t).aemeasurable (P.regularDomain_measurable hp t)
  have hle : ENNReal.ofReal m • ν ≤ ν.withDensity w := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := volume) (P.regularDomain_measurable hp t)] with z hz
    exact ENNReal.ofReal_le_ofReal (hg _ (P.regularDomain_mapsTo t hz))
  change _ ≤ Measure.map (P.param t) (ν.withDensity w) _
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous ν w))
    (P.isCompact_regularPatch hp ht).measurableSet]
  calc
    _ = (ENNReal.ofReal m • ν) P.regularBall := by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply
        (show MeasurableSet P.regularBall from measurableSet_closedBall), inter_eq_left.mpr ht]
    _ ≤ (ν.withDensity w) P.regularBall := hle _
    _ ≤ _ := measure_mono (show P.regularBall ⊆ P.param t ⁻¹' P.regularPatch t from
      fun _ hz => mem_image_of_mem _ hz)

end Polydisc

/-- The mass bound is chosen before the fibre parameter. It applies to
the same closed transverse ball on every sufficiently small fibre. -/
theorem PositiveRegularVolume.patch_lower_bound (hμ : S.PositiveRegularVolume μ)
    (P : S.Polydisc) (hP : P.Framed) (hp : P.p = 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal m ≤ μ t (P.regularPatch t) := by
  obtain ⟨g, hc, hg, he⟩ := hμ P hP hp
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hc
  have hv : 0 < volume P.regularBall := measure_closedBall_pos volume _ (by norm_num)
  have hf : volume P.regularBall ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨g x * (volume P.regularBall).toReal,
    mul_pos (hg x hx) (ENNReal.toReal_pos hv.ne' hf), ?_⟩
  filter_upwards [he, eventually_nhdsWithin_of_eventually_nhds (P.eventually_regularBall_subset hp)]
    with t he ht
  rw [ENNReal.ofReal_mul (hg x hx).le, ENNReal.ofReal_toReal hf]
  have hle : P.regularMeasure g t ≤ μ t := he.symm.le.trans Measure.restrict_le_self
  exact (P.regularMeasure_patch_ge hp (fun _ hw => hmin hw) ht).trans (hle _)

end UniformSkoda.Snc.Family
