module

public import UniformSkoda.Forms.GluingChart
import Mathlib.Tactic

/-!
# The unnormalized measure on a compact fibre

Li §1, (2). A finite subcover of a compact fibre can be disjointed in the
target. On each piece use the chart measure, and sum over the pieces.
The overlap identity gives the chart formula on the entire atlas and proves
uniqueness. Local boundedness on smaller polydiscs gives finite mass.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace UniformSkoda.VolumeChart

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {K : Set Y} {s : Set (VolumeChart Y n)}

/-- It suffices to construct a transition germ at each pair of points
with the same image. Injectivity identifies all such germs with a single
map on the overlap. -/
theorem compatible_of_local {c d : VolumeChart Y n}
    (hloc : ∀ z ∈ c.U, ∀ w ∈ d.U, c.map z = d.map w →
      ∃ φ : (Fin n → ℂ) → (Fin n → ℂ), φ z = w ∧ DifferentiableAt ℂ φ z ∧
        (∀ᶠ x in 𝓝 z, d.map (φ x) = c.map x) ∧
        ‖c.g z‖ ^ 2 = ‖d.g w‖ ^ 2 * |(fderiv ℝ φ z).det|) : c.Compatible d := by
  let ψ := Function.invFunOn d.map d.U ∘ c.map
  refine ⟨ψ, ?_⟩
  rintro z ⟨hz, w, hw, he⟩
  obtain ⟨φ, hφz, hφ, heq, hdet⟩ := hloc z hz w hw he.symm
  have hU : ∀ᶠ x in 𝓝 z, φ x ∈ d.U :=
    hφ.continuousAt.eventually (d.isOpen.eventually_mem (hφz.symm ▸ hw))
  have hagree : ψ =ᶠ[𝓝 z] φ := by
    filter_upwards [heq, hU] with x hx hxu
    rw [show ψ x = Function.invFunOn d.map d.U (c.map x) from rfl, ← hx]
    exact d.inj.leftInvOn_invFunOn hxu
  have hψz := hagree.eq_of_nhds.trans hφz
  refine ⟨hψz.symm ▸ hw, hψz.symm ▸ he, hφ.congr_of_eventuallyEq hagree, ?_⟩
  rwa [hψz, hagree.fderiv_eq]

private theorem Atlas.finite_cover (h : Atlas K s) (hK : IsCompact K) :
    ∃ m : ℕ, ∃ C : Fin m → VolumeChart Y n, (∀ i, C i ∈ s) ∧ ⋃ i, (C i).target = K := by
  classical
  choose W ho he using fun c : s => h.opens c c.property c.val.U c.val.isOpen (Subset.refl _)
  have hcov : K ⊆ ⋃ c, W c := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := h.cover y hy
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, ((he ⟨c, hc⟩) ▸ hyc : y ∈ K ∩ W ⟨c, hc⟩).2⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W ho hcov
  let E := Fintype.equivFin t
  refine ⟨_, fun i => (E.symm i).val.val, fun i => (E.symm i).val.property,
    Subset.antisymm (iUnion_subset fun i => (h.maps _ (E.symm i).val.property).image_subset) ?_⟩
  intro y hy
  obtain ⟨c, hc, hw⟩ := mem_iUnion₂.mp (ht hy)
  refine mem_iUnion.mpr ⟨E ⟨c, hc⟩, ?_⟩
  simp only [E.symm_apply_apply, target]
  exact (he c).symm ▸ (show y ∈ K ∩ W c from ⟨hy, hw⟩)

variable [MeasurableSpace Y] {μ ν : Measure Y}

theorem IsVolume.restrict_self (hμ : IsVolume K s μ) : μ.restrict K = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ.support)

theorem IsVolume.measure_image (hμ : IsVolume K s μ) {c : VolumeChart Y n} (hc : c ∈ s)
    {V} (hV : MeasurableSet V) (hs : V ⊆ c.U) :
    μ (c.map '' V) = ∫⁻ z in V, c.density z := by
  simpa only [setLIntegral_one, mul_one, density] using
    hμ.integral c hc V hV hs (fun _ => 1) measurable_const

/-- A nonempty open coordinate piece has positive mass. -/
theorem IsVolume.measure_target_pos (hμ : IsVolume K s μ) {c : VolumeChart Y n} (hc : c ∈ s)
    (hne : c.U.Nonempty) : 0 < μ c.target := by
  rw [target, hμ.measure_image hc c.isOpen.measurableSet (Subset.refl _)]
  refine pos_iff_ne_zero.mpr fun he => ?_
  have hz := (lintegral_eq_zero_iff' c.density_aemeasurable).mp he
  obtain ⟨z, hzu, hzg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (c.isOpen.measure_pos volume hne).ne' hz
  exact (c.density_pos hzu).ne' hzg

/-- Local finiteness on a relatively compact coordinate ball. -/
theorem IsVolume.measure_image_ball_lt_top (hμ : IsVolume K s μ) {c : VolumeChart Y n}
    (hc : c ∈ s) {z r} (hr : closedBall z r ⊆ c.U) :
    μ (c.map '' ball z r) < ⊤ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (c.continuous_g.mono hr)
  rw [hμ.measure_image hc isOpen_ball.measurableSet (ball_subset_closedBall.trans hr)]
  calc
    _ ≤ ∫⁻ _ in ball z r, ENNReal.ofReal (B ^ 2) := by
      refine setLIntegral_mono' isOpen_ball.measurableSet fun w hw => ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hB w (ball_subset_closedBall hw)) _
    _ < ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem IsVolume.mass_lt_top (hμ : IsVolume K s μ) (h : Atlas K s) (hK : IsCompact K) :
    μ univ < ⊤ := by
  have hloc (y : K) : ∃ W, IsOpen W ∧ y.val ∈ W ∧ μ (K ∩ W) < ⊤ := by
    obtain ⟨c, hc, z, hz, he⟩ := h.cover y y.property
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (c.isOpen.mem_nhds hz)
    obtain ⟨W, hW, heq⟩ := h.opens c hc (ball z r) isOpen_ball (ball_subset_closedBall.trans hsub)
    have hy : y.val ∈ K ∩ W := heq ▸ (show y.val ∈ c.map '' ball z r from
      ⟨z, mem_ball_self hr, he⟩)
    exact ⟨W, hW, hy.2, heq ▸ hμ.measure_image_ball_lt_top hc hsub⟩
  choose W hW hm hlt using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hW
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hm ⟨y, hy⟩⟩)
  have hcov : K ⊆ ⋃ y ∈ t, K ∩ W y := by
    rw [← inter_iUnion₂]
    exact subset_inter (Subset.refl _) ht
  calc
    μ univ = μ K := by rw [← Measure.restrict_apply_univ K, hμ.restrict_self]
    _ ≤ μ (⋃ y ∈ t, K ∩ W y) := measure_mono hcov
    _ ≤ ∑ y ∈ t, μ (K ∩ W y) := measure_biUnion_finset_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun y _ => hlt y

/-- The denominator in (2) is positive and finite on every nonempty
compact fibre admitting these charts. -/
theorem IsVolume.mass (hμ : IsVolume K s μ) (h : Atlas K s) (hK : IsCompact K)
    (hne : K.Nonempty) : 0 < μ univ ∧ μ univ < ⊤ := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨c, hc, z, hz, _⟩ := h.cover y hy
  exact ⟨(hμ.measure_target_pos hc ⟨z, hz⟩).trans_le (measure_mono (subset_univ _)),
    hμ.mass_lt_top h hK⟩

variable [BorelSpace Y]

theorem IsVolume.restrict_target (hμ : IsVolume K s μ) {c : VolumeChart Y n} (hc : c ∈ s) :
    μ.restrict c.target = c.measure := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  exact (hμ.integral c hc c.U c.isOpen.measurableSet (Subset.refl _) f hf).trans
    (c.lintegral_measure f hf).symm

/-- Any two solutions agree on a finite cover and vanish outside it. -/
theorem IsVolume.unique (hμ : IsVolume K s μ) (hν : IsVolume K s ν)
    (h : Atlas K s) (hK : IsCompact K) : μ = ν := by
  obtain ⟨m, C, hc, he⟩ := h.finite_cover hK
  have hrest : μ.restrict (⋃ i, (C i).target) = ν.restrict (⋃ i, (C i).target) :=
    Measure.restrict_iUnion_congr.mpr fun i =>
      (hμ.restrict_target (hc i)).trans (hν.restrict_target (hc i)).symm
  rwa [he, hμ.restrict_self, hν.restrict_self] at hrest

variable [T2Space Y]

/-- A compatible family of charts determines a unique unnormalized
measure. Its integral formula holds on every Borel subset of every chart,
including all charts outside the chosen finite subcover. -/
theorem Atlas.existsUnique_volume (h : Atlas K s) (hK : IsCompact K) :
    ∃! μ : Measure Y, IsVolume K s μ := by
  obtain ⟨m, C, hc, he⟩ := h.finite_cover hK
  let D := disjointed (fun i => (C i).target)
  have hD : ⋃ i, D i = K := iUnion_disjointed.trans he
  have hm (i) : MeasurableSet (D i) := by
    unfold D
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (C i).measurable_target.diff (Finset.measurableSet_biUnion _
      fun j _ => (C j).measurable_target)
  have hd (i) : D i ⊆ (C i).target := disjointed_subset _ _
  have hk (i) : D i ⊆ K := (hd i).trans (h.maps _ (hc i)).image_subset
  let μ := Measure.sum fun i => (C i).measure.restrict (D i)
  have hμK : μ.restrict K = μ := by
    unfold μ
    rw [Measure.restrict_sum _ hK.measurableSet]
    refine congrArg Measure.sum (funext fun i => ?_)
    rw [Measure.restrict_comm hK.measurableSet, Measure.restrict_restrict_of_subset (hk i)]
  have hrest (c : VolumeChart Y n) (hs : c ∈ s) : μ.restrict c.target = c.measure := by
    have hsK : c.measure.restrict K = c.measure := by
      rw [← c.restrict_measure_target, Measure.restrict_comm hK.measurableSet,
        Measure.restrict_restrict_of_subset (show c.target ⊆ K from (h.maps c hs).image_subset)]
    calc
      _ = Measure.sum (fun i => c.measure.restrict (D i)) := by
        unfold μ
        rw [Measure.restrict_sum _ c.measurable_target]
        refine congrArg Measure.sum (funext fun i => ?_)
        rw [Measure.restrict_comm c.measurable_target,
          (h.compatible _ (hc i) c hs).restrict_eq,
          Measure.restrict_restrict_of_subset (hd i)]
      _ = c.measure.restrict K := by
        rw [← Measure.restrict_iUnion (disjoint_disjointed _) hm, hD]
      _ = c.measure := hsK
  have hμ : IsVolume K s μ := by
    constructor
    · rw [← hμK, Measure.restrict_apply hK.measurableSet.compl, compl_inter_self, measure_empty]
    · intro c hs V hV hsub f hf
      have hVt : c.map '' V ⊆ c.target := image_mono hsub
      rw [← Measure.restrict_restrict_of_subset hVt, hrest c hs]
      exact c.lintegral_image hV hsub f hf
  exact ⟨μ, hμ, fun _ hν => hν.unique hμ h hK⟩

end UniformSkoda.VolumeChart
