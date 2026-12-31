module

public import UniformSkoda.TestFunction.VolumeTransition
public import UniformSkoda.Snc.ClassMeasure
public import UniformSkoda.WeightedTransition

/-!
# Logarithmic volume under changes of adapted charts

Li, §2.6, equation (4). On a nonzero fibre the polar density is the
squared norm of the relative form obtained from the ambient coordinate
volume multiplied by the coefficient of the product equation. Thus the
singular factors cancel in the change of coordinates. The remaining
ambient determinant is bounded on the common closed half-polydiscs,
including their central fibres.
-/

public section
noncomputable section

open Set Metric Filter UniformSkoda.TestFunction
open scoped ENNReal Topology

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P R : S.Polydisc)

/-- The complex determinant of the full transition, using the same order
of coordinates as the relative form. -/
@[expose] def transitionDet (x : Ambient P.p P.q) : ℂ :=
  (LinearMap.toMatrix (ambientBasis (congrArg (· + 1) P.graphDim))
    (ambientBasis (congrArg (· + 1) R.graphDim))
    (fderiv ℂ (R.map.symm ∘ P.map) x).toLinearMap).det

private theorem polarDensity_partial {p q : ℕ} (a : ℂ)
    {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0) (s u : ℂ) :
    ENNReal.ofReal (‖u / basePartial id (productMap a) (cartesianFibre s z)‖ ^ 2) =
      ENNReal.ofReal (‖u / a‖ ^ 2) * polarDensity z := by
  have hn : 0 < ‖∏ j, z.1 j‖ := norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ => hz j)
  change ENNReal.ofReal (‖u / verticalDerivative a (cartesianFibre s z)‖ ^ 2) = _
  rw [verticalDerivative_eq]
  change ENNReal.ofReal (‖u / (a * ∏ j, z.1 j)‖ ^ 2) = _
  rw [← div_div, norm_div, div_pow, ENNReal.ofReal_div_of_pos (pow_pos hn _),
    polarDensity_eq_inv hz, div_eq_mul_inv]

/-- The logarithmic density times the real fibre Jacobian is the
source density times a smooth ambient factor. -/
theorem polarDensity_graphTransition_eq {t : ℂ} {z w : Fin (d - 1) → ℂ}
    (hz : z ∈ P.graphDomain t) (hw : w ∈ R.graphDomain t)
    (he : R.graphParam t w = P.graphParam t z) :
    polarDensity ((flatten R.graphDim).symm w) *
        ENNReal.ofReal |(fderiv ℝ (P.graphTransition R t) z).det| =
      ENNReal.ofReal (‖R.a * P.transitionDet R (P.graph t z) / P.a‖ ^ 2) *
        polarDensity ((flatten P.graphDim).symm z) := by
  let x := (flatten P.graphDim).symm z
  let σ : LogSpace P.p P.q → Ambient P.p P.q := cartesianFibre (t / P.a)
  let ϕ := R.map.symm ∘ P.map
  have hϕ : ϕ (σ x) = R.graph t w := P.transition_eq R (P.graph_mem hz) (R.graph_mem hw) he
  have hbase : DifferentiableAt ℂ (id ∘ productMap R.a) (ϕ (σ x)) := by
    unfold productMap
    fun_prop
  have hconst : id ∘ productMap P.a ∘ σ =ᶠ[𝓝 x] fun _ => t := by
    filter_upwards [(isOpen_independentDomain P.p P.q (t / P.a)).eventually_mem
      (show x ∈ independentDomain P.p P.q (t / P.a) from hz)] with y hy
    change P.a * ∏ i, (cartesianFibre (t / P.a) y).1 i = t
    rw [prod_cartesianFibre _ hy.1, mul_div_cancel₀ _ P.a_ne]
  have hr : basePartial id (productMap R.a) (ϕ (σ x)) ≠ 0 := by
    rw [hϕ]
    exact verticalDerivative_ne_zero R.a_ne _ hw.1
  have h := normSq_graph_transition P.graphDim R.graphDim
    (t := id) (f := productMap R.a) (e := productMap P.a) (ϕ := ϕ) (σ := σ)
    (ψ := independentProjection ∘ ϕ ∘ σ) (z := x) hbase
    (analyticAt_transition (P.graph_mem hz) (R.graph_mem hw) he.symm).differentiableAt
    (analyticAt_cartesianFibre (t / P.a) hz.1).differentiableAt
    EventuallyEq.rfl EventuallyEq.rfl hconst
    (P.transition_productMap R (P.graph_mem hz) (R.graph_mem hw) he).symm
    (verticalDerivative_ne_zero P.a_ne _ hz.1) hr
    (u := R.a * P.transitionDet R (P.graph t z)) (v := R.a) rfl
  rw [hϕ, show flatten P.graphDim x = z from (flatten P.graphDim).apply_symm_apply z] at h
  have h' := congrArg ENNReal.ofReal h
  rw [ENNReal.ofReal_mul (sq_nonneg _)] at h'
  change ENNReal.ofReal (‖_ / basePartial id (productMap P.a) (cartesianFibre (t / P.a) x)‖ ^ 2) =
    ENNReal.ofReal (‖R.a / basePartial id (productMap R.a)
      (cartesianFibre (t / R.a) ((flatten R.graphDim).symm w))‖ ^ 2) * _ at h'
  rw [polarDensity_partial P.a hz.1, polarDensity_partial R.a hw.1,
    div_self R.a_ne, norm_one, one_pow, ENNReal.ofReal_one, one_mul] at h'
  exact h'.symm

theorem continuousAt_transitionDet {x : Ambient P.p P.q} {y : Ambient R.p R.q}
    (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) (he : R.map y = P.map x) :
    ContinuousAt (P.transitionDet R) x := by
  have hm : Continuous (fun f : Ambient P.p P.q →L[ℂ] Ambient R.p R.q =>
      LinearMap.toMatrix (ambientBasis (congrArg (· + 1) P.graphDim))
        (ambientBasis (congrArg (· + 1) R.graphDim)) f.toLinearMap) := by
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix_apply]
    exact (continuous_apply i).comp
      ((ambientBasis (congrArg (· + 1) R.graphDim)).continuous_coe_repr.comp
        (continuous_id.clm_apply continuous_const))
  exact hm.matrix_det.continuousAt.comp
    ((P.transition_contDiffAt R hx hy he).continuousAt_fderiv (by norm_num))

/-- Both representatives stay inside compact subsets of their chart
domains. No lower bound on individual coordinate moduli is needed. -/
theorem transitionDet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : Ambient P.p P.q) (1/2),
      ∀ y ∈ closedBall (0 : Ambient R.p R.q) (1/2), R.map y = P.map x →
        ‖R.a * P.transitionDet R x / P.a‖ ^ 2 ≤ C := by
  let K := closedBall (0 : Ambient P.p P.q) (1/2)
  let L := closedBall (0 : Ambient R.p R.q) (1/2)
  have hP : ContinuousOn P.map K :=
    P.map.continuousOn.mono ((closedBall_subset_closedBall (by norm_num)).trans P.source)
  have hR : ContinuousOn R.map L :=
    R.map.continuousOn.mono ((closedBall_subset_closedBall (by norm_num)).trans R.source)
  have hc : IsCompact (K ∩ P.map ⁻¹' (R.map '' L)) := by
    apply (isCompact_closedBall _ _).of_isClosed_subset _ inter_subset_left
    exact hP.preimage_isClosed_of_isClosed isClosed_closedBall
      ((isCompact_closedBall _ _).image_of_continuousOn hR).isClosed
  have hf : ContinuousOn (fun x => R.a * P.transitionDet R x / P.a) (K ∩ P.map ⁻¹' (R.map '' L)) := by
    rintro x ⟨hx, y, hy, he⟩
    have h := P.continuousAt_transitionDet R (closedBall_subset_ball (by norm_num) hx)
      (closedBall_subset_ball (by norm_num) hy) he
    exact ((h.const_mul _).div_const _).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨C ^ 2 + 1, by positivity, fun x hx y hy he => ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (hC x ⟨hx, y, hy, he⟩) 2).trans
    (le_add_of_nonneg_right zero_le_one)

/-- Li (4) on the overlap of two small adapted charts. The constant
depends on the charts and works for every nonzero parameter. -/
theorem polarDensity_graphTransition_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℂ), t ≠ 0 → ∀ (z w : Fin (d - 1) → ℂ),
      z ∈ P.graphDomain t → w ∈ R.graphDomain t →
      ‖P.graph t z‖ < 1 / (2 : ℝ) → ‖R.graph t w‖ < 1 / (2 : ℝ) →
      R.graphParam t w = P.graphParam t z →
      polarDensity ((flatten R.graphDim).symm w) *
          ENNReal.ofReal |(fderiv ℝ (P.graphTransition R t) z).det| ≤
        ENNReal.ofReal C * polarDensity ((flatten P.graphDim).symm z) := by
  obtain ⟨C, hC, h⟩ := P.transitionDet_bound R
  refine ⟨C, hC, fun t _ z w hz hw hx hy he => ?_⟩
  rw [P.polarDensity_graphTransition_eq R hz hw he]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (h _ (mem_closedBall_zero_iff.mpr hx.le) _ (mem_closedBall_zero_iff.mpr hy.le) he)) _

end UniformSkoda.Snc.Family.Polydisc
