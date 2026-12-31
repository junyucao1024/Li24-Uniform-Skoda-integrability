module

public import UniformSkoda.TestFunction.VolumeBoundJacobian

/-!
# Uniform local bounds for the background volume

The ambient point and the columns of the graph differential lie in
a single compact product on the smallest-coordinate piece. Continuity
of the Gram determinant gives a bound before any choice of the fibre
parameter. Finite subadditivity then controls the whole adapted chart.
-/

public section
noncomputable section

open Set Metric Matrix MeasureTheory UniformSkoda.TestFunction
open scoped ENNReal

namespace UniformSkoda.Snc.Family.AmbientMetric

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (G : S.AmbientMetric) (P : S.Polydisc)

/-- Gram matrix evaluated on arbitrary ambient vectors. -/
@[expose] def vectorGram (x : Ambient P.p P.q) (v : Fin (d - 1) → Ambient P.p P.q) :
    Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ :=
  Matrix.of fun i j => star (coords (v i)) ⬝ᵥ (G.gram P x *ᵥ coords (v j))

theorem graphGram_eq_vectorGram (t : ℂ) (z : Fin (d - 1) → ℂ) :
    G.graphGram P t z = G.vectorGram P (P.graph t z)
      (fun i => fderiv ℂ (P.graph t) z (Pi.single i 1)) := by
  ext i j
  exact pullGram_apply _ _ _ _

theorem continuousOn_vectorGram :
    ContinuousOn (Function.uncurry (G.vectorGram P)) (closedBall 0 1) := by
  let K := ↥(closedBall (0 : Ambient P.p P.q × (Fin (d - 1) → Ambient P.p P.q)) 1)
  have hc : Continuous (fun a : K => G.gram P a.val.1) := by
    have hm : MapsTo Prod.fst (closedBall
        (0 : Ambient P.p P.q × (Fin (d - 1) → Ambient P.p P.q)) 1) (closedBall 0 1) :=
      fun u hu => mem_closedBall_zero_iff.mpr ((norm_fst_le u).trans
        (mem_closedBall_zero_iff.mp hu))
    exact ((G.continuous P).comp continuous_fst.continuousOn hm).domRestrict
  have hv (i : Fin (d - 1)) : Continuous (fun a : K => coords (a.val.2 i)) :=
    coords.continuous_of_finiteDimensional.comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal))
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_matrix fun i j => (hv i).star.dotProduct (hc.matrix_mulVec (hv j)))

/-- The bound depends on the matrix field and the chart, uniformly
over the entire closed unit polydisc of points and tangent vectors. -/
theorem exists_vectorGram_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall 0 1, ∀ v : Fin (d - 1) → Ambient P.p P.q,
      (∀ i, ‖v i‖ ≤ 1) →
      (2 : ℝ) ^ (d - 1) * (d - 1).factorial * (G.vectorGram P x v).det.re ≤ C := by
  let F := fun a : Ambient P.p P.q × (Fin (d - 1) → Ambient P.p P.q) =>
    (2 : ℝ) ^ (d - 1) * (d - 1).factorial * (G.vectorGram P a.1 a.2).det.re
  have hc : ContinuousOn F (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_const.mul (G.continuousOn_vectorGram P).domRestrict.matrix_det.re)
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx v hv
  have hm : (x, v) ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨mem_closedBall_zero_iff.mp hx, hv⟩
  exact (le_abs_self (F (x, v))).trans ((hC _ hm).trans (le_max_right _ _))

/-- A uniform density bound after choosing a smallest coordinate. -/
theorem exists_minDomain_density_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ∀ u ∈ P.minDomain t, G.paramDensity P t u ≤ C := by
  obtain ⟨C, hC, hb⟩ := G.exists_vectorGram_bound P
  refine ⟨C, hC, ?_⟩
  intro t ht u hu
  have hz : flatten P.graphDim u ∈ P.graphDomain t := by
    simpa only [Polydisc.graphDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
      using hu.1
  have hmin : ∀ j, ‖(P.graph t (flatten P.graphDim u)).1 none‖ ≤
      ‖(P.graph t (flatten P.graphDim u)).1 (some j)‖ := by
    simp only [Polydisc.graph, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact hu.2
  rw [paramDensity, graphDensity, G.graphGram_eq_vectorGram]
  exact hb _ (ball_subset_closedBall (P.graph_mem hz)) _ (P.norm_fderiv_graph_single_le ht hz hmin)

variable [MeasurableSpace X]

theorem exists_minPatch_bound :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t : ℂ, t ≠ 0 → ∀ μ : Measure X, G.IsVolumeAt t μ →
      μ (P.minPatch t) ≤ B := by
  obtain ⟨C, _, hb⟩ := G.exists_minDomain_density_bound P
  let ν : Measure (LogSpace P.p P.q) := MeasureTheory.volume
  refine ⟨ENNReal.ofReal C * ν (ball 0 1),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top, ?_⟩
  intro t ht μ hμ
  rw [Polydisc.minPatch, hμ.measure_image P (P.measurableSet_minDomain t) inter_subset_left]
  calc
    _ ≤ ∫⁻ _ in P.minDomain t, ENNReal.ofReal C :=
      setLIntegral_mono' (P.measurableSet_minDomain t) fun u hu =>
        ENNReal.ofReal_le_ofReal (hb t ht u hu)
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_mul_right (measure_mono (P.minDomain_subset_ball t)) _

/-- The sum over branch coordinates also works at ties and along
all punctured fibres with the graph integral formula. -/
theorem exists_chart_volume_bound :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t : ℂ, t ≠ 0 → ∀ μ : Measure X, G.IsVolumeAt t μ →
      μ (S.fibre t ∩ P.map '' ball 0 1) ≤ B := by
  choose B hB hb using fun k => G.exists_minPatch_bound (P.swapBranch k)
  refine ⟨∑ k, B k, ENNReal.sum_lt_top.mpr fun k _ => hB k, ?_⟩
  intro t ht μ hμ
  exact (measure_mono (P.subset_iUnion_minPatch ht)).trans
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => hb k t ht μ hμ))

end UniformSkoda.Snc.Family.AmbientMetric
