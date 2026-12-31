module

public import UniformSkoda.Snc.Potential
public import UniformSkoda.Snc.Strata
public import UniformSkoda.WeightedBasePartial
public import UniformSkoda.WeightedFlatten

/-!
# Smooth fibre charts in a fixed coordinate space

Solving the monomial equation for the first coordinate parametrizes
the whole open polydisc on a nonzero fibre. The remaining coordinates
are put in the same order as for the relative canonical density.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology ContDiff

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc)

theorem graphDim : P.p + P.q = d - 1 := by
  have := P.dim
  omega

/-- Drop the dependent coordinate and order the remaining coordinates. -/
@[expose] def graphProjection : Ambient P.p P.q →L[ℂ] (Fin (d - 1) → ℂ) :=
  (flatten P.graphDim).toContinuousLinearMap.comp (independentProjectionCLM _ _)

/-- Graph of the product equation in ordered independent coordinates. -/
@[expose] def graph (t : ℂ) : (Fin (d - 1) → ℂ) → Ambient P.p P.q :=
  cartesianFibre (t / P.a) ∘ (flatten P.graphDim).symm

/-- The full open domain of the graph in the unit polydisc. -/
@[expose] def graphDomain (t : ℂ) : Set (Fin (d - 1) → ℂ) :=
  (flatten P.graphDim).symm ⁻¹' independentDomain P.p P.q (t / P.a)

/-- Independent parametrization in the original total space. -/
@[expose] def graphParam (t : ℂ) : (Fin (d - 1) → ℂ) → X :=
  P.map ∘ P.graph t

variable {t : ℂ} {z : Fin (d - 1) → ℂ}

theorem isOpen_graphDomain (t : ℂ) : IsOpen (P.graphDomain t) :=
  (isOpen_independentDomain _ _ _).preimage (flatten P.graphDim).symm.continuous

theorem graph_mem (hz : z ∈ P.graphDomain t) : P.graph t z ∈ ball 0 1 := hz.2

theorem analyticAt_graph (hz : z ∈ P.graphDomain t) :
    AnalyticAt ℂ (P.graph t) z :=
  (analyticAt_cartesianFibre (t / P.a) hz.1).comp ((flatten P.graphDim).symm.analyticAt z)

theorem continuousOn_graph (t : ℂ) : ContinuousOn (P.graph t) (P.graphDomain t) :=
  fun _ hz => (P.analyticAt_graph hz).continuousAt.continuousWithinAt

theorem continuousOn_fderiv_graph (t : ℂ) :
    ContinuousOn (fderiv ℂ (P.graph t)) (P.graphDomain t) := by
  intro z hz
  have h : ContDiffAt ℂ 1 (P.graph t) z := (P.analyticAt_graph hz).contDiffAt
  exact (h.continuousAt_fderiv one_ne_zero).continuousWithinAt

@[simp] theorem graphProjection_graph (t : ℂ) (z : Fin (d - 1) → ℂ) :
    P.graphProjection (P.graph t z) = z :=
  (flatten P.graphDim).apply_symm_apply z

/-- The graph differential has a linear left inverse in every chart. -/
theorem graphProjection_fderiv_graph (hz : z ∈ P.graphDomain t) (v : Fin (d - 1) → ℂ) :
    P.graphProjection (fderiv ℂ (P.graph t) z v) = v := by
  have he : P.graphProjection ∘ P.graph t = id := funext (P.graphProjection_graph t)
  have hf := congrArg (fun f => fderiv ℂ f z) he
  rw [fderiv_comp z P.graphProjection.differentiableAt
    (P.analyticAt_graph hz).differentiableAt, P.graphProjection.fderiv, fderiv_id] at hf
  exact congrArg (fun L => L v) hf

theorem fderiv_graph_injective (hz : z ∈ P.graphDomain t) :
    Function.Injective (fderiv ℂ (P.graph t) z) :=
  (show Function.LeftInverse P.graphProjection (fderiv ℂ (P.graph t) z)
    from P.graphProjection_fderiv_graph hz).injective

/-- Every point of the punctured fibre in the chart lies on the graph. -/
theorem graph_recover (ht : t ≠ 0) {w : Ambient P.p P.q} (hw : w ∈ ball 0 1)
    (hπ : P.map w ∈ S.fibre t) :
    P.graphProjection w ∈ P.graphDomain t ∧ P.graph t (P.graphProjection w) = w := by
  have hm : w ∈ cartesianFibre (t / P.a) '' independentDomain P.p P.q (t / P.a) := by
    rw [cartesianFibre_image_independentDomain _ _ (div_ne_zero ht P.a_ne)]
    refine ⟨hw, (eq_div_iff P.a_ne).mpr ?_⟩
    rw [mul_comm, ← P.equation _ (ball_subset_closedBall hw)]
    exact hπ
  obtain ⟨v, hv, rfl⟩ := hm
  change (flatten P.graphDim).symm (flatten P.graphDim v) ∈ independentDomain P.p P.q (t / P.a) ∧
    cartesianFibre (t / P.a) ((flatten P.graphDim).symm (flatten P.graphDim v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨hv, rfl⟩

theorem graphParam_mem (hz : z ∈ P.graphDomain t) : P.graphParam t z ∈ S.fibre t :=
  P.param_mem t hz

theorem continuousOn_graphParam (t : ℂ) :
    ContinuousOn (P.graphParam t) (P.graphDomain t) :=
  P.map.continuousOn.comp (P.continuousOn_graph t)
    (fun _ hz => P.source (ball_subset_closedBall (P.graph_mem hz)))

theorem injOn_graphParam (t : ℂ) : InjOn (P.graphParam t) (P.graphDomain t) := by
  intro z hz w hw he
  have h := P.map.injOn (P.source (ball_subset_closedBall (P.graph_mem hz)))
    (P.source (ball_subset_closedBall (P.graph_mem hw))) he
  simpa only [graphProjection_graph] using congrArg P.graphProjection h

theorem graph_target (ht : t ≠ 0) :
    P.graphParam t '' P.graphDomain t = S.fibre t ∩ P.map '' ball 0 1 := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨P.graphParam_mem hz, mem_image_of_mem _ (P.graph_mem hz)⟩
  · rintro ⟨hx, w, hw, rfl⟩
    obtain ⟨hz, he⟩ := P.graph_recover ht hw hx
    exact ⟨_, hz, congrArg P.map he⟩

theorem graph_image_open (ht : t ≠ 0) (V : Set (Fin (d - 1) → ℂ)) (hV : IsOpen V)
    (hs : V ⊆ P.graphDomain t) :
    ∃ W, IsOpen W ∧ P.graphParam t '' V = S.fibre t ∩ W := by
  refine ⟨P.map '' (ball 0 1 ∩ P.graphProjection ⁻¹' V),
    P.map.isOpen_image_of_subset_source
      (isOpen_ball.inter (hV.preimage P.graphProjection.continuous))
      (inter_subset_left.trans (ball_subset_closedBall.trans P.source)), ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨P.graphParam_mem (hs hz), _, ⟨P.graph_mem (hs hz), by
      rwa [mem_preimage, graphProjection_graph]⟩, rfl⟩
  · rintro ⟨hx, w, ⟨hw, hVw⟩, rfl⟩
    exact ⟨_, hVw, congrArg P.map (P.graph_recover ht hw hx).2⟩

end UniformSkoda.Snc.Family.Polydisc
