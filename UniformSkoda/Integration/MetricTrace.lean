module

public import UniformSkoda.TestFunction.Volume
public import UniformSkoda.TestFunction.FibreTrace
public import UniformSkoda.TestFunction.GraphTrace
public import UniformSkoda.Integration.Contraction

/-!
# The intrinsic fibre trace in volume coordinates

Li §2.3, Proposition 2.4. In the very same ordered graph coordinates
used for Hermitian volume, contracting the adjugate against the mixed
Hessian yields the determinant density times the intrinsic trace.
-/

public section
noncomputable section

open Set Metric Matrix UniformSkoda.TestFunction UniformSkoda.Integration
open scoped ComplexOrder ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}

namespace Polydisc

variable (P : S.Polydisc) {t : ℂ} {z : Fin n → ℂ}

/-- Flattening the independent coordinates preserves the tangent range. -/
theorem range_fderiv_graph (ht : t ≠ 0) (hz : z ∈ P.graphDomain t) :
    LinearMap.range (fderiv ℂ (P.graph t) z).toLinearMap = tangent P.a (P.graph t z) := by
  have he : productMap P.a (P.graph t z) = t := productMap_graph P.a_ne t hz.1
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    let e := flatten P.graphDim
    have hd := (analyticAt_cartesianFibre (t / P.a) hz.1).differentiableAt
    change fderiv ℂ (cartesianFibre (t / P.a) ∘ e.symm) z v ∈ _
    rw [fderiv_comp z hd e.symm.differentiableAt, e.symm.fderiv, ContinuousLinearMap.comp_apply]
    exact fderiv_graph_mem he ht (e.symm v)
  · rw [LinearMap.finrank_range_of_inj, finrank_tangent (he.trans_ne ht),
      Module.finrank_pi, Fintype.card_fin]
    · exact P.graphDim.symm
    · exact P.fderiv_graph_injective hz

end Polydisc

namespace AmbientMetric

variable (G : S.AmbientMetric) (P : S.Polydisc) {t : ℂ} {z : Fin n → ℂ}

/-- The Gram matrix defining the volume measures the lengths of exactly
the tangent vectors used to evaluate the intrinsic Levi trace. -/
theorem matrixLength_graphGram (t : ℂ) (z v : Fin n → ℂ) :
    matrixLength (G.graphGram P t z) v =
      G.lengthSq P (P.graph t z) (fderiv ℂ (P.graph t) z v) := by
  rw [graphGram, pullGram, matrixLength, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem frame_of_graph (ht : t ≠ 0) (hz : z ∈ P.graphDomain t)
    {e : Fin n → Fin n → ℂ} (he : IsFrame (matrixLength (G.graphGram P t z)) ⊤ e) :
    IsFrame (G.lengthSq P (P.graph t z)) (tangent P.a (P.graph t z))
      (fun i => fderiv ℂ (P.graph t) z (e i)) := by
  rw [← P.range_fderiv_graph ht hz]
  refine ⟨fun i => ⟨e i, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨c, hc⟩ := he.span v Submodule.mem_top
    refine ⟨c, ?_⟩
    simpa only [map_sum, map_smul, ContinuousLinearMap.coe_coe] using congrArg (fderiv ℂ (P.graph t) z) hc
  · intro c
    simpa only [G.matrixLength_graphGram P, map_sum, map_smul] using he.norm_sq c

theorem fibreTrace_graph (ht : t ≠ 0) (hz : z ∈ P.graphDomain t)
    {e : Fin n → Fin n → ℂ} (he : IsFrame (matrixLength (G.graphGram P t z)) ⊤ e)
    (f : X → ℝ) (hf : ContDiffAt ℝ 2 (f ∘ P.map) (P.graph t z)) :
    G.fibreTrace f (P.graphParam t z) = leviTrace (f ∘ P.graphParam t) z e := by
  exact (G.fibreTrace_eq_on f P (P.graph_mem hz) (G.frame_of_graph P ht hz he) hf).trans
    (leviTrace_comp hf (P.analyticAt_graph hz).contDiffAt e).symm

/-- Trace contraction in the exact coordinates defining the fibre volume. -/
theorem contract_graph (ht : t ≠ 0) (hz : z ∈ P.graphDomain t)
    (f : X → ℝ) (hf : ContDiffAt ℝ 2 (f ∘ P.map) (P.graph t z)) :
    contract (G.graphGram P t z).adjugate (f ∘ P.graphParam t) z =
      (G.graphGram P t z).det.re * G.fibreTrace f (P.graphParam t z) := by
  have hp := G.graphGram_posDef P hz
  obtain ⟨e, he⟩ := (isHermitian_matrixLength hp).exists_frame (n := n) ⊤ (by simp)
  have hσ : ContDiffAt ℂ 2 (P.graph t) z := (P.analyticAt_graph hz).contDiffAt
  rw [G.fibreTrace_graph P ht hz he f hf]
  exact contract_adjugate hp he (hf.comp z (hσ.restrict_scalars ℝ))

/-- A chart-independent smoothness condition suffices. The graph gives
a unitary frame at this point, so the condition is nonvacuous. -/
theorem contract_graph_of_smooth (ht : t ≠ 0) (hz : z ∈ P.graphDomain t)
    (f : X → ℝ) (hf : ∀ F : G.UnitFrame (P.graphParam t z), ContDiffAt ℝ 2 (f ∘ F.chart.map) F.z) :
    contract (G.graphGram P t z).adjugate (f ∘ P.graphParam t) z =
      (G.graphGram P t z).det.re * G.fibreTrace f (P.graphParam t z) := by
  have hπ : S.π (P.map (P.graph t z)) = t := P.graphParam_mem hz
  obtain ⟨e, he⟩ := G.frame_on_chart P (P.graph_mem hz) (hπ.trans_ne ht)
  exact G.contract_graph P ht hz f (hf ⟨P, _, P.graph_mem hz, rfl, e, he⟩)

end AmbientMetric
end UniformSkoda.Snc.Family
