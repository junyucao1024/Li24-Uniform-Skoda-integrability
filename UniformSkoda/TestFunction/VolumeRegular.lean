module

public import UniformSkoda.TestFunction.VolumeAtlas
public import UniformSkoda.TestFunction.NeighbourVolume

/-!
# Reduction of the graph density to the transverse minor

On a one-branch chart the first coordinate is constant on each fibre.
The graph differential simply includes the transverse directions.
Consequently the full graph formula gives the regular volume used
in the neighbouring stratum estimate of Lemma 2.1.
-/

public section
noncomputable section

open Set Metric Matrix MeasureTheory UniformSkoda.TestFunction
open scoped ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}

namespace Polydisc

variable (P : S.Polydisc)

/-- In the absence of independent divisorial variables, the transverse
coordinates index the whole fibre. -/
@[expose] def regularIndex (hp : P.p = 0) : Fin P.q ≃ Fin (d - 1) :=
  Equiv.ofBijective (fun j => independentIndex P.graphDim (.inr j)) (by
    let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
    refine ⟨(independentIndex P.graphDim).injective.comp Sum.inr_injective, ?_⟩
    intro i
    obtain ⟨j, rfl⟩ := (independentIndex P.graphDim).surjective i
    cases j with
    | inl k => exact isEmptyElim k
    | inr k => exact ⟨k, rfl⟩)

/-- The differential of a one-branch graph is independent of the base point. -/
theorem fderiv_graph_regular (hp : P.p = 0) (t : ℂ) (z v : Fin (d - 1) → ℂ) :
    fderiv ℂ (P.graph t) z v = (0, ((flatten P.graphDim).symm v).2) := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  let L : (Fin (d - 1) → ℂ) →L[ℂ] Ambient P.p P.q :=
    (ContinuousLinearMap.inr ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (flatten P.graphDim).symm.toContinuousLinearMap)
  have he : P.graph t = fun u => ((fun _ => t / P.a), 0) + L u := by
    funext u
    change cartesianFibre (t / P.a) _ =
      ((fun _ => t / P.a), 0) + (0, ((flatten P.graphDim).symm u).2)
    apply Prod.ext
    · funext i
      cases i with
      | none => simp [cartesianFibre]
      | some j => exact isEmptyElim j
    · exact (zero_add _).symm
  rw [he, fderiv_const_add, L.fderiv]
  rfl

/-- Coordinate unit vectors map to the corresponding transverse vectors. -/
theorem graphLinear_regular_single (hp : P.p = 0) (t : ℂ) (z : Fin (d - 1) → ℂ)
    (j : Fin P.q) :
    P.graphLinear t z (Pi.single (P.regularIndex hp j) 1) = Pi.single (Sum.inr j) 1 := by
  simp only [graphLinear, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    P.fderiv_graph_regular hp]
  funext i
  cases i with
  | inl k => simp
  | inr k =>
    rw [coords_inr]
    have he (u : Fin (d - 1) → ℂ) :
        ((flatten P.graphDim).symm u).2 k = u (P.regularIndex hp k) := by
      rw [← flatten_inr P.graphDim, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [he]
    simp [Pi.single_apply]

theorem regularDomain_subset_independentDomain (hp : P.p = 0) (t : ℂ) :
    P.regularDomain t ⊆ independentDomain P.p P.q (t / P.a) := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  exact fun _ hz => ⟨fun j => isEmptyElim j, mem_ball_zero_iff.mpr
    (lt_trans hz (by norm_num : (1 : ℝ) / 2 < 1))⟩

theorem image_regularDomain (hp : P.p = 0) {t : ℂ} (ht : t ≠ 0) :
    P.param t '' P.regularDomain t = S.fibre t ∩ P.small := by
  refine Subset.antisymm (P.regularDomain_param hp t).image_subset ?_
  rintro x ⟨hx, w, hw, rfl⟩
  have hb := ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1) hw
  have he := (P.graph_recover ht hb hx).2
  refine ⟨(flatten P.graphDim).symm (P.graphProjection w), ?_, congrArg P.map he⟩
  change ‖P.graph t (P.graphProjection w)‖ < 1 / 2
  rw [he]
  exact mem_ball_zero_iff.mp hw

end Polydisc

namespace AmbientMetric

variable (G : S.AmbientMetric) (P : S.Polydisc)

theorem graphGram_regular (hp : P.p = 0) (t : ℂ) (z : Fin (d - 1) → ℂ) :
    (G.graphGram P t z).submatrix (P.regularIndex hp) (P.regularIndex hp) =
      (G.gram P (P.graph t z)).submatrix Sum.inr Sum.inr := by
  ext i j
  rw [submatrix_apply, graphGram, pullGram_apply, P.graphLinear_regular_single hp,
    P.graphLinear_regular_single hp, Pi.star_single, star_one, Matrix.mulVec_single_one,
    single_dotProduct, one_mul]
  rfl

theorem graphDensity_regular (hp : P.p = 0) (t : ℂ) (z : Fin (d - 1) → ℂ) :
    G.graphDensity P t z = P.transverseDensity (G.gram P (P.graph t z)) := by
  have hq : P.q = d - 1 := by have := P.graphDim; omega
  rw [graphDensity, ← det_submatrix_equiv_self (P.regularIndex hp),
    G.graphGram_regular P hp, Polydisc.transverseDensity]
  simp only [hq]

theorem paramDensity_regular (hp : P.p = 0) (t : ℂ) (z : LogSpace P.p P.q) :
    G.paramDensity P t z =
      P.transverseDensity (G.gram P (cartesianFibre (t / P.a) z)) := by
  rw [paramDensity, G.graphDensity_regular P hp]
  simp only [Polydisc.graph, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

variable [MeasurableSpace X] [BorelSpace X]

/-- The measure supplied by the gluing theorem has exactly the
one-branch formula, with the very same ambient metric. -/
theorem IsVolumeAt.restrict_regular {G : S.AmbientMetric} {t : ℂ} {μ : Measure X}
    (hμ : G.IsVolumeAt t μ) (P : S.Polydisc) (hp : P.p = 0) (ht : t ≠ 0) :
    μ.restrict (S.fibre t ∩ P.small) = P.regularMeasure (P.transverseDensity ∘ G.gram P) t := by
  rw [← P.image_regularDomain hp ht, hμ.restrict_param P (P.regularDomain_measurable hp t)
    (P.regularDomain_subset_independentDomain hp t)]
  simp only [G.paramDensity_regular P hp, Polydisc.regularMeasure, Function.comp_apply]

end AmbientMetric
end UniformSkoda.Snc.Family
