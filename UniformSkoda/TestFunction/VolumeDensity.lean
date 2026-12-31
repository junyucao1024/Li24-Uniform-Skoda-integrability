module

public import UniformSkoda.TestFunction.VolumeMatrix
public import UniformSkoda.TestFunction.VolumeTransition
public import UniformSkoda.Forms.Gluing

/-!
# Local Hermitian volume on a smooth fibre

Li §2.1. In dimension `n = d - 1`, the top wedge of the restricted
metric has density `2^n n! det(Jᴴ G J)` in the ordered coordinates.
The graph differential `J` has full rank. The Jacobian identity makes
these densities compatible on every overlap, including different
numbers of local branches of the central divisor.
-/

public section
noncomputable section

open Set Metric Matrix UniformSkoda.TestFunction
open scoped ComplexOrder

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}

namespace Polydisc

variable (P : S.Polydisc)

/-- Differential of the fibre graph in ambient coordinates. -/
@[expose] def graphLinear (t : ℂ) (z : Fin (d - 1) → ℂ) :
    (Fin (d - 1) → ℂ) →ₗ[ℂ] (Option (Fin P.p) ⊕ Fin P.q → ℂ) :=
  coords.comp (fderiv ℂ (P.graph t) z).toLinearMap

theorem graphLinear_injective {t : ℂ} {z} (hz : z ∈ P.graphDomain t) :
    Function.Injective (P.graphLinear t z) :=
  coords_injective.comp (P.fderiv_graph_injective hz)

theorem continuousOn_graphLinear_apply (t : ℂ) (v : Fin (d - 1) → ℂ) :
    ContinuousOn (fun z => P.graphLinear t z v) (P.graphDomain t) :=
  coords.continuous_of_finiteDimensional.comp_continuousOn
    ((P.continuousOn_fderiv_graph t).clm_apply continuousOn_const)

end Polydisc

namespace AmbientMetric

variable (G : S.AmbientMetric) (P R : S.Polydisc)

/-- Matrix of the restricted metric in ordered independent coordinates. -/
@[expose] def graphGram (t : ℂ) (z : Fin (d - 1) → ℂ) :
    Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ :=
  pullGram (G.gram P (P.graph t z)) (P.graphLinear t z)

theorem graphGram_posDef {t : ℂ} {z} (hz : z ∈ P.graphDomain t) :
    (G.graphGram P t z).PosDef :=
  pullGram_posDef (G.positive P _ (ball_subset_closedBall (P.graph_mem hz)))
    (P.graphLinear_injective hz)

theorem continuousOn_graphGram (t : ℂ) :
    ContinuousOn (G.graphGram P t) (P.graphDomain t) := by
  have h := (G.continuous P).comp (P.continuousOn_graph t)
    (fun _ hz => ball_subset_closedBall (P.graph_mem hz))
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_pullGram (L := fun z : P.graphDomain t => P.graphLinear t z.val)
      h.domRestrict (fun v => (P.continuousOn_graphLinear_apply t v).domRestrict))

/-- Density of the top wedge with respect to Euclidean Lebesgue measure. -/
@[expose] def graphDensity (t : ℂ) (z : Fin (d - 1) → ℂ) : ℝ :=
  (2 : ℝ) ^ (d - 1) * (d - 1).factorial * (G.graphGram P t z).det.re

theorem graphDensity_pos {t : ℂ} {z} (hz : z ∈ P.graphDomain t) :
    0 < G.graphDensity P t z :=
  mul_pos (by positivity) (Complex.pos_iff.mp (G.graphGram_posDef P hz).det_pos).1

theorem continuousOn_graphDensity (t : ℂ) :
    ContinuousOn (G.graphDensity P t) (P.graphDomain t) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_const.mul (G.continuousOn_graphGram P t).domRestrict.matrix_det.re)

/-- The actual overlap law for the two real densities. -/
theorem graphDensity_change {t : ℂ} (ht : t ≠ 0) {z w} (hz : z ∈ P.graphDomain t)
    (hw : w ∈ R.graphDomain t) (he : R.graphParam t w = P.graphParam t z) :
    G.graphDensity P t z =
      G.graphDensity R t w * |(fderiv ℝ (P.graphTransition R t) z).det| := by
  rw [real_det_complex (P.analyticAt_graphTransition R hz hw he).differentiableAt,
    abs_of_nonneg (sq_nonneg _), graphDensity, graphDensity, mul_assoc _ _ (_ ^ 2)]
  congr 1
  refine pullGram_change (M := (fderiv ℂ (P.graphTransition R t) z).toLinearMap) ?_
  intro v u
  simp only [Polydisc.graphLinear, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    P.graphTransition_fderiv R hz hw he ht]
  exact G.overlap P R _ _ (P.graph_mem hz) (R.graph_mem hw) he _ _

/-- Store the positive square root in the coefficient field of a
`VolumeChart`. Only its squared norm enters the gluing theorem. -/
@[expose] def volumeChart (t : ℂ) : VolumeChart X (d - 1) where
  U := P.graphDomain t
  isOpen := P.isOpen_graphDomain t
  map := P.graphParam t
  continuous := P.continuousOn_graphParam t
  inj := P.injOn_graphParam t
  g := fun z => Complex.ofReal (Real.sqrt (G.graphDensity P t z))
  continuous_g := Complex.continuous_ofReal.comp_continuousOn
    (G.continuousOn_graphDensity P t).sqrt
  ne := fun _ hz => Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (G.graphDensity_pos P hz)).ne'

theorem volumeChart_norm_sq {t : ℂ} {z} (hz : z ∈ P.graphDomain t) :
    ‖(G.volumeChart P t).g z‖ ^ 2 = G.graphDensity P t z := by
  change ‖Complex.ofReal (Real.sqrt (G.graphDensity P t z))‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (G.graphDensity_pos P hz).le]

theorem volumeChart_compatible {t : ℂ} (ht : t ≠ 0) :
    (G.volumeChart P t).Compatible (G.volumeChart R t) := by
  refine ⟨P.graphTransition R t, ?_⟩
  rintro z ⟨hz, w, hw, he⟩
  have he' := P.graphTransition_eq R hz hw he
  rw [he']
  refine ⟨hw, he, (P.analyticAt_graphTransition R hz hw he).differentiableAt, ?_⟩
  rw [G.volumeChart_norm_sq P hz, G.volumeChart_norm_sq R hw]
  exact G.graphDensity_change P R ht hz hw he

end AmbientMetric
end UniformSkoda.Snc.Family
