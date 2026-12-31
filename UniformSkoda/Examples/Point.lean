module

public import UniformSkoda.Examples.PointDensity

/-!
# Li, Theorem 1.3 applied to the constant one-point family

All the hypotheses of the theorem are proved for the affine line with
the origin removed and the zero-dimensional projective space. The
uniqueness assertion in the theorem identifies the given graph measure
with the explicit point mass. We also verify that the normalized test
class is nonempty and compute its exponential integral exactly.
-/

public section
noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Point

/-- Apply the general theorem to the actual polynomial family and `dT`. -/
theorem estimate : Paper.Estimate chart 1 volumeForm := by
  let := smooth_line
  exact Paper.theorem_1_3 (n := 0) chart family 1 one_pos smooth rank connected volumeForm

/-- The zero potential passes the Fubini–Study disc tests. -/
theorem normalized_zero (q : ComplexPoint Base) (t : ℂ) :
    Normalized (family.fibre q) 1 t (fun _ => 0) := by
  refine ⟨upperSemicontinuousOn_const, by rw [fibre_eq, image_singleton, sSup_singleton], ?_⟩
  intro U _ g _ v _ _ i hi c r hr hU C _
  have hv (z : ℂ) (hz : z ∈ U) : v z = 1 := by
    funext j
    rw [Subsingleton.elim j i, hi z hz]
    rfl
  have hv' (θ : ℝ) : v (circleMap c r θ) = 1 :=
    hv _ (hU (circleMap_mem_closedBall _ hr.le θ))
  simp_rw [hv', hv c (hU (mem_closedBall_self hr.le))]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

theorem normalized_iff (q : ComplexPoint Base) (t : ℂ) (u : Projective.Point 1 → EReal) :
    Normalized (family.fibre q) 1 t u ↔ u = fun _ => 0 := by
  refine ⟨fun hu => ?_, fun h => h.symm ▸ normalized_zero q t⟩
  have he := hu.2.1
  rw [fibre_eq, image_singleton, sSup_singleton] at he
  exact funext fun x => (congrArg u (eq_pt x)).trans he

theorem integral_eq_one (q : ComplexPoint Base) (t : ℂ) (α : ℝ)
    {u : Projective.Point 1 → EReal} (hu : Normalized (family.fibre q) 1 t u) :
    (∫⁻ x in family.fibre q, Skoda.exponentialWeight α (u x) ∂Measure.dirac pt) = 1 := by
  classical
  rw [(normalized_iff q t u).mp hu, fibre_eq, setLIntegral_dirac]
  simp [Skoda.exponentialWeight]

/-- Identification of the unnormalized and normalized measures from
Theorem 1.3. On this family the integral has the sharp value one for
every positive exponent. -/
theorem estimate_dirac :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      (∀ q : ComplexPoint Base, Paper.Above chart t q ↔ q = chart.away t) ∧
      (∀ ν : Measure (ℂ × Projective.Point 1),
        Paper.VolumeAt chart volumeForm t (chart.away t) ν ↔ ν = Measure.dirac (t, pt)) ∧
      (∀ ν : Measure (ℂ × Projective.Point 1),
        Paper.VolumeAt chart volumeForm t (chart.away t) ν →
        Paper.projectVolume ν = Measure.dirac pt) ∧
      ∀ α : ℝ, 0 < α → ∀ u : Projective.Point 1 → EReal,
        Normalized (family.fibre (chart.away t)) 1 t u →
          (∫⁻ x in family.fibre (chart.away t), Skoda.exponentialWeight α (u x)
            ∂Measure.dirac pt) = 1 := by
  obtain ⟨δ, _, _, hδ, _, _, h⟩ := estimate
  refine ⟨δ, hδ, fun t ht ht' => ?_⟩
  obtain ⟨hU, q, ν, hq, hν, -⟩ := h t ht ht'
  have he : chart.away t = q :=
    (hq _).mp ((Paper.above_iff chart hU (norm_pos_iff.mp ht) _).mpr rfl)
  subst q
  have hvol : Measure.dirac (t, pt) = ν := (hν _).mp (volumeAt_dirac _ _)
  subst ν
  refine ⟨hq, hν, ?_, fun α _ _ hu => integral_eq_one _ _ α hu⟩
  intro μ hμ
  rw [(hν _).mp hμ, projectVolume_dirac]

end UniformSkoda.Examples.Point
