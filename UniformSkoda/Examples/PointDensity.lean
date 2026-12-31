module

public import UniformSkoda.Examples.PointVolume
import UniformSkoda.WeightedBasePartial

/-!
# Direct evaluation of the graph volume in Li (2)

For the total form `dT` the numerator in the graph density is exactly
the vertical derivative of the parameter. The quotient has norm one,
and the empty product of independent coordinates has volume one.
The unnormalized graph measure is already a point mass.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Point

theorem regularValue_parameter (i : Fin 1) :
    Paper.regularValue chart i (MvPolynomial.C parameter) = Prod.fst := by
  funext y
  rw [Paper.regularValue, ComplexPoint.polynomialPoint_C]
  exact chart.parameter _ (mem_univ _)

theorem regularClass_parameter (i : Fin 1) :
    Paper.regularClass family i (MvPolynomial.C parameter) =
      patchParameter family.polynomial i coord := by
  rw [Paper.regularClass, MvPolynomial.map_C]
  rfl

/-- Every admissible parametrization has a differentiable first coordinate. -/
theorem differentiableAt_fst {a b : ℕ} {f : Ambient a b → ℂ × Projective.Point 1}
    {w : Ambient a b} (hf : Paper.ProjectiveParam f w) :
    DifferentiableAt ℂ (Prod.fst ∘ f) w := by
  obtain ⟨_, i, _, ha, -⟩ := hf
  have he : (fun v : Vec 1 => v i) ∘ (Paper.directAffine i ∘ f) = Prod.fst ∘ f := by
    funext u
    simp [Paper.directAffine]
  rw [← he]
  exact (differentiableAt_apply i _).comp _ ha.differentiableAt

/-- Evaluating `dT` on a tangent vector gives the derivative of the
parameter along that vector. -/
theorem coefficient_eq_partial {a b : ℕ} (h : a + b + 1 = 0 + 1)
    {f : Ambient a b → ℂ × Projective.Point 1} {w : Ambient a b} {c : ℂ}
    (hf : Paper.ProjectiveParam f w) (hc : Paper.HasCoefficient chart volumeForm h f w c) :
    c = basePartial Prod.fst f w := by
  obtain ⟨i, _, x, v, _, hv, he⟩ := hc
  have he' : evalDifferential x v (patchForm i) = c := he
  rw [patchForm_eq, evalDifferential_wedge x v
    (fun _ => patchParameter family.polynomial i coord), Matrix.det_fin_one, Matrix.of_apply] at he'
  have hd := hv (MvPolynomial.C parameter) ⟨0, Nat.zero_lt_succ 0⟩
  rw [regularClass_parameter, regularValue_parameter, ambientBasis_zero] at hd
  rw [basePartial_eq_fderiv (differentiableAt_fst hf)]
  exact he'.symm.trans hd

theorem volume_zeroSpace : volume (univ : Set (LogSpace 0 0)) = 1 := by
  rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
  simp [volume_pi]

/-- In relative dimension zero the graph test is evaluation at its unique point. -/
theorem graphDensityAt_dirac (t : ℂ) {a b : ℕ} (h : a + b + 1 = 0 + 1)
    {f : Ambient a b → ℂ × Projective.Point 1} {V : Set (Ambient a b)} {g : Ambient a b → ℂ}
    (hg : ∀ w ∈ V, g w = basePartial Prod.fst f w) :
    GraphDensityAt (Measure.dirac (t, pt)) Prod.fst t f V g := by
  classical
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  intro U _ σ _ hσ _ ht hn H _
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  have hall := hU.eq_univ
  have he (z : LogSpace 0 0) : f (σ z) = (t, pt) :=
    Prod.ext (ht z (hall.symm ▸ mem_univ z)) (eq_pt _)
  have hm : (t, pt) ∈ (f ∘ σ) '' U := ⟨0, hall.symm ▸ mem_univ _, he _⟩
  have hd (z : LogSpace 0 0) :
      ENNReal.ofReal (‖g (σ z) / basePartial Prod.fst f (σ z)‖ ^ 2) * H (f (σ z)) =
        H (t, pt) := by
    have hz : z ∈ U := hall.symm ▸ mem_univ _
    rw [hg _ (hσ hz), div_self (hn z hz), he z]
    simp
  rw [setLIntegral_dirac, ite_eq_left hm, hall, Measure.restrict_univ]
  simp_rw [hd]
  rw [lintegral_const, volume_zeroSpace, mul_one]

/-- The point mass on the total space satisfies every graph test for the
unnormalized volume of the chosen trivialization. -/
theorem volumeAt_dirac (t : ℂ) (q : ComplexPoint Base) :
    Paper.VolumeAt chart volumeForm t q (Measure.dirac (t, pt)) := by
  constructor
  · rw [fibre_eq]
    simp
  · intro a b h f V g _ _ hf
    exact graphDensityAt_dirac t h fun w hw =>
      coefficient_eq_partial h (hf w hw).2.1 (hf w hw).2.2

theorem projectVolume_dirac (t : ℂ) :
    Paper.projectVolume (Measure.dirac (t, pt)) = Measure.dirac pt := by
  rw [Paper.projectVolume, normalizedMeasure, measure_univ, inv_one, one_smul,
    Measure.map_dirac' measurable_snd]

end UniformSkoda.Examples.Point
