module

public import UniformSkoda.LogDomain
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# Ordered independent coordinates and their real volume

Li, (1)–(2), §§3.1–3.2. Different charts may have different numbers of
vertical divisors. We identify their independent coordinates with a
single model space in the order used for the ambient form, with the
dependent coordinate deleted. Both identifications preserve Lebesgue
measure. The real Jacobian of a holomorphic transition is the square
of the modulus of its complex determinant.
-/

public section

noncomputable section

open MeasureTheory

namespace UniformSkoda

variable {p q n : ℕ}

/-- Number the independent divisorial and transverse coordinates consecutively. -/
@[expose] def independentIndex (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- Ordered independent coordinates on the common fibre model. -/
@[expose] def flatten (h : p + q = n) : LogSpace p q ≃L[ℂ] (Fin n → ℂ) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin p) (Fin q) (fun _ => ℂ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (independentIndex h))

theorem flatten_inl (h : p + q = n) (z : LogSpace p q) (j : Fin p) :
    flatten h z (independentIndex h (.inl j)) = z.1 j :=
  Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (independentIndex h)
    ((Equiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℂ)).symm z) (.inl j)

theorem flatten_inr (h : p + q = n) (z : LogSpace p q) (j : Fin q) :
    flatten h z (independentIndex h (.inr j)) = z.2 j :=
  Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (independentIndex h)
    ((Equiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℂ)).symm z) (.inr j)

theorem measurePreserving_flatten (h : p + q = n) :
    MeasurePreserving (flatten h) :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℂ) (independentIndex h)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin q => ℂ))

theorem measurePreserving_flatten_symm (h : p + q = n) :
    MeasurePreserving (flatten h).symm :=
  MeasurePreserving.symm (flatten h).toHomeomorph.toMeasurableEquiv (measurePreserving_flatten h)

/-- Real Jacobian of a holomorphic coordinate change, including the singular case. -/
theorem real_det_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → E} {x : E} (hf : DifferentiableAt ℂ f x) :
    (fderiv ℝ f x).det = ‖(fderiv ℂ f x).det‖ ^ 2 := by
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

end UniformSkoda
