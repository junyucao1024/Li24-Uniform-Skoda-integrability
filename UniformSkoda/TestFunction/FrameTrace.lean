module

public import UniformSkoda.TestFunction.Metric
public import UniformSkoda.TestFunction.Trace
import Mathlib.Tactic

/-!
# Independence of the orthonormal tangent frame

Replace the complex frame by its two real directions per vector.
Given another frame, the two real changes of coordinates are transposes:
one reads off any coefficient from a single polarization identity for
the same squared length. This proves invariance of the trace of every
real bilinear form, applied here to the real Hessian and the square
of the real differential. Neither symmetry of the form nor any local
choice of a continuous frame is needed.
-/

public section
noncomputable section

namespace UniformSkoda.TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n m : ℕ}

private abbrev Directions (n : ℕ) := Fin n ⊕ Fin n

private def directions (e : Fin n → E) : Directions n → E :=
  Sum.elim e (fun i => Complex.I • e i)

private def combine (c : Directions n → ℝ) (i : Fin n) : ℂ :=
  ⟨c (.inl i), c (.inr i)⟩

private theorem directions_sum (e : Fin n → E) (c : Directions n → ℝ) :
    ∑ j, c j • directions e j = ∑ i, combine c i • e i := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (combine c i).re • e i + (combine c i).im • (Complex.I • e i) = _
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul, Complex.re_add_im]

variable {Q : E → ℝ} {T : Submodule ℂ E} {e : Fin n → E} {e' : Fin m → E}

private theorem directions_mem (h : IsFrame Q T e) (i : Directions n) : directions e i ∈ T := by
  cases i with
  | inl j => exact h.mem j
  | inr j => exact T.smul_mem _ (h.mem j)

private theorem directions_span (h : IsFrame Q T e) (v : E) (hv : v ∈ T) :
    ∃ c : Directions n → ℝ, ∑ i, c i • directions e i = v := by
  obtain ⟨a, ha⟩ := h.span v hv
  refine ⟨Sum.elim (fun i => (a i).re) (fun i => (a i).im), ?_⟩
  rw [directions_sum]
  exact ha

private theorem directions_sq (h : IsFrame Q T e) (c : Directions n → ℝ) :
    Q (∑ i, c i • directions e i) = ∑ i, (c i) ^ 2 := by
  rw [directions_sum, h.norm_sq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [combine, sq]

private theorem directions_unit (h : IsFrame Q T e) (i : Directions n) :
    Q (directions e i) = 1 := by
  classical
  simpa [ite_pow] using directions_sq h (fun j => if i = j then 1 else 0)

/-- Polarization recovers a real coefficient from lengths on the plane. -/
private theorem coefficient (h : IsFrame Q T e) {v : E} {c : Directions n → ℝ}
    (hc : ∑ i, c i • directions e i = v) (i : Directions n) :
    Q (v + directions e i) = Q v + (1 + 2 * c i) := by
  classical
  let d := fun j => c j + if i = j then 1 else 0
  have hs : ∑ j, d j • directions e j = v + directions e i := by
    simp [d, add_smul, Finset.sum_add_distrib, hc]
  have hd (j) : d j ^ 2 = c j ^ 2 + if i = j then 1 + 2 * c j else 0 := by
    unfold d
    split <;> ring
  rw [← hs, directions_sq h, ← hc, directions_sq h]
  simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem directions_trace (h : IsFrame Q T e) (h' : IsFrame Q T e')
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ∑ i, B (directions e i) (directions e i) =
      ∑ j, B (directions e' j) (directions e' j) := by
  choose c hc using fun j => directions_span h (directions e' j) (directions_mem h' j)
  choose d hd using fun i => directions_span h' (directions e i) (directions_mem h i)
  have hcd (i j) : d i j = c j i := by
    have h₁ := coefficient h (hc j) i
    have h₂ := coefficient h' (hd i) j
    rw [add_comm, directions_unit h'] at h₁
    rw [directions_unit h] at h₂
    linarith
  calc
    _ = ∑ i, ∑ j, d i j * B (directions e i) (directions e' j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have he := congrArg (B (directions e i)) (hd i)
      simpa only [map_sum, map_smul, smul_eq_mul] using he.symm
    _ = ∑ j, ∑ i, c j i * B (directions e i) (directions e' j) := by
      simp_rw [hcd]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have he := congrArg (B.flip (directions e' j)) (hc j)
      simpa only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply] using he

/-- Trace of a real bilinear form along the two real directions of
each complex frame vector. -/
theorem IsFrame.bilinear_trace_eq (h : IsFrame Q T e) (h' : IsFrame Q T e')
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ∑ i, (B (e i) (e i) + B (Complex.I • e i) (Complex.I • e i)) =
      ∑ j, (B (e' j) (e' j) + B (Complex.I • e' j) (Complex.I • e' j)) := by
  simpa only [Fintype.sum_sum_type, Finset.sum_add_distrib, directions,
    Sum.elim_inl, Sum.elim_inr] using directions_trace h h' B

/-- The unscaled complex Hessian trace is intrinsic to the metric and
the tangent plane. -/
theorem IsFrame.leviTrace_eq (h : IsFrame Q T e) (h' : IsFrame Q T e') (f : E → ℝ) (x : E) :
    leviTrace f x e = leviTrace f x e' :=
  h.bilinear_trace_eq h' (fderiv ℝ (fderiv ℝ f) x)

/-- The real squared gradient norm is independent of the choice of
orthonormal frame as well. -/
theorem IsFrame.frameEnergy_eq (h : IsFrame Q T e) (h' : IsFrame Q T e') (f : E → ℝ) (x : E) :
    frameEnergy f x e = frameEnergy f x e' := by
  simp only [frameEnergy, energy, sq]
  exact h.bilinear_trace_eq h' ((fderiv ℝ f x).smulRight (fderiv ℝ f x))

end UniformSkoda.TestFunction
