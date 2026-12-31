module

public import UniformSkoda.TransportFS
public import UniformSkoda.TestFunction.Levi

/-!
# Levi form of a Fubini–Study potential

With the real Laplacian convention the curvature of the logarithm of a
squared norm has a factor four. The Cauchy–Schwarz equality case singles
out precisely the radial complex line. In a normalized projective chart
a nonzero tangent vector cannot lie on this line.
-/

public section
noncomputable section

open Filter InnerProductSpace
open scoped Topology ContDiff

namespace UniformSkoda.TestFunction

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem second_norm_sq (x v : H) :
    second (fun y => ‖y‖ ^ 2) x v = 2 * ‖v‖ ^ 2 := by
  let _ := InnerProductSpace.complexToReal (G := H)
  let A : H →L[ℝ] H →L[ℝ] ℝ := 2 • innerSL ℝ
  have h : fderiv ℝ (fun y : H => ‖y‖ ^ 2) = ⇑A := fderiv_norm_sq
  rw [second, h, A.fderiv]
  simp [A, two_smul, two_mul]
  exact congrArg₂ (· + ·) (real_inner_self_eq_norm_sq v) (real_inner_self_eq_norm_sq v)

theorem levi_norm_sq (x v : H) :
    levi (fun y => ‖y‖ ^ 2) x v = 4 * ‖v‖ ^ 2 := by
  rw [levi, second_norm_sq, second_norm_sq, norm_smul, Complex.norm_I]
  ring

theorem energy_norm_sq (x v : H) :
    energy (fun y => ‖y‖ ^ 2) x v = 4 * ‖⟪x, v⟫_ℂ‖ ^ 2 := by
  let _ := InnerProductSpace.complexToReal (G := H)
  simp [energy, fderiv_norm_sq_apply, two_smul, real_inner_eq_re_inner ℂ, inner_smul_right,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The homogeneous expression for the projective metric. -/
theorem levi_log_norm_sq {x : H} (hx : x ≠ 0) (v : H) :
    levi (fun y => Real.log (‖y‖ ^ 2)) x v =
      4 * (‖x‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪x, v⟫_ℂ‖ ^ 2) / (‖x‖ ^ 2) ^ 2 := by
  have hn := norm_ne_zero_iff.mpr hx
  have hl : ContDiffAt ℝ 2 Real.log (‖x‖ ^ 2) :=
    Real.contDiffAt_log.mpr (pow_ne_zero _ hn)
  change levi (Real.log ∘ fun y => ‖y‖ ^ 2) x v = _
  rw [levi_scalar (f := fun y : H => ‖y‖ ^ 2) hl (contDiff_norm_sq ℂ).contDiffAt,
    energy_norm_sq, levi_norm_sq,
    Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem levi_log_norm_sq_nonneg {x : H} (hx : x ≠ 0) (v : H) :
    0 ≤ levi (fun y => Real.log (‖y‖ ^ 2)) x v := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x v) 2
  rw [mul_pow] at h
  rw [levi_log_norm_sq hx]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (sq_nonneg _)

theorem levi_log_norm_sq_pos {x v : H} (hx : x ≠ 0) (hv : ∀ c : ℂ, v ≠ c • x) :
    0 < levi (fun y => Real.log (‖y‖ ^ 2)) x v := by
  have hv₀ : v ≠ 0 := by simpa using hv 0
  have hlt : ‖⟪x, v⟫_ℂ‖ < ‖x‖ * ‖v‖ := by
    refine (norm_inner_le_norm _ _).lt_of_ne ?_
    intro he
    obtain ⟨c, _, hc⟩ := (norm_inner_eq_norm_iff hx hv₀).mp he
    exact hv c hc
  have hs := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hlt
  rw [mul_pow] at hs
  rw [levi_log_norm_sq hx]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hs))
    (pow_pos (pow_pos (norm_pos_iff.mpr hx) _) _)

end Inner

theorem levi_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (a : ℝ) (v : E) :
    levi (fun y => f y / a) x v = levi f x v / a := by
  let φ := fun s : ℝ => s / a
  have hs : ContDiffAt ℝ 2 φ (f x) := contDiffAt_id.div_const a
  have hd : deriv φ = fun _ => 1 / a :=
    funext fun s => ((hasDerivAt_id' s).div_const a).deriv
  change levi (φ ∘ f) x v = _
  rw [levi_scalar hs hf, hd, deriv_const, zero_mul, zero_add, one_div, inv_mul_eq_div]

section Projective

variable {ι : Type*} [Fintype ι] {x v : ι → ℂ} {m : ℕ}

/-- Change from the coordinate sup norm to the Euclidean norm actually
used in the Fubini–Study potential. -/
theorem sectionMass_eq_norm_sq (x : ι → ℂ) :
    sectionMass x = ‖(EuclideanSpace.equiv ι ℂ).symm x‖ ^ 2 :=
  (EuclideanSpace.norm_sq_eq _).symm

theorem contDiffAt_fsPotential {n : WithTop ℕ∞} (m : ℕ) (hx : x ≠ 0) :
    ContDiffAt ℝ n (fsPotential m) x := by
  let e := (EuclideanSpace.equiv ι ℂ).symm
  have hμ : ContDiff ℝ n (sectionMass (I := ι)) := by
    simp only [funext sectionMass_eq_norm_sq]
    exact (e.contDiff.restrict_scalars ℝ).norm_sq ℂ
  exact (hμ.contDiffAt.log (sectionMass_pos hx).ne').div_const _

theorem levi_fsPotential (m : ℕ) (hx : x ≠ 0) (v : ι → ℂ) :
    levi (fsPotential m) x v =
      let e := (EuclideanSpace.equiv ι ℂ).symm
      levi (fun y => Real.log (‖y‖ ^ 2)) (e x) (e v) / m := by
  let e := (EuclideanSpace.equiv ι ℂ).symm
  let g := fun y : EuclideanSpace ℂ ι => Real.log (‖y‖ ^ 2)
  have hn : e x ≠ 0 := e.map_ne_zero_iff.mpr hx
  have hg : ContDiffAt ℝ 2 g (e x) :=
    (contDiff_norm_sq ℂ).contDiffAt.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  have he : ContDiffAt ℂ 2 e x := e.contDiff.contDiffAt
  have h : fsPotential (I := ι) m = fun y => (g ∘ e) y / m := by
    funext y
    rw [fsPotential, sectionMass_eq_norm_sq]
    rfl
  rw [h, levi_div_const (hg.comp x (he.restrict_scalars ℝ)), levi_comp hg he, e.fderiv]
  rfl

theorem levi_fsPotential_nonneg (m : ℕ) (hx : x ≠ 0) (v : ι → ℂ) :
    0 ≤ levi (fsPotential m) x v := by
  rw [levi_fsPotential m hx]
  exact div_nonneg (levi_log_norm_sq_nonneg
    ((EuclideanSpace.equiv ι ℂ).symm.map_ne_zero_iff.mpr hx) _) (Nat.cast_nonneg _)

/-- Strict positivity for tangent vectors to the affine slice `x i = 1`. -/
theorem levi_fsPotential_pos (hm : 0 < m) (i : ι) (hx : x i = 1) (hv : v ≠ 0)
    (hi : v i = 0) : 0 < levi (fsPotential m) x v := by
  have hn : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (congrFun h i))
  let e := (EuclideanSpace.equiv ι ℂ).symm
  rw [levi_fsPotential m hn]
  refine div_pos (levi_log_norm_sq_pos (e.map_ne_zero_iff.mpr hn) ?_) (Nat.cast_pos.mpr hm)
  intro c hc
  have he : v = c • x := e.injective (hc.trans (map_smul e c x).symm)
  have hz : c = 0 := by simpa [hx] using (congrFun he i).symm.trans hi
  exact hv (by simpa [hz] using he)

end Projective

end UniformSkoda.TestFunction
