module

public import UniformSkoda.Examples.ConicKahlerFS

/-!
# Projective and base contributions in a holomorphic parametrization

The projective potential controls every variation in the normalized
lift. The squared norm of the parameter controls the remaining direction.
If the pair of maps is immersive, their sum has positive Levi form.
Rescaling the lift by a holomorphic unit leaves that form unchanged.
-/

public section
noncomputable section

open Filter
open scoped Topology ContDiff

namespace UniformSkoda.TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] {x v : E} {f f' : E → ι → ℂ} {g a : E → ℂ} {m : ℕ}

/-- Product metric in an arbitrary holomorphic parametrization. -/
@[expose] def fsWithBase (m : ℕ) (f : E → ι → ℂ) (g : E → ℂ) (x : E) : ℝ :=
  fsPotential m (f x) + ‖g x‖ ^ 2

theorem contDiffAt_fsWithBase {n : WithTop ℕ∞} (m : ℕ) (hf : ContDiffAt ℂ n f x)
    (hg : ContDiffAt ℂ n g x) (hn : f x ≠ 0) :
    ContDiffAt ℝ n (fsWithBase m f g) x :=
  ((contDiffAt_fsPotential m hn).comp x (hf.restrict_scalars ℝ)).add
    ((hg.restrict_scalars ℝ).norm_sq ℂ)

theorem levi_fsWithBase (m : ℕ) (hf : ContDiffAt ℂ 2 f x) (hg : ContDiffAt ℂ 2 g x)
    (hn : f x ≠ 0) (v : E) :
    levi (fsWithBase m f g) x v =
      levi (fsPotential m) (f x) (fderiv ℂ f x v) + 4 * ‖fderiv ℂ g x v‖ ^ 2 := by
  have hf' : ContDiffAt ℝ 2 (fsPotential m) (f x) := contDiffAt_fsPotential _ hn
  have hg' : ContDiffAt ℝ 2 (fun z => ‖z‖ ^ 2) (g x) := (contDiff_norm_sq ℂ).contDiffAt
  change levi (fsPotential m ∘ f + (fun z => ‖z‖ ^ 2) ∘ g) x v = _
  rw [levi_add (hf'.comp x (hf.restrict_scalars ℝ)) (hg'.comp x (hg.restrict_scalars ℝ)),
    levi_comp hf' hf, levi_comp hg' hg, levi_norm_sq]

omit [Fintype ι] in
/-- The derivative of a locally normalized lift is tangent to its
affine slice. Only the germ of the normalization is needed. -/
theorem fderiv_normalized_coord (hf : DifferentiableAt ℂ f x) (i : ι)
    (hi : ∀ᶠ y in 𝓝 x, f y i = 1) (v : E) : fderiv ℂ f x v i = 0 := by
  have he : (fun y => f y i) =ᶠ[𝓝 x] Function.const E 1 := hi
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_apply hf i, fderiv_const] at hd
  exact DFunLike.congr_fun hd v

theorem levi_fsWithBase_pos (hm : 0 < m) (hf : ContDiffAt ℂ 2 f x)
    (hg : ContDiffAt ℂ 2 g x) (i : ι) (hi : ∀ᶠ y in 𝓝 x, f y i = 1)
    (hinj : Function.Injective (fderiv ℂ (fun y => (g y, f y)) x))
    (hv : v ≠ 0) : 0 < levi (fsWithBase m f g) x v := by
  have hx : f x i = 1 := hi.self_of_nhds
  have hn : f x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (congrFun h i))
  have hf' := hf.differentiableAt (by decide)
  rw [levi_fsWithBase m hf hg hn]
  by_cases hu : fderiv ℂ f x v = 0
  · have hw : fderiv ℂ g x v ≠ 0 := by
      intro hw
      apply hv
      apply hinj
      rw [map_zero, ((hg.differentiableAt (by decide)).hasFDerivAt.prodMk
        hf'.hasFDerivAt).fderiv, ContinuousLinearMap.prod_apply, hw, hu]
      rfl
    exact add_pos_of_nonneg_of_pos (levi_fsPotential_nonneg _ hn _)
      (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hw) _))
  · exact add_pos_of_pos_of_nonneg
      (levi_fsPotential_pos hm i hx hu (fderiv_normalized_coord hf' i hi v))
      (mul_nonneg (by norm_num) (sq_nonneg _))

/-- A change of homogeneous lift multiplies the local section by a unit.
The difference of the two potentials is twice its logarithmic norm
divided by the power of the polarization. -/
theorem levi_fsWithBase_smul (m : ℕ) (hf : ContDiffAt ℂ 2 f x)
    (hg : ContDiffAt ℂ 2 g x) (hn : f x ≠ 0)
    (ha : AnalyticAt ℂ a x) (ha₀ : a x ≠ 0) (he : ∀ᶠ y in 𝓝 x, f' y = a y • f y)
    (v : E) : levi (fsWithBase m f' g) x v = levi (fsWithBase m f g) x v := by
  let l := fun y => Real.log ‖a y‖
  have hd : ContDiffAt ℝ 2 a x := (show ContDiffAt ℂ 2 a x from ha.contDiffAt).restrict_scalars ℝ
  have hl : ContDiffAt ℝ 2 l x := (hd.norm ℂ ha₀).log (norm_ne_zero_iff.mpr ha₀)
  have hzero : levi l x v = 0 := levi_log_norm ha ha₀ v
  have hsum : fsWithBase m f' g =ᶠ[𝓝 x] fsWithBase m f g + (fun y => (l + l) y / m) := by
    filter_upwards [he, ha.continuousAt.eventually_ne ha₀, hf.continuousAt.eventually_ne hn]
      with y hy hay hfy
    simp only [fsWithBase, Pi.add_apply, hy, fsPotential_smul hay hfy, l, two_mul]
    ring
  have hs : ContDiffAt ℝ 2 (l + l) x := hl.add hl
  rw [levi_congr hsum, levi_add (contDiffAt_fsWithBase m hf hg hn)
    (hs.div_const _), levi_div_const hs, levi_add hl hl, hzero]
  simp

end UniformSkoda.TestFunction
