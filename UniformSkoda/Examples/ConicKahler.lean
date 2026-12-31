module

public import UniformSkoda.Examples.ConicKahlerPullback
public import UniformSkoda.Examples.Conic
public import UniformSkoda.Kahler.Data

/-!
# Kähler potentials on the degenerating plane conic

The pair consisting of the parameter and a normalized homogeneous lift
has a holomorphic left inverse on the germ of any coordinate chart.
Consequently its differential is injective, even at the node where
the parameter has vanishing differential. We verify smoothness, strict
positivity and agreement of the local Levi forms on all adapted charts.
-/

public section
noncomputable section

open Filter Set Metric UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- Read the independent coordinates from the parameter and normalized lift. -/
@[expose] def readCoords (i : Fin 3) (y : ℂ × Vec 3) : E :=
  if i = 2 then ![y.2 0, y.2 1] else ![y.1, y.2 2]

theorem contDiff_readCoords (i : Fin 3) : ContDiff ℂ ω (readCoords i) := by
  rw [contDiff_pi]
  intro j
  by_cases hi : i = 2 <;> fin_cases j <;> simp [readCoords, hi] <;> fun_prop

theorem readCoords_eq (i : Fin 3) (x : X) :
    readCoords i (π x, lift i (project x)) = coords i x := rfl

section Pullback

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : Y → X} {g : X → Y} {z : Y} {i j : Fin 3}
    (hf : ContMDiffAt 𝓘(ℂ, Y) 𝓘(ℂ, E) ω f z)
    (hi : project (f z) ∈ patch i)

include hf in
theorem contDiffAt_parameter : ContDiffAt ℂ ω (π ∘ f) z :=
  contMDiffAt_iff_contDiffAt.mp ((contMDiff_π (f z)).comp z hf)

include hf hi in
theorem eventually_patch : ∀ᶠ y in 𝓝 z, project (f y) ∈ patch i :=
  (continuous_project.continuousAt.comp hf.continuousAt).eventually
    ((open_patch i).eventually_mem hi)

include hf hi in
theorem contDiffAt_lift : ContDiffAt ℂ ω (lift i ∘ project ∘ f) z :=
  contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_lift_project i).contMDiffAt
    ((open_patch i).preimage continuous_project |>.mem_nhds hi)).comp z hf)

include hf hi in
/-- The ambient parameter and homogeneous coordinates together separate
tangent vectors whenever the parametrization has a holomorphic left inverse. -/
theorem immersion (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Y) ω g (f z))
    (hgf : g ∘ f =ᶠ[𝓝 z] id) :
    Function.Injective (fderiv ℂ (fun y => (π (f y), lift i (project (f y)))) z) := by
  let F (y : Y) := (π (f y), lift i (project (f y)))
  let R := param i ∘ readCoords i
  have hR : ContMDiff 𝓘(ℂ, ℂ × Vec 3) 𝓘(ℂ, E) ω R :=
    (contMDiff_param i).comp (contDiff_readCoords i).contMDiff
  have he (y : Y) (hy : project (f y) ∈ patch i) : R (F y) = f y := param_coords hy
  have hinv : (g ∘ R) ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [eventually_patch hf hi, hgf] with y hy hy'
    rw [Function.comp_apply, Function.comp_apply, he y hy]
    exact hy'
  have hg' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Y) ω g (R (F z)) := by rwa [he z hi]
  have hback : ContDiffAt ℂ ω (g ∘ R) (F z) :=
    contMDiffAt_iff_contDiffAt.mp (hg'.comp _ (hR _))
  have hforward : ContDiffAt ℂ ω F z :=
    (contDiffAt_parameter hf).prodMk (contDiffAt_lift hf hi)
  have hd := hinv.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z (hback.differentiableAt (by simp))
    (hforward.differentiableAt (by simp)), fderiv_id] at hd
  have left : Function.LeftInverse (fderiv ℂ (g ∘ R) (F z)) (fderiv ℂ F z) :=
    fun v => DFunLike.congr_fun hd v
  exact left.injective

include hf hi in
theorem frame_smooth : ContDiffAt ℝ ∞ ((frame i).pot ∘ f) z :=
  (contDiffAt_fsWithBase 1 (contDiffAt_lift hf hi) (contDiffAt_parameter hf)
    (lift_ne_zero hi)).of_le (by simp)

include hf hi in
theorem frame_positive (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Y) ω g (f z))
    (hgf : g ∘ f =ᶠ[𝓝 z] id) {v : Y} (hv : v ≠ 0) :
    0 < levi ((frame i).pot ∘ f) z v :=
  levi_fsWithBase_pos (m := 1) one_pos ((contDiffAt_lift hf hi).of_le (by simp))
    ((contDiffAt_parameter hf).of_le (by simp)) i
    ((eventually_patch hf hi).mono fun _ hy => lift_self hy) (immersion hf hi hg hgf) hv

include hf hi in
/-- The change from patch `i` to patch `j` divides by the holomorphic,
nonvanishing `j`-th coordinate of the lift in patch `i`. -/
theorem frame_agree (hj : project (f z) ∈ patch j) (v : Y) :
    levi ((frame i).pot ∘ f) z v = levi ((frame j).pot ∘ f) z v := by
  let h := lift i ∘ project ∘ f
  let a := fun y => (h y j)⁻¹
  have hn : h z j ≠ 0 := (lift_ne_zero_iff hi).mpr hj
  have ha : AnalyticAt ℂ a z :=
    ((contDiff_apply ℂ _ j).contDiffAt.comp z (contDiffAt_lift hf hi)).analyticAt.inv hn
  have he : ∀ᶠ y in 𝓝 z, (lift j ∘ project ∘ f) y = a y • h y :=
    (eventually_patch hf hi).mono fun _ hy => change_lift j hy
  exact (levi_fsWithBase_smul 1 ((contDiffAt_lift hf hi).of_le (by simp))
    ((contDiffAt_parameter hf).of_le (by simp)) (lift_ne_zero hi) ha (inv_ne_zero hn) he v).symm

end Pullback

/-- The fixed potentials of the conic are compatible, smooth and strictly
plurisubharmonic throughout the adapted coordinate system. -/
theorem kahler : S.KahlerPotentials where
  cover x := by
    obtain ⟨i, hi⟩ := UniformSkoda.Reduction.Projective.cover (project x)
    exact ⟨frame i, mem_range_self _, hi⟩
  smooth := by
    rintro P _ ⟨i, rfl⟩ z hz hx
    exact frame_smooth (P.analytic _ hz) hx
  positive := by
    rintro P _ ⟨i, rfl⟩ z hz hx v hv
    have he : P.map.symm ∘ P.map =ᶠ[𝓝 z] id :=
      eventuallyEq_of_mem (P.map.open_source.mem_nhds (P.source hz))
        fun _ hy => P.map.left_inv hy
    exact frame_positive (P.analytic _ hz) hx (P.inverse _ hz) he hv
  agree := by
    rintro P _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ z hz hx hy v
    exact frame_agree (P.analytic _ hz) hx hy v

end UniformSkoda.Examples.Conic
