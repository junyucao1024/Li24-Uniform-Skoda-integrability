module

public import UniformSkoda.Modification.Assembly

/-!
# Vertical positivity of a projective chart

The lift can depend smoothly on the base point. Along a fixed base
fibre its distinguished component is constant and nonzero, and the
neighbouring components give all the new coordinates.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {ι I : Type*} [Fintype ι] [Fintype I]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem fs_positive {x : I → ℂ} {c : ℂ} (hc : c ≠ 0) {f : (I → ℂ) → ι → ℂ}
    (hf : ContDiffAt ℂ 2 f x) (i : ι) (hi : ∀ y, f y i = c)
    (he : ∀ j : I, ∃ k : ι, ∀ y, f y k = c * y j)
    {v : I → ℂ} (hv : v ≠ 0) : 0 < levi (fsPotential 1 ∘ f) x v := by
  have h : f x ≠ 0 := fun hn => hc ((hi x).symm.trans (congrFun hn i))
  let d := fderiv ℂ f x v
  have hd (k : ι) : d k = fderiv ℂ (fun y => f y k) x v := by
    rw [fderiv_apply (hf.differentiableAt (by decide))]
    rfl
  have hn : ∀ a : ℂ, d ≠ a • f x := by
    intro a ha
    have hi' := hd i
    rw [funext hi,fderiv_fun_const] at hi'
    have h₀ : a = 0 := by
      have hh := (congrFun ha i).symm.trans hi'
      rw [Pi.smul_apply,smul_eq_mul,hi] at hh
      exact (mul_eq_zero.mp hh).resolve_right hc
    apply hv
    ext1 j
    obtain ⟨k,hk⟩ := he j
    have hj := hd k
    have hproj : HasFDerivAt (fun z : I → ℂ => c * z j)
        (c • (ContinuousLinearMap.proj j : (I → ℂ) →L[ℂ] ℂ)) x :=
      (ContinuousLinearMap.proj j : (I → ℂ) →L[ℂ] ℂ).hasFDerivAt.const_smul c
    rw [ha,h₀,zero_smul,funext hk,hproj.fderiv] at hj
    exact (mul_eq_zero.mp (show c * v j = 0 from hj.symm)).resolve_left hc
  rw [levi_comp (contDiffAt_fsPotential 1 h) hf,levi_fsPotential 1 h]
  let e := (EuclideanSpace.equiv ι ℂ).symm
  refine div_pos (levi_log_norm_sq_pos (e.map_ne_zero_iff.mpr h) ?_) (by norm_num)
  exact fun a he' => hn a (e.injective (he'.trans (map_smul e a _).symm))

theorem fs_unit {f g : E → ι → ℂ} {z : E} {a : E → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hn : f z ≠ 0)
    (ha : AnalyticAt ℂ a z) (ha₀ : a z ≠ 0) (he : ∀ᶠ y in 𝓝 z, g y = a y • f y)
    (v : E) : levi (fsPotential 1 ∘ g) z v = levi (fsPotential 1 ∘ f) z v := by
  let l := fun y => Real.log ‖a y‖
  have hd : ContDiffAt ℝ 2 a z := (show ContDiffAt ℂ 2 a z from ha.contDiffAt).restrict_scalars ℝ
  have hl : ContDiffAt ℝ 2 l z := (hd.norm ℂ ha₀).log (norm_ne_zero_iff.mpr ha₀)
  have hzero : levi l z v = 0 := levi_log_norm ha ha₀ v
  have hs : fsPotential 1 ∘ g =ᶠ[𝓝 z] fun y => fsPotential 1 (f y) + 2 * l y := by
    filter_upwards [he,ha.continuousAt.eventually_ne ha₀,hf.continuousAt.eventually_ne hn]
      with y hy hay hfy
    simp [hy,fsPotential_smul hay hfy,l]
  have hp := (contDiffAt_fsPotential (n := 2) 1 hn).comp z hf
  exact (levi_congr hs v).trans ((levi_sum_mul hp hl 2 v).trans (by rw [hzero,mul_zero,add_zero]))

theorem positive_product [FiniteDimensional ℂ E] [FiniteDimensional ℂ G]
    {p : E × G → ℝ} {g : E → ℝ} {x : E} {y : G}
    (hp : ContDiffAt ℝ 2 p (x,y))
    (hg : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ 2 g u ∧ ∀ v, v ≠ 0 → 0 < levi g u v)
    (hv : ∀ v, v ≠ 0 → 0 < levi (fun z => p (x,z)) y v) :
    ∃ N : ℝ, ∀ᶠ b in 𝓝 (x,y), ∀ c ≥ N, ∀ v, v ≠ 0 →
      0 < levi (fun z => p z + c * g z.1) b v := by
  have he {u : E} (hu : ContDiffAt ℝ 2 g u) (w : G) (v : E × G) :
      levi (g ∘ Prod.fst) (u,w) v = levi g u v.1 := by
    rw [levi_comp (f := Prod.fst) hu contDiffAt_fst,hasFDerivAt_fst.fderiv]
    rfl
  refine positive_multiple (g := g ∘ Prod.fst) hp
    (hg.self_of_nhds.1.comp (x,y) contDiffAt_fst) ?_ ?_
  · filter_upwards [continuousAt_fst.eventually hg] with z hz
    intro v
    rw [he hz.1]
    by_cases hn : v.1 = 0
    · simp [hn,levi,second]
    exact (hz.2 _ hn).le
  rintro ⟨v,w⟩ hne h
  rw [he hg.self_of_nhds.1] at h
  have h₀ : v = 0 := by_contra fun h' => (hg.self_of_nhds.2 v h').ne' h
  subst v
  have hw : w ≠ 0 := by rintro rfl;exact hne rfl
  have hh : ContDiffAt ℂ 2 (fun z : G => (x,z)) y := by fun_prop
  have hd := (hasFDerivAt_const (𝕜 := ℂ) x y).prodMk (hasFDerivAt_id (𝕜 := ℂ) y)
  have h' := levi_comp (f := fun z : G => (x,z)) hp hh w
  simp only [id_eq] at hd
  rw [hd.fderiv] at h'
  exact (hv w hw).trans_eq h'

end UniformSkoda.Toroidal
