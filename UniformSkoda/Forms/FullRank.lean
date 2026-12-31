module

public import UniformSkoda.Forms.Canonical
public import UniformSkoda.Reduction.ProjectiveFamily

/-!
# A nonzero minor in affine projective coordinates

Li, §1, (1)–(2). A full-rank parametrization of the smooth family has
an analytic left inverse. After passing to an affine chart, differentiating
the inverse identity yields a left inverse of its coordinate matrix. By
multilinearity of the determinant, some maximal minor of this matrix is
nonzero. The affine coordinates used here are the parameter and the
nonconstant entries of the normalized homogeneous lift.
-/

public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace UniformSkoda

variable {p q n d : ℕ}

/-- A matrix with a left inverse has a nonzero maximal minor.
Expand the determinant of the identity in the rows of the given matrix. -/
theorem exists_det_rows_ne_zero {A : Matrix (Fin d) (Fin n) ℂ}
    {B : Matrix (Fin n) (Fin d) ℂ} (h : B * A = 1) :
    ∃ l : Fin n → Fin d, (Matrix.of fun i j => A (l i) j).det ≠ 0 := by
  by_contra! hz
  let D := (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap
  have he : (fun i => ∑ k, B i k • A k) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← h]
    funext i j
    simp [Finset.sum_apply, Matrix.mul_apply]
  have hd : D (fun i => ∑ k, B i k • A k) = 0 := by
    rw [D.map_sum (fun i k => B i k • A k)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [D.map_smul_univ (fun i => B i (l i)) (fun i => A (l i))]
    exact smul_eq_zero_of_right _ (hz l)
  rw [he] at hd
  exact one_ne_zero ((Matrix.det_one (n := Fin n) (R := ℂ)).symm.trans hd)

/-- Scalar coordinate derivatives on an ordered basis have a nonzero
minor whenever the map has a differentiable left inverse as a germ. -/
theorem exists_det_coord_ne_zero (h : p + q + 1 = n)
    {F : Ambient p q → Fin d → ℂ} {G : (Fin d → ℂ) → Ambient p q} {w : Ambient p q}
    (hF : DifferentiableAt ℂ F w) (hG : DifferentiableAt ℂ G (F w))
    (hleft : G ∘ F =ᶠ[𝓝 w] id) :
    ∃ l : Fin n → Fin d,
      (Matrix.of fun j k => fderiv ℂ (fun z => F z (l j)) w (ambientBasis h k)).det ≠ 0 := by
  have hD := hleft.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hG hF, fderiv_id] at hD
  have hM := congrArg (fun L : Ambient p q →L[ℂ] Ambient p q =>
    LinearMap.toMatrix (ambientBasis h) (ambientBasis h) L.toLinearMap) hD
  dsimp only [ContinuousLinearMap.toLinearMap_comp] at hM
  change _ = LinearMap.toMatrix (ambientBasis h) (ambientBasis h) LinearMap.id at hM
  rw [LinearMap.toMatrix_comp _ (Pi.basisFun ℂ (Fin d)), LinearMap.toMatrix_id] at hM
  obtain ⟨l, hl⟩ := exists_det_rows_ne_zero hM
  refine ⟨l, ?_⟩
  have hd (j : Fin d) : fderiv ℂ (fun z => F z j) w =
      (ContinuousLinearMap.proj j).comp (fderiv ℂ F w) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).hasFDerivAt.comp w
      hF.hasFDerivAt).fderiv
  simpa only [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.toMatrix_apply, Pi.basisFun_repr, ContinuousLinearMap.coe_coe] using hl

namespace Reduction.Projective

variable {U : Opens ℂ} {S : Set (bundle U d)} {f : Ambient p q → S} {w : Ambient p q}
    {i : Fin d}

/-- The affine coordinate in the distinguished slot is the base
parameter. The other coordinates are the normalized lift. -/
theorem affine_coord_eq (i j : Fin d) (x : bundle U d) :
    affine i x.val j = if j = i then parameter x else lift i (point x) j := by
  simp [affine_apply, Function.update_apply, parameter, point]

/-- The vector of affine coordinates is analytic in any holomorphic
parametrization through this patch. -/
theorem analyticAt_affine (hf : ParametrizesAt (bundle U d) f w)
    (hi : point (f w).val ∈ patch i) :
    AnalyticAt ℂ (fun z => affine i (f z).val.val) w := by
  have hc := (contMDiff_subtypeVal (U := Projective.over U d) _).comp w hf.1
  have ha := contMDiffAt_of_mem_maximalAtlas (affine_mem i)
    (show (f w).val.val ∈ (affine i).source from hi)
  exact (contMDiffAt_iff_contDiffAt.mp (ha.comp w hc)).analyticAt

theorem analyticAt_affine_coord (hf : ParametrizesAt (bundle U d) f w)
    (hi : point (f w).val ∈ patch i) (j : Fin d) :
    AnalyticAt ℂ (fun z => affine i (f z).val.val j) w :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).analyticAt _).comp
    (analyticAt_affine hf hi)

/-- A nonzero coordinate wedge along the given parametrization.
No assumption on the equations cutting out the subset is needed. -/
theorem exists_det_affine_ne_zero (h : p + q + 1 = n) (hf : ParametrizesAt (bundle U d) f w)
    (hi : point (f w).val ∈ patch i) :
    ∃ l : Fin n → Fin d, (Matrix.of fun j k =>
      fderiv ℂ (fun z => affine i (f z).val.val (l j)) w (ambientBasis h k)).det ≠ 0 := by
  obtain ⟨g, hg, he⟩ := hf.2
  let hne : Nonempty (Projective.over U d) := ⟨(f w).val⟩
  let e : OpenPartialHomeomorph (bundle U d) (Vec d) := (affine i).subtypeRestr hne
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Vec d) ω (bundle U d) :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas
      (show affine i ∈ atlas (Vec d) (Total d) from ⟨i, rfl⟩) hne
  have hx : (f w).val ∈ e.source := ⟨trivial, hi⟩
  have hg' : ContDiffAt ℂ ω (g ∘ e.symm) (e (f w).val) :=
    contMDiffAt_iff_contDiffAt.mp (hg.comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas hm (e.map_source hx)) (e.left_inv hx))
  apply exists_det_coord_ne_zero h (F := fun z => affine i (f z).val.val)
    (G := g ∘ e.symm) (analyticAt_affine hf hi).differentiableAt hg'.analyticAt.differentiableAt
  filter_upwards [he, hf.1.continuousAt.eventually (e.eventually_left_inverse hx)] with y hy hy'
  change g (e.symm (e ((Subtype.val ∘ f) y))) = y
  rw [hy']
  exact hy

end Reduction.Projective
end UniformSkoda
