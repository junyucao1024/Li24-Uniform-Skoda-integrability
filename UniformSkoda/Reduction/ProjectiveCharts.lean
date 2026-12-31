module

public import UniformSkoda.Reduction.Projective
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The projective ambient manifold of a one-parameter family

On the affine patch where homogeneous coordinate `i` is nonzero, divide by
that coordinate and use its vacated position for the base parameter. This
models the product with the parameter line on the original coordinate
vector space, including the case of projective dimension zero.
-/

public section

open Set Filter IsManifold
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction.Projective

/-- The parameter line times the fixed projective space. -/
abbrev Total (d : ℕ) := ℂ × Point d

variable {d : ℕ}

/-- In the chart indexed by `i`, reinsert the homogeneous coordinate one. -/
@[expose] noncomputable def homogeneous (i : Fin d) (z : Vec d) : Vec d :=
  Function.update z i 1

theorem homogeneous_self (i : Fin d) (z : Vec d) : homogeneous i z i = 1 := by
  simp [homogeneous]

theorem homogeneous_ne_zero (i : Fin d) (z : Vec d) : homogeneous i z ≠ 0 := by
  intro h
  have he := homogeneous_self i z
  simp [h] at he

theorem contDiff_homogeneous (i : Fin d) : ContDiff ℂ ω (homogeneous i) := by
  rw [contDiff_pi]
  intro j
  by_cases h : j = i
  · subst j
    simp only [homogeneous_self]
    exact contDiff_const
  · simp only [homogeneous, Function.update_of_ne h]
    exact contDiff_apply ℂ _ j

/-- Parametrization on the entire coordinate space. -/
@[expose] noncomputable def parametrization (i : Fin d) (z : Vec d) : Total d :=
  (z i, Projectivization.mk ℂ (homogeneous i z) (homogeneous_ne_zero i z))

theorem continuous_parametrization (i : Fin d) : Continuous (parametrization i) :=
  (continuous_apply i).prodMk
    (Projectivization.continuous_mk (contDiff_homogeneous i).continuous (homogeneous_ne_zero i))

theorem parametrization_mem (i : Fin d) (z : Vec d) : (parametrization i z).2 ∈ patch i := by
  rw [parametrization, mk_mem_patch_iff, homogeneous_self]
  exact one_ne_zero

theorem lift_parametrization (i j : Fin d) (z : Vec d) :
    lift j (parametrization i z).2 = (homogeneous i z j)⁻¹ • homogeneous i z :=
  lift_mk j _ _

/-- Coordinates on the patch `xᵢ ≠ 0`. -/
@[expose] noncomputable def affine (i : Fin d) : OpenPartialHomeomorph (Total d) (Vec d) where
  toFun x := Function.update (lift i x.2) i x.1
  invFun := parametrization i
  source := Prod.snd ⁻¹' patch i
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := parametrization_mem i z
  left_inv' x hx := by
    have h : homogeneous i (Function.update (lift i x.2) i x.1) = lift i x.2 := by
      rw [homogeneous, Function.update_idem, ← lift_self hx, Function.update_eq_self]
    apply Prod.ext
    · exact Function.update_self _ _ _
    · exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ x.2.rep_ne_zero).mpr
        ⟨(x.2.rep i)⁻¹, h.symm⟩ |>.trans x.2.mk_rep
  right_inv' z _ := by
    rw [lift_parametrization, homogeneous_self, inv_one, one_smul]
    change Function.update (Function.update z i 1) i (z i) = z
    rw [Function.update_idem, Function.update_eq_self]
  open_source := (open_patch i).preimage continuous_snd
  open_target := isOpen_univ
  continuousOn_toFun x hx := ((continuous_update i).continuousAt.comp
    (((continuousAt_lift hx).comp continuous_snd.continuousAt).prodMk_nhds
      continuous_fst.continuousAt)).continuousWithinAt
  continuousOn_invFun := (continuous_parametrization i).continuousOn

theorem affine_apply (i : Fin d) (x : Total d) :
    affine i x = Function.update (lift i x.2) i x.1 := rfl

theorem affine_base (i : Fin d) (x : Total d) : affine i x i = x.1 := by
  rw [affine_apply, Function.update_self]

theorem homogeneous_affine {i : Fin d} {x : Total d} (hx : x.2 ∈ patch i) :
    homogeneous i (affine i x) = lift i x.2 := by
  rw [homogeneous, affine_apply, Function.update_idem, ← lift_self hx, Function.update_eq_self]

theorem contDiffOn_change (i j : Fin d) :
    ContDiffOn ℂ ω (fun z => affine j (parametrization i z))
      {z | (parametrization i z).2 ∈ patch j} := by
  let U := {z | (parametrization i z).2 ∈ patch j}
  have hj : ContDiffOn ℂ ω (fun z => (homogeneous i z j)⁻¹ • homogeneous i z) U := by
    have hf : ContDiff ℂ ω (fun z => homogeneous i z j) :=
      (contDiff_apply ℂ _ j).comp (contDiff_homogeneous i)
    refine (hf.contDiffOn.inv ?_).smul (contDiff_homogeneous i).contDiffOn
    exact fun z hz => (mk_mem_patch_iff j _ (homogeneous_ne_zero i z)).mp hz
  rw [contDiffOn_pi]
  intro k
  simp only [affine_apply, lift_parametrization]
  by_cases hk : k = j
  · subst k
    simp only [Function.update_self]
    exact (contDiff_apply ℂ _ i).contDiffOn
  · simp only [Function.update_of_ne hk]
    exact contDiffOn_pi.mp hj k

noncomputable section

scoped instance instCharted (d : ℕ) : ChartedSpace (Vec d) (Total d) where
  atlas := range affine
  chartAt x := affine (cover x.2).choose
  mem_chart_source x := (cover x.2).choose_spec
  chart_mem_atlas x := ⟨(cover x.2).choose, rfl⟩

scoped instance instComplexManifold (d : ℕ) : IsManifold 𝓘(ℂ, Vec d) ω (Total d) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact (contDiffOn_change i j).mono fun _ h => h.1.2

theorem affine_mem (i : Fin d) : affine i ∈ maximalAtlas 𝓘(ℂ, Vec d) ω (Total d) :=
  subset_maximalAtlas (show affine i ∈ atlas (Vec d) (Total d) from ⟨i, rfl⟩)

/-- The parameter is a holomorphic function of the ambient coordinates. -/
theorem contMDiff_base (d : ℕ) : ContMDiff 𝓘(ℂ, Vec d) 𝓘(ℂ) ω (Prod.fst : Total d → ℂ) := by
  intro x
  obtain ⟨i, hi⟩ := cover x.2
  have hA := contMDiffAt_of_mem_maximalAtlas (affine_mem i) hi
  exact ((contDiffAt_apply ℂ _ i (affine i x)).contMDiffAt.comp x hA).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (affine_base i y).symm)

/-- The normalized homogeneous representative is a holomorphic lift on
the whole patch. -/
theorem contMDiffOn_lift (i : Fin d) :
    ContMDiffOn 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) ω
      (fun x : Total d => lift i x.2) (Prod.snd ⁻¹' patch i) := by
  intro x hx
  have hA := contMDiffAt_of_mem_maximalAtlas (affine_mem i) hx
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contDiff_homogeneous i).contDiffAt.contMDiffAt.comp x hA).congr_of_eventuallyEq
  exact eventuallyEq_of_mem ((open_patch i).preimage continuous_snd |>.mem_nhds hx)
    (fun _ h => (homogeneous_affine h).symm)

end

end UniformSkoda.Reduction.Projective
