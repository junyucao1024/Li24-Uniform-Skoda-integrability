module

public import UniformSkoda.Reduction.ProjectiveCharts
public import UniformSkoda.Reduction.Equations
import Hironaka.Manifold.Chart.Independence

/-!
# Local projective equations over an open curve chart

Take a finite list of homogeneous equations with coefficients holomorphic
in a parameter on `U`, including the missing point. Their common zero set
away from zero is the given punctured family. The Jacobian condition below
is in ordinary affine coordinates. In particular the input does not refer
to an analytic ideal sheaf, regular local ring, or a compactified model.

The equations may have common powers of the parameter at zero. The
saturation step of the proper modification removes such extraneous
components.
-/

public section
noncomputable section

open Manifold Set Filter TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction.Projective

variable {U : Opens ℂ} {d k c : ℕ}

/-- The open part of the ambient parameter line times projective space
lying over `U`. -/
@[expose] def over (U : Opens ℂ) (d : ℕ) : Opens (Total d) :=
  ⟨Prod.fst ⁻¹' (U : Set ℂ), U.isOpen.preimage continuous_fst⟩

/-- Analytic ambient space, of dimension the number of homogeneous
coordinates. -/
@[expose] def bundle (U : Opens ℂ) (d : ℕ) : AnalyticManifold ℂ (Vec d) where
  carrier := over U d

/-- The base parameter on the ambient space over `U`. -/
@[expose] def parameter (x : bundle U d) : ℂ := x.val.1

/-- The projective coordinate. -/
@[expose] def point (x : bundle U d) : Point d := x.val.2

theorem parameter_mem (x : bundle U d) : parameter x ∈ U := x.property

theorem contMDiff_parameter (U : Opens ℂ) (d : ℕ) :
    ContMDiff 𝓘(ℂ, Vec d) 𝓘(ℂ) ω (parameter : bundle U d → ℂ) :=
  (contMDiff_base d).comp (contMDiff_subtypeVal (U := over U d))

theorem continuous_point (U : Opens ℂ) (d : ℕ) : Continuous (point : bundle U d → Point d) :=
  continuous_snd.comp continuous_subtypeVal

/-- Over a compact subset of `U` the whole ambient space is compact. -/
theorem isCompact_preimage_parameter (d : ℕ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact ((parameter : bundle U d → ℂ) ⁻¹' K) := by
  have h : IsCompact ((Prod.fst : Total d → ℂ) ⁻¹' K) :=
    isProperMap_fst_of_compactSpace.isCompact_preimage hK
  exact (Topology.IsInducing.subtypeVal (t := (over U d : Set (Total d)))).isCompact_preimage' h
    (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)

/-- A single affine patch of the ambient space over `U`. -/
@[expose] def affineOpen (U : Opens ℂ) (i : Fin d) : Opens (bundle U d) :=
  ⟨point ⁻¹' patch i, (open_patch i).preimage (continuous_point U d)⟩

/-- The homogeneous lift, normalized by coordinate `i`, is holomorphic. -/
theorem contMDiffOn_homogeneousLift (U : Opens ℂ) (i : Fin d) :
    ContMDiffOn 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) ω (fun x : bundle U d => lift i (point x)) (affineOpen U i) :=
  (contMDiffOn_lift i).comp (contMDiff_subtypeVal (U := over U d)).contMDiffOn
    (fun _ hx => hx)

/-- Homogeneous equations in the projective coordinates, varying
holomorphically over the base. -/
structure Equations (U : Opens ℂ) (d k : ℕ) where
  polynomial : Fin k → ℂ × Vec d → ℂ
  degree : Fin k → ℕ
  homogeneous : ∀ j t, t ∈ U → ∀ (w : Vec d) (s : ℂ),
    polynomial j (t, s • w) = s ^ degree j * polynomial j (t, w)
  holomorphic : ∀ j, ContDiffOn ℂ ω (polynomial j) (Prod.fst ⁻¹' (U : Set ℂ))

namespace Equations

variable (D : Equations U d k)

/-- The equations in the `i`-th affine coordinates, with the base parameter
in position `i`. -/
@[expose] def affineEquation (i : Fin d) (j : Fin k) (z : Vec d) : ℂ :=
  D.polynomial j (z i, Projective.homogeneous i z)

/-- The closed zero set of the input equations, possibly with extra
components over zero. -/
@[expose] def zeroLocus : Set (bundle U d) :=
  {x | ∀ j, D.polynomial j (parameter x, (point x).rep) = 0}

/-- The punctured family of projective points. -/
@[expose] def punctured : Set (bundle U d) := D.zeroLocus \ {x | parameter x = 0}

/-- The affine Jacobian condition. Near each point one may select `c`
equations defining the same set, and their complex differentials are
linearly independent at the point. -/
@[expose] def JacobianCondition (c : ℕ) : Prop :=
  ∀ x ∈ D.punctured, ∃ i, point x ∈ patch i ∧ ∃ σ : Fin c ↪ Fin k,
    LinearIndependent ℂ (fun a => fderiv ℂ (D.affineEquation i (σ a)) (affine i x.val)) ∧
    ∀ᶠ z in 𝓝 (affine i x.val),
      (∀ a, D.affineEquation i (σ a) z = 0) → ∀ j, D.affineEquation i j z = 0

/-- The corresponding local defining functions on the affine cover. -/
@[expose] def localEquations : AnalyticEquations (bundle U d) (Fin d) k where
  domain := affineOpen U
  cover x := Projective.cover (point x)
  eqn i j x := D.polynomial j (parameter x, lift i (point x))
  analytic i j := by
    have h := (contMDiff_parameter U d).contMDiffOn.prodMk_space
      (contMDiffOn_homogeneousLift U i)
    exact (D.holomorphic j).contMDiffOn.comp h fun x _ => parameter_mem x
  transition i l j := by
    let V : Set (bundle U d) := affineOpen U i ∩ affineOpen U l
    let g := fun x : bundle U d => lift l (point x) i
    have hg : ContMDiffOn 𝓘(ℂ, Vec d) 𝓘(ℂ) ω g V :=
      (contMDiff_iff_contDiff.mpr (contDiff_apply ℂ (fun _ : Fin d => ℂ) i)).comp_contMDiffOn
        ((contMDiffOn_homogeneousLift U l).mono inter_subset_right)
    have hn (x : bundle U d) (hx : x ∈ V) : g x ≠ 0 := (lift_ne_zero_iff hx.2).mpr hx.1
    refine ⟨fun x => (g x)⁻¹ ^ D.degree j, (hg.inv₀ hn).pow _, ?_⟩
    intro x hx
    rw [change_lift i (show point x ∈ patch l from hx.2)]
    exact D.homogeneous j _ (parameter_mem x) _ _

theorem zeroLocus_eq : D.localEquations.zeroLocus = D.zeroLocus := by
  ext x
  obtain ⟨i, hi⟩ := Projective.cover (point x)
  rw [D.localEquations.mem_zeroLocus_iff (i := i) hi]
  apply forall_congr'
  intro j
  change D.polynomial j (parameter x, lift i (point x)) = 0 ↔
    D.polynomial j (parameter x, (point x).rep) = 0
  rw [lift, D.homogeneous j _ (parameter_mem x), mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (inv_ne_zero hi))

private theorem localEquation_eq {i : Fin d} {x : bundle U d} (hi : point x ∈ patch i)
    (j : Fin k) : D.localEquations.eqn i j x = D.affineEquation i j (affine i x.val) := by
  rw [affineEquation, affine_base, homogeneous_affine (x := x.val) hi]
  rfl

theorem hasFullRankAt (h : D.JacobianCondition c) (x : bundle U d) (hx : x ∈ D.punctured) :
    D.localEquations.HasFullRankAt c x := by
  obtain ⟨i, hi, σ, hli, himp⟩ := h x hx
  refine ⟨i, hi, σ, ?_, ?_⟩
  · let hne : Nonempty (over U d) := ⟨x⟩
    let e : OpenPartialHomeomorph (bundle U d) (Vec d) := (affine i).subtypeRestr hne
    have he : e ∈ maximalAtlas 𝓘(ℂ, Vec d) ω (bundle U d) :=
      StructureGroupoid.subtypeRestr_mem_maximalAtlas
        (show affine i ∈ atlas (Vec d) (Total d) from ⟨i, rfl⟩) hne
    have hxe : x ∈ e.source := ⟨trivial, hi⟩
    rw [linearIndependent_fderiv_chart_iff' he hxe]
    have hder (a : Fin c) : fderiv ℂ (D.localEquations.eqn i (σ a) ∘ e.symm) (e x) =
        fderiv ℂ (D.affineEquation i (σ a)) (affine i x.val) := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz
      have hz' : point (e.symm z) ∈ patch i := (e.map_target hz).2
      exact (D.localEquation_eq hz' _).trans (congrArg (D.affineEquation i (σ a)) (e.right_inv hz))
    simpa only [hder] using hli
  · have ht : Tendsto (fun y : bundle U d => affine i y.val) (𝓝 x) (𝓝 (affine i x.val)) :=
      ((affine i).continuousAt hi).tendsto.comp continuous_subtypeVal.continuousAt.tendsto
    filter_upwards [ht.eventually himp, (affineOpen U i).isOpen.mem_nhds hi] with y hy hy'
    intro hsel j
    rw [D.localEquation_eq (x := y) hy']
    exact hy (fun a => (D.localEquation_eq (x := y) hy' _).symm.trans (hsel a)) j

/-- The projective equations give an analytic ideal sheaf on the entire
ambient space, regular with the expected codimension off zero. -/
theorem exists_ideal (h : D.JacobianCondition c) :
    ∃ J : AnalyticManifold.IdealSheaf (bundle U d), J.support = D.zeroLocus ∧
      D.punctured ⊆ J.regularLocus ∧
      HasAdaptedCharts (ContinuousLinearEquiv.refl ℂ (Vec d)) D.punctured c := by
  have ho : IsOpen {x : bundle U d | parameter x ≠ 0} :=
    isOpen_ne_fun (contMDiff_parameter U d).continuous continuous_const
  have hset : D.localEquations.zeroLocus ∩ {x | parameter x ≠ 0} = D.punctured := by
    rw [D.zeroLocus_eq]
    rfl
  have h' := D.localEquations.exists_regular_ideal (ContinuousLinearEquiv.refl ℂ (Vec d)) ho
    (c := c) (by rw [hset]; exact D.hasFullRankAt h)
  rw [hset, D.zeroLocus_eq] at h'
  exact h'

end Equations

end UniformSkoda.Reduction.Projective
