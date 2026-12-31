module

public import UniformSkoda.Connected.Factor
public import UniformSkoda.Connected.Discriminant
public import UniformSkoda.Connected.Primitive
public import UniformSkoda.Connected.Proper
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Tactic

/-!
# Analytic connectedness of an irreducible affine complex variety

Noether normalization gives a finite projection. A primitive element
distinguishes its sheets over a principal open, and the minimal
polynomial there has simple roots after a further shrinking. A clopen
separation of points descends to a selection of roots, impossible by
irreducibility. Openness of the projection supplies the density needed
at the exceptional fibres.
-/

public section
noncomputable section

open Set Filter Polynomial
open scoped Topology
open UniformSkoda.Reduction

namespace UniformSkoda.Connected

section Projection

variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℂ A] [IsDomain A]
    [Algebra (MvPolynomial ι ℂ) A] [IsScalarTower ℂ (MvPolynomial ι ℂ) A]
    [FaithfulSMul (MvPolynomial ι ℂ) A] [Module.Finite (MvPolynomial ι ℂ) A]

private theorem image_selection (u : A) {D : MvPolynomial ι ℂ}
    (hi : ∀ p q : ComplexPoint A, MvPolynomial.eval (project ι p) D ≠ 0 →
      project ι p = project ι q → p u = q u → p = q)
    {U : Set (ComplexPoint A)} (hU : IsClopen U) :
    Selection (minpoly (MvPolynomial ι ℂ) u) D
      ((fun p : ComplexPoint A => (project ι p, p u)) '' U) := by
  let F (p : ComplexPoint A) := (project ι p, p u)
  have hc : IsClosedMap F := (proper_project_eval u).isClosedMap
  intro x hx r hr
  by_cases h : (x, r) ∈ F '' U
  · have he : (x, r) ∉ F '' Uᶜ := by
      obtain ⟨p, hp, hp'⟩ := h
      rintro ⟨q, hq, hq'⟩
      have e := hp'.trans hq'.symm
      have hpx : project ι p = x := congrArg Prod.fst hp'
      have heq := hi p q (by rwa [hpx]) (congrArg Prod.fst e) (congrArg Prod.snd e)
      exact hq (heq ▸ hp)
    filter_upwards [(hc Uᶜ hU.compl.isClosed).isOpen_compl.mem_nhds he] with y hy hr'
    obtain ⟨p, hpx, hpr⟩ := lift_root u y.1 y.2 hr'
    have heq : F p = y := Prod.ext hpx hpr
    exact iff_of_true ⟨p, of_not_not fun hp => hy ⟨p, hp, heq⟩, heq⟩ h
  · filter_upwards [(hc U hU.isClosed).isOpen_compl.mem_nhds h] with y hy _
    exact iff_of_false hy h

omit [IsDomain A] in
private theorem root_eval (ι : Type) [Algebra (MvPolynomial ι ℂ) A]
    [IsScalarTower ℂ (MvPolynomial ι ℂ) A] (u : A) (p : ComplexPoint A) :
    (specialize (minpoly (MvPolynomial ι ℂ) u) (project ι p)).IsRoot (p u) := by
  rw [IsRoot.def, specialize_eval, minpoly.aeval, map_zero]

/-- Analytic connectedness after choosing any Noether normalization. -/
theorem connected_of_finite_projection (ι A : Type) [Fintype ι]
    [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra (MvPolynomial ι ℂ) A]
    [IsScalarTower ℂ (MvPolynomial ι ℂ) A] [FaithfulSMul (MvPolynomial ι ℂ) A]
    [Module.Finite (MvPolynomial ι ℂ) A] : ConnectedSpace (ComplexPoint A) := by
  obtain ⟨u, H, hH, hi⟩ := primitive_projection ι A
  let P := minpoly (MvPolynomial ι ℂ) u
  have hu : IsIntegral (MvPolynomial ι ℂ) u := Algebra.IsIntegral.isIntegral _
  have hp : P.Monic := minpoly.monic hu
  have hir : Irreducible P := minpoly.irreducible hu
  obtain ⟨G, hG, hsimple⟩ := exists_simple_open hp hir
  have hd := mul_ne_zero hH hG
  have hs (x : ι → ℂ) (hx : MvPolynomial.eval x (H * G) ≠ 0) :
      (specialize P x).Separable :=
    hsimple _ (right_ne_zero_of_mul <| by rwa [map_mul] at hx)
  have hdense := dense_project_of_domain (A := A) hd
  rw [connectedSpace_iff_clopen]
  refine ⟨?_, fun U hU => ?_⟩
  · obtain ⟨p, _⟩ := lift_root (0 : A) (0 : ι → ℂ) 0 (by
      have he : minpoly (MvPolynomial ι ℂ) (0 : A) = X := by
        simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (0 : MvPolynomial ι ℂ)
          (FaithfulSMul.algebraMap_injective _ A)
      simp [he, specialize, IsRoot.def])
    exact ⟨p⟩
  by_cases h : U = ∅
  · exact .inl h
  right
  by_contra h'
  obtain ⟨p, hpd, hpU⟩ := hdense.exists_mem_open hU.isOpen (ne_empty_iff_nonempty.mp h)
  obtain ⟨q, hqd, hqU⟩ := hdense.exists_mem_open hU.compl.isOpen (nonempty_compl.mpr h')
  have hi' (p q : ComplexPoint A) (h : MvPolynomial.eval (project ι p) (H * G) ≠ 0) :=
    hi p q (left_ne_zero_of_mul <| by rwa [map_mul] at h)
  have hsel := image_selection u hi' hU
  obtain ⟨r, hr, he⟩ := hsel.all_of_mem hp hir hd hs hpd hqd
    (root_eval ι u p) (root_eval ι u q) ⟨p, hpU, rfl⟩
  have hqr := hi' q r hqd (congrArg Prod.fst he.symm) (congrArg Prod.snd he.symm)
  exact hqU (hqr.symm ▸ hr)

end Projection

/-- Over the complex numbers the ordinary topology of the points of an
integral affine scheme of finite type is connected. -/
theorem affine (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.FiniteType ℂ A] :
    ConnectedSpace (ComplexPoint A) := by
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let R := MvPolynomial (Fin n) ℂ
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Module.Finite R A := hfin
  exact connected_of_finite_projection (Fin n) A

end UniformSkoda.Connected
