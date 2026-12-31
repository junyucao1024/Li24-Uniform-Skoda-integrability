module

public import UniformSkoda.Punctured.ComplexFibreTopology
public import UniformSkoda.Proj.PointEquiv

/-!
# Projective coordinates on complex points

The values of normalized polynomials at a projective point are obtained
by substitution of its affine representative. In particular continuous
families of scheme points over the complex field give continuous maps
to the ordinary topological projective space of complex lines.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.SchemePoint

attribute [local instance] MvPolynomial.gradedAlgebra

variable {d : ℕ} {i : Fin d} {P : Point d}

/-- A complex line as a scheme point of absolute projective space. -/
@[expose] def ofProjective (P : Point d) : SchemePoint (Space ℂ d) :=
  ⟨point (AlgHom.id ℂ ℂ) P⟩

theorem ofProjective_mem (P : Point d) (i : Fin d) :
    (ofProjective P).base ∈ standard ℂ i ↔ P ∈ patch i :=
  point_mem_standard (AlgHom.id ℂ ℂ) default P i

theorem value_ofProjective (hi : P ∈ patch i) (F : MvPolynomial (Fin d) ℂ) :
    value (sectionMap ℂ i F) (ofProjective P) =
      ComplexPoint.polynomialPoint (AlgHom.id ℂ ℂ) (lift i P) F := by
  have hx := (ofProjective_mem P i).mpr hi
  have he : CommRingCat.ofHom ((ofProjective P).evalAt hx) = atSection (AlgHom.id ℂ ℂ) hi :=
    affine_point_injective (affine_standard ℂ i)
      (((ofProjective P).spec_evalAt hx (affine_standard ℂ i)).trans
        (point_fromSpec (AlgHom.id ℂ ℂ) hi))
  rw [value_of_mem hx, ← CommRingCat.hom_ofHom ((ofProjective P).evalAt hx),
    he, atSection_eval]

theorem value_coordinate (hi : P ∈ patch i) (j : Fin d) :
    value (sectionMap ℂ i (MvPolynomial.X j)) (ofProjective P) = lift i P j := by
  rw [value_ofProjective hi, ComplexPoint.polynomialPoint_X]

/-- Continuity in the complex topology of scheme points implies continuity
in the quotient topology on lines. -/
theorem continuous_of_projective {B : Type*} [TopologicalSpace B] {f : B → Point d}
    (h : Continuous (fun b => ofProjective (f b))) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  obtain ⟨i, hi⟩ := Projective.cover (f b)
  let D := f ⁻¹' patch i
  have hD : IsOpen D := by
    have he : D = (fun b => ofProjective (f b)) ⁻¹' locus (standard ℂ i) :=
      Set.ext fun y => (ofProjective_mem (f y) i).symm
    rw [he]
    exact (isOpen_locus _).preimage h
  let g : D → Vec d := fun y => lift i (f y)
  have hg : Continuous g := by
    refine continuous_pi fun j => ?_
    let r := sectionMap ℂ i (MvPolynomial.X j)
    have he : (fun y : D => g y j) = fun y : D => value r (ofProjective (f y)) :=
      funext fun y => (value_coordinate (P := f y) (i := i) y.property j).symm
    rw [he]
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (continuousAt_value r ((ofProjective_mem (f y) i).mpr y.property)).comp
      (f := fun z : D => ofProjective (f z)) (x := y) (h.comp continuous_subtypeVal).continuousAt
  have hn (y : D) : g y ≠ 0 := lift_ne_zero (i := i) (x := f y) y.property
  have he : D.domRestrict f = fun y => Projectivization.mk ℂ (g y) (hn y) :=
    funext fun y => (mk_lift (i := i) (x := f y) y.property).symm
  have hf : ContinuousOn f D :=
    continuousOn_iff_continuous_domRestrict.mpr (he.symm ▸ Projectivization.continuous_mk hg hn)
  exact hf.continuousAt (hD.mem_nhds hi)

end UniformSkoda.Punctured.SchemePoint
