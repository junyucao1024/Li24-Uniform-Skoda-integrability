module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Restriction and tangent evaluation of complex exterior differentials

These two operations give the meaning of a trivializing form on the
algebraic family and its value in each analytic chart. Both depend
only on Mathlib and can be stated before choosing the family.
-/

public section
noncomputable section
namespace UniformSkoda

section
variable {S T : Type*} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]

/-- The exterior product on the target with scalars restricted to the source. -/
@[expose] def restrictWedge (S T : Type*) [CommRing S] [CommRing T]
    [Algebra ℂ T] [Algebra S T] (n : ℕ) :
    Ω[T⁄ℂ] [⋀^Fin n]→ₗ[S] ⋀[T]^n Ω[T⁄ℂ] where
  toMultilinearMap := (exteriorPower.ιMulti T n).toMultilinearMap.restrictScalars S
  map_eq_zero_of_eq' u _ _ h he := (exteriorPower.ιMulti T n).map_eq_zero_of_eq u h he

/-- The alternating product of the images of one-forms under an algebra map. -/
@[expose] def mapWedge (φ : S →ₐ[ℂ] T) (n : ℕ) :
    letI := φ.toAlgebra
    Ω[S⁄ℂ] [⋀^Fin n]→ₗ[S] ⋀[T]^n Ω[T⁄ℂ] :=
  letI := φ.toAlgebra
  haveI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  (restrictWedge S T n).compLinearMap (KaehlerDifferential.map ℂ ℂ S T)

/-- Pullback of algebraic differential forms over the complex numbers. -/
@[expose] def pullForm (φ : S →ₐ[ℂ] T) (n : ℕ) :
    ⋀[S]^n Ω[S⁄ℂ] →ₛₗ[φ.toRingHom] ⋀[T]^n Ω[T⁄ℂ] :=
  letI := φ.toAlgebra
  let L := exteriorPower.alternatingMapLinearEquiv (mapWedge φ n)
  { toFun := L
    map_add' := map_add L
    map_smul' := fun a η => map_smul L a η }

end

section
variable {S : Type*} [CommRing S] [Algebra ℂ S] {d : ℕ}

/-- Tangent vectors at a complex point. The action of `S` on `ℂ` is by
evaluation at the given point. -/
abbrev TangentDerivation (x : S →ₐ[ℂ] ℂ) :=
  letI := x.toAlgebra
  Derivation ℂ S ℂ

/-- The complex determinant, viewed as alternating over the point algebra. -/
@[expose] def detOver (S : Type*) [CommRing S] [Algebra S ℂ] (d : ℕ) :
    (Fin d → ℂ) [⋀^Fin d]→ₗ[S] ℂ where
  toMultilinearMap :=
    (Matrix.detRowAlternating (R := ℂ) (n := Fin d)).toMultilinearMap.restrictScalars S
  map_eq_zero_of_eq' v _ _ h he := Matrix.detRowAlternating.map_eq_zero_of_eq v h he

variable (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x)

/-- Evaluate one-forms along an ordered tangent frame and take the determinant. -/
@[expose] def tangentAlternating :
    letI := x.toAlgebra
    Ω[S⁄ℂ] [⋀^Fin d]→ₗ[S] ℂ :=
  letI := x.toAlgebra
  (detOver S d).compLinearMap (LinearMap.pi fun j => (v j).liftKaehlerDifferential)

/-- Evaluate a differential form on an ordered family of tangent vectors.
This construction takes an element of the exterior power as input and
uses no presentation of the affine ring or of the form. -/
@[expose] def evalDifferential : ⋀[S]^d Ω[S⁄ℂ] →ₛₗ[x.toRingHom] ℂ :=
  letI := x.toAlgebra
  let L := exteriorPower.alternatingMapLinearEquiv (tangentAlternating x v)
  { toFun := L
    map_add' := map_add L
    map_smul' := fun a η => map_smul L a η }

end

end UniformSkoda
