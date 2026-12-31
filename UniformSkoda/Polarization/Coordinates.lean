module

public import UniformSkoda.Proj.AffinePushout
public import UniformSkoda.Proj.Point
public import UniformSkoda.Proj.CanonicalSections

/-!
# Ratios of homogeneous coordinates

On each nonvanishing locus the distinguished coordinate is 1.
The ratios determine the intersections and obey the coordinate
change identity on them. No projective morphism is part of these data.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UniformSkoda.Polarization

variable {X : Scheme.{0}} {U V W : X.Opens}

/-- Restriction of functions to a smaller open. -/
abbrev res (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- A projective coordinate system given by ratios of functions. -/
structure Coordinates (X : Scheme.{0}) (d : ℕ) where
  U : Fin d → X.Opens
  cover : ⨆ i, U i = ⊤
  r : ∀ i, Fin d → Γ(X, U i)
  self : ∀ i, r i i = 1
  domain : ∀ i j, X.basicOpen (r i j) = U i ⊓ U j
  change : ∀ i j k, res (show U i ⊓ U j ≤ U i from inf_le_left) (r i j) *
      res inf_le_right (r j k) = res inf_le_left (r i k)

end UniformSkoda.Polarization
