module

public import UniformSkoda.Proj.Cartesian
public import UniformSkoda.Punctured.Coordinates
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The relative graph of a fixed projective embedding

Li §1 chooses a map to projective space over the complex numbers. The
total space over a punctured curve need only be locally closed there.
Taking its graph over the curve gives a closed immersion in relative
projective space because the family is proper. The graph has exactly
the same homogeneous coordinates on each complex fibre.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {d : ℕ}
    {Z : Scheme.{0}} (π : Z ⟶ (curve p).toScheme) (e : Z ⟶ Space ℂ d)

/-- Forget the puncture when mapping to the affine base. -/
abbrev affineBase := π ≫ (curve p).ι

/-- The given family determines the complex structure on the total space. -/
abbrev complexBase := affineBase π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

/-- Image under the fixed complex projective embedding of the
`Spec ℂ`-points of the original fibre of `π`. -/
@[expose] def projectiveFibre (q : ComplexPoint R) : Set (Point d) :=
  {P | ∃ x : ground ⟶ Z, x ≫ affineBase π = basePoint q ∧
    x ≫ e = point (AlgHom.id ℂ ℂ) P}

variable (he : e ≫ projection ℂ d = complexBase π)

/-- The pair of maps to absolute projective space and the affine curve. -/
@[expose] def graphOverBase : Z ⟶ Space R d :=
  (isPullback_changeBase (algebraMap ℂ R) d).lift e (affineBase π) he

@[reassoc] theorem graphOverBase_coordinates :
    graphOverBase π e he ≫ changeBase (algebraMap ℂ R) d = e :=
  (isPullback_changeBase (algebraMap ℂ R) d).lift_fst _ _ _

@[reassoc] theorem graphOverBase_projection :
    graphOverBase π e he ≫ projection R d = affineBase π :=
  (isPullback_changeBase (algebraMap ℂ R) d).lift_snd _ _ _

theorem graphOverBase_range :
    Set.range (graphOverBase π e he) ⊆ Set.range (ambient p d).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change (graphOverBase π e he ≫ projection R d) x ∈ curve p
  rw [graphOverBase_projection]
  exact (π x).property

/-- Relative graph over the original punctured curve. -/
@[expose] def graph : Z ⟶ (ambient p d).toScheme :=
  IsOpenImmersion.lift _ _ (graphOverBase_range π e he)

theorem embedding_graph : embedding (graph π e he) = graphOverBase π e he :=
  IsOpenImmersion.lift_fac _ _ _

theorem graph_toBase : toBase (graph π e he) = affineBase π := by
  rw [toBase, structureMap, embedding_graph, graphOverBase_projection]

theorem graph_toComplex : toComplex (graph π e he) = complexBase π := by
  rw [toComplex, graph_toBase, complexBase]

theorem family_graph : family (graph π e he) = π := by
  apply (cancel_mono (curve p).ι).mp
  rw [family_comp, graph_toBase]

/-- Even a locally closed immersion into absolute projective space
gives a closed immersion over the punctured curve. -/
instance graph_closed [IsProper π] [IsImmersion e] : IsClosedImmersion (graph π e he) := by
  have hs : IsSeparated (projection R d) := by unfold projection; infer_instance
  have : IsSeparated (project p d) := by unfold project; infer_instance
  have : IsProper (graph π e he ≫ project p d) := by
    change IsProper (family (graph π e he))
    rw [family_graph]
    infer_instance
  have := IsProper.of_comp (graph π e he) (project p d)
  have : IsImmersion (embedding (graph π e he) ≫ changeBase (algebraMap ℂ R) d) := by
    rw [embedding_graph, graphOverBase_coordinates]
    infer_instance
  have := IsImmersion.of_comp (embedding (graph π e he)) (changeBase (algebraMap ℂ R) d)
  have := IsImmersion.of_comp (graph π e he) (ambient p d).ι
  exact IsClosedImmersion.of_isPreimmersion _ (graph π e he).isClosedMap.isClosed_range

theorem point_changeBase_complex (q : ComplexPoint R) (P : Point d) :
    point q P ≫ changeBase (algebraMap ℂ R) d = point (AlgHom.id ℂ ℂ) P := by
  have eq : q.restrict ℂ = AlgHom.id ℂ ℂ := by
    ext
  rw [point_changeBase, eq]

/-- Passing to the graph preserves every projective point. -/
theorem fibre_graph (q : ComplexPoint R) :
    fibre (graph π e he) q = projectiveFibre π e q := by
  ext P
  change (∃ x : ground ⟶ Z, x ≫ toBase (graph π e he) = basePoint q ∧
    x ≫ embedding (graph π e he) = point q P) ↔ _
  rw [graph_toBase, embedding_graph]
  constructor
  · rintro ⟨x, hx, hx'⟩
    refine ⟨x, hx, ?_⟩
    rw [← graphOverBase_coordinates π e he, ← Category.assoc, hx', point_changeBase_complex]
  · rintro ⟨x, hx, hx'⟩
    refine ⟨x, hx, (isPullback_changeBase (algebraMap ℂ R) d).hom_ext ?_ ?_⟩
    · rw [Category.assoc, graphOverBase_coordinates, hx', point_changeBase_complex]
    · rw [Category.assoc, graphOverBase_projection, hx, point_projection]

end UniformSkoda.Punctured
