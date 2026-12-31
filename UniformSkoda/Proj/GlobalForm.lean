module

public import UniformSkoda.Proj.GlobalFormSections
public import UniformSkoda.Proj.Canonical
public import UniformSkoda.Proj.Projection

/-!
# Restricting a global canonical form to a projective family over a smaller base

After restricting to an open subscheme, use the standard projective
charts and their intersections. The complex scalars induced by the
original scheme agree with the scalar actions obtained by evaluating
constant polynomials. This compares the two notions of generators
without any choice of a new form over the smaller base.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra affineSectionAlgebra
  chartAlgebra commonAlgebra

variable {X Y : Scheme.{0}} {T : Type} [CommRing T] {d n : ℕ}
    {ρ : Y ⟶ Spec (.of ℂ)}

section Charts

variable (f : Y ⟶ Space T d) [IsClosedImmersion f]

/-- A standard affine chart considered as a member of the affine basis. -/
@[expose] def chartOpen (i : Fin d) : Y.affineOpens := ⟨chart f i, affine_chart f i⟩

theorem affine_common (j i : Fin d) : IsAffineOpen (common f j i) := by
  rw [common_basic]
  exact (affine_chart f j).basicOpen _

/-- An intersection of two charts considered as a member of the affine basis. -/
@[expose] def commonOpen (j i : Fin d) : Y.affineOpens :=
  ⟨common f j i, affine_common f j i⟩

theorem commonOpen_left (j i : Fin d) : commonOpen f j i ≤ chartOpen f j :=
  common_left f j i

theorem commonOpen_right (j i : Fin d) : commonOpen f j i ≤ chartOpen f i :=
  common_right f j i

variable [Algebra ℂ T]
    (hρ : ρ = structureMap f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ T)))

include hρ in
/-- On the affine chart the complex scalars of the original structure
morphism are precisely the evaluations of the constant polynomials. -/
theorem chartOpen_scalars (i : Fin d) :
    affineScalars ρ (chartOpen f i) = CommRingCat.ofHom (algebraMap ℂ Γ(Y, chart f i)) := by
  have he : (affine_chart f i).fromSpec ≫ structureMap f =
      Spec.map (CommRingCat.ofHom ((evaluate f i).comp C)) := by
    have : IsIso (chart f i).toSpecΓ := by
      rw [← (affine_chart f i).isoSpec_hom]
      infer_instance
    rw [← cancel_epi (chart f i).toSpecΓ, ← Category.assoc, IsAffineOpen.toSpecΓ_fromSpec]
    exact chart_projection f i
  apply Spec.map_injective
  erw [spec_affineScalars, hρ, ← Category.assoc, he, ← Spec.map_comp]
  rfl

include hρ in
/-- On a common open the scalar action is obtained by restricting the
one on the left chart. -/
theorem commonOpen_scalars (j i : Fin d) :
    affineScalars ρ (commonOpen f j i) =
      CommRingCat.ofHom (algebraMap ℂ Γ(Y, common f j i)) := by
  rw [← affineScalars_restrict ρ (commonOpen_left f j i), chartOpen_scalars f hρ]
  rfl

/-- The identity on the chart sections, with the two scalar actions
identified by the structure morphism. -/
@[expose] def chartOpenEquiv (i : Fin d) :
    AffineSections ρ (chartOpen f i) ≃ₐ[ℂ] Γ(Y, chart f i) :=
  AlgEquiv.ofCommutes (RingEquiv.refl _) fun c =>
    ConcreteCategory.congr_hom (chartOpen_scalars f hρ i) c

/-- The identity on the intersection sections as a complex algebra map. -/
@[expose] def commonOpenEquiv (j i : Fin d) :
    AffineSections ρ (commonOpen f j i) ≃ₐ[ℂ] Γ(Y, common f j i) :=
  AlgEquiv.ofCommutes (RingEquiv.refl _) fun c =>
    ConcreteCategory.congr_hom (commonOpen_scalars f hρ j i) c

theorem restrictLeft_chartOpenEquiv (j i : Fin d) :
    (restrictLeft f j i).comp (chartOpenEquiv f hρ j).toAlgHom =
      (commonOpenEquiv f hρ j i).toAlgHom.comp
        (affineRestriction ρ (commonOpen_left f j i)) :=
  AlgHom.ext fun _ => rfl

theorem restrictRight_chartOpenEquiv (j i : Fin d) :
    (restrictRight f j i).comp (chartOpenEquiv f hρ i).toAlgHom =
      (commonOpenEquiv f hρ j i).toAlgHom.comp
        (affineRestriction ρ (commonOpen_right f j i)) :=
  AlgHom.ext fun _ => rfl

end Charts

variable [Algebra ℂ T]

/-- Evaluate the global form on the projective charts of the same scheme. -/
@[expose] def GlobalGenerator.onCharts (η : GlobalGenerator ρ n)
    (f : Y ⟶ Space T d) [IsClosedImmersion f]
    (hρ : ρ = structureMap f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) :
    Generator f n where
  form i := pullForm (chartOpenEquiv f hρ i).toAlgHom n (η.form (chartOpen f i))
  generates i := pullForm_generates (chartOpenEquiv f hρ i) (η.generates (chartOpen f i))
  overlap i j := by
    rw [pullForm_comp, pullForm_comp, restrictRight_chartOpenEquiv, restrictLeft_chartOpenEquiv,
      ← pullForm_comp, ← pullForm_comp, η.restrict_form, η.restrict_form]

/-- On each chart the comparison with its image in the original
scheme is the isomorphism of sections of the open immersion. -/
@[expose] def chartImageEquiv {π : X ⟶ Spec (.of ℂ)}
    (g : Y ⟶ X) [IsOpenImmersion g] (f : Y ⟶ Space T d) [IsClosedImmersion f]
    (hπ : g ≫ π = structureMap f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) (i : Fin d) :
    AffineSections π (affineImage g (chartOpen f i)) ≃ₐ[ℂ] Γ(Y, chart f i) :=
  (affineImageEquiv π g (chartOpen f i)).trans (chartOpenEquiv f hπ i)

/-- Restrict the form given before choosing a parameter to any open
subscheme admitting a compatible projective embedding. -/
@[expose] def GlobalGenerator.restrict {π : X ⟶ Spec (.of ℂ)} (η : GlobalGenerator π n)
    (g : Y ⟶ X) [IsOpenImmersion g] (f : Y ⟶ Space T d) [IsClosedImmersion f]
    (hπ : g ≫ π = structureMap f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) :
    Generator f n :=
  (η.pullback g).onCharts f hπ

/-- Restriction to a chart pulls back the section on its image. -/
theorem GlobalGenerator.restrict_apply {π : X ⟶ Spec (.of ℂ)} (η : GlobalGenerator π n)
    (g : Y ⟶ X) [IsOpenImmersion g] (f : Y ⟶ Space T d) [IsClosedImmersion f]
    (hπ : g ≫ π = structureMap f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) (i : Fin d) :
    (η.restrict g f hπ).form i =
      pullForm (chartImageEquiv g f hπ i).toAlgHom n (η.form (affineImage g (chartOpen f i))) :=
  pullForm_comp (affineImageEquiv π g (chartOpen f i)).toAlgHom
    (chartOpenEquiv f hπ i).toAlgHom _

end UniformSkoda.ProjectiveScheme
