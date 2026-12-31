module

public import UniformSkoda.Canonical.AffineBasis
public import UniformSkoda.Canonical.Forms
public import UniformSkoda.Canonical.Generator

/-!
# Triviality of the canonical sheaf

Li §1 asks for a trivializing section of the absolute canonical bundle.
The sheaf used below is the top exterior power of differentials over
`Spec ℂ`. Its trivializations correspond bijectively to the generators
on affine opens used in the comparison with analytic volume forms.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Canonical

attribute [local instance] affineSectionAlgebra

variable {X : Scheme.{0}} {π : X ⟶ ground} {d : ℕ}

/-- The section obtained by applying the trivialization to `1`. -/
@[expose] def generator (e : structureModule X ≅ forms π d) : GlobalGenerator π d where
  form U := (formsEquiv π d U).symm (e.hom.app U.val (1 : Γ(X, U.val)))
  generates U := by
    rw [← LinearMap.range_toSpanSingleton, LinearMap.range_eq_top]
    intro ω
    obtain ⟨a, ha⟩ := (iso_bijective e U.val).surjective (formsEquiv π d U ω)
    refine ⟨a, (formsEquiv π d U).injective ?_⟩
    rw [LinearMap.toSpanSingleton_apply, map_smul, LinearEquiv.apply_symm_apply]
    exact ha
  restrict_form {U V} h := by
    apply (formsEquiv π d V).injective
    rw [← formsEquiv_res, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hom_res e.hom _

theorem formsEquiv_generator (e : structureModule X ≅ forms π d) (U : X.affineOpens) :
    formsEquiv π d U ((generator e).form U) = e.hom.app U.val (1 : Γ(X,U.val)) :=
  LinearEquiv.apply_symm_apply _ _

theorem generator_injective :
    Function.Injective (generator (π := π) (d := d)) := by
  intro e f h
  apply Iso.ext
  apply hom_ext
  intro U
  rw [← formsEquiv_generator e U, ← formsEquiv_generator f U, h]

variable (π d) [SmoothOfRelativeDimension d π]

/-- The top form given on the affine basis yields a trivialization of
the canonical sheaf, with the prescribed value on every affine open. -/
theorem exists_trivialization (η : GlobalGenerator π d) :
    ∃ e : structureModule X ≅ forms π d, ∀ U : X.affineOpens,
      e.hom.app U.val (1 : Γ(X,U.val)) = formsEquiv π d U (η.form U) := by
  apply exists_iso (fun U => formsEquiv π d U (η.form U))
  · intro U V h
    rw [formsEquiv_res π d h, η.restrict_form]
  · intro U
    have hb := (formsEquiv π d U).bijective.comp (bijective_smul π η U)
    simpa only [Function.comp_def, map_smul] using hb

theorem generator_surjective : Function.Surjective (generator (π := π) (d := d)) := by
  intro η
  obtain ⟨e, he⟩ := exists_trivialization π d η
  refine ⟨e, ?_⟩
  have h : (generator e).form = η.form :=
    funext fun U => (formsEquiv π d U).injective ((formsEquiv_generator e U).trans (he U))
  cases η
  cases he' : generator e
  rw [he'] at h
  congr

/-- Trivializations of `Ω^d_{X/ℂ}`, computed on the entire affine basis. -/
@[expose] def trivializationEquiv :
    (structureModule X ≅ forms π d) ≃ GlobalGenerator π d :=
  Equiv.ofBijective generator ⟨generator_injective, generator_surjective π d⟩

theorem trivial_iff :
    Nonempty (structureModule X ≅ forms π d) ↔ Nonempty (GlobalGenerator π d) :=
  (trivializationEquiv π d).nonempty_congr

end UniformSkoda.Canonical
