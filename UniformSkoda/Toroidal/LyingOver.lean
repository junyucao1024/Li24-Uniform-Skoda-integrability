module

public import UniformSkoda.Toroidal.Presentation
public import UniformSkoda.Toroidal.OpenChart
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex points on the finite normalization

Apply lying over to the maximal ideal of a point of the cyclic cover.
The residue field of a point above it is still the complex numbers.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

/-- A complex point extends through a finite injective ring map. -/
theorem extend_finite {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] (hi : Function.Injective (algebraMap A B))
    (f : A →+* ℂ) (hf : Function.Surjective f) :
    ∃ g : B →+* ℂ, ∀ a, g (algebraMap A B a) = f a := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : f.ker.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hf
  obtain ⟨Q,hQ,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) f.ker
  let e := RingHom.quotientKerEquivOfSurjective hf
  let g := (algebraMap (A ⧸ f.ker) (B ⧸ Q)).comp e.symm.toRingHom
  have hg : g.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ e.symm.surjective)
      (algebraMap_isIntegral_iff.mpr inferInstance)
  let E := RingEquiv.ofBijective g (IsAlgClosed.ringHom_bijective_of_isIntegral g hg)
  refine ⟨E.symm.toRingHom.comp (Ideal.Quotient.mk Q),fun a => ?_⟩
  change E.symm (Ideal.Quotient.mk Q (algebraMap A B a)) = _
  apply E.symm_apply_eq.mpr
  change _ = algebraMap (A ⧸ f.ker) (B ⧸ Q) (e.symm (e (Ideal.Quotient.mk f.ker a)))
  rw [e.symm_apply_apply]
  rfl

/-- Extension across an isomorphism on a principal open. -/
theorem lift_on_open {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (r : A)
    (he : Function.Bijective (Localization.awayMap f r)) (p : A →+* ℂ) (hp : p r ≠ 0) :
    ∃! g : B →+* ℂ, ∀ a, g (f a) = p a := by
  let e := RingEquiv.ofBijective _ he
  let u : Localization.Away r →+* ℂ :=
    IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr hp)
  let g := (u.comp e.symm.toRingHom).comp (algebraMap B (Localization.Away (f r)))
  have hg (a : A) : g (f a) = p a := by
    have hh : e (algebraMap A (Localization.Away r) a) =
        algebraMap B (Localization.Away (f r)) (f a) := by
      change Localization.awayMap f r _ = _
      unfold Localization.awayMap IsLocalization.Away.map
      rw [IsLocalization.map_eq]
    change u (e.symm _) = _
    rw [← hh,e.symm_apply_apply]
    exact IsLocalization.Away.lift_eq r _ _
  refine ⟨g,hg,fun h hh => ?_⟩
  apply RingHom.ext
  intro x
  obtain ⟨a,m,ha⟩ := Localization.awayMap_surjective_iff.mp he.2 x
  apply mul_left_cancel₀ (pow_ne_zero m hp)
  calc
    _ = h (f a) := by rw [ha,map_mul,map_pow,hh]
    _ = g (f a) := (hh a).trans (hg a).symm
    _ = _ := by rw [ha,map_mul,map_pow,hg]

end UniformSkoda.Toroidal
