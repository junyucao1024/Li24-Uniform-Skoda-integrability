module

public import UniformSkoda.Polarization.SheafChartRatio
public import UniformSkoda.Polarization.SheafPower

/-!
# Polarization by an ample invertible sheaf

For an invertible module of Axiom Stacks, every tensor degree uses the same
affine cover and the powers of the original transition functions. In each
degree the sections, generating loci and regular ratios used to construct
the projective immersion agree with the intrinsic sheaf data.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.NonvanishingOpen Stacks.AmpleTheory

namespace UniformSkoda.Polarization.Sheaf

variable {X : Scheme.{0}} (L : X.Modules) [IsInvertibleModule X L] (n : ℕ)

/-- The trivializations of the actual tensor power use the powers of
the transition functions of the original bundle. -/
theorem powerCompatible :
    Compatible (bundle L) n (tensorPowModule X L (n : ℤ)) (fun i => power (chart L i) n) := by
  intro i j W hi hj
  rw [bundle_transition L i j hi hj]
  exact power_transition (chart L i) (chart L j) n (homOfLE hi) (homOfLE hj)

/-- Global sections of the tensor power, in the original system of frames. -/
@[expose] def sectionEquiv :
    Γ(tensorPowModule X L (n : ℤ), ⊤) ≃ (bundle L).Section n :=
  (powerCompatible L n).equiv

variable (s t : Γ(tensorPowModule X L (n : ℤ), ⊤))

theorem sectionEquiv_val (i : X) :
    (sectionEquiv L n s).val i = trivTop (power (chart L i) n) s := rfl

theorem sectionEquiv_locus :
    (sectionEquiv L n s).locus = powNonvanishingOpen X L n s :=
  (powerCompatible L n).equiv_locus s

theorem sectionEquiv_symm_locus (u : (bundle L).Section n) :
    powNonvanishingOpen X L n ((sectionEquiv L n).symm u) = u.locus := by
  rw [← sectionEquiv_locus, Equiv.apply_symm_apply]

/-- The ratio used to construct the map to projective space satisfies
the defining multiplication law on sections of the tensor power. -/
theorem sectionEquiv_ratio_eq_iff {W : X.Opens} (h : W ≤ (sectionEquiv L n s).locus)
    (f : Γ(X, W)) :
    res h ((sectionEquiv L n s).ratio (sectionEquiv L n t)) = f ↔
    f • resGlobal _ W s = resGlobal _ W t :=
  (powerCompatible L n).ratio_eq_iff s t h f

/-- The same positive degrees and the same affine generating opens
witness both ampleness predicates. -/
theorem ample_iff : IsAmple X L ↔ (bundle L).Ample := by
  rw [isAmple_iff_forall_affine_nonvanishingOpen, Bundle.Ample]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  constructor
  · rintro ⟨m, hm, u, hu, hx⟩
    exact ⟨m, hm, sectionEquiv L m u, by rw [sectionEquiv_locus]; exact hx,
      by rw [sectionEquiv_locus]; exact hu⟩
  · rintro ⟨m, hm, u, hx, hu⟩
    exact ⟨m, hm, (sectionEquiv L m).symm u, by rw [sectionEquiv_symm_locus]; exact hu,
      by rw [sectionEquiv_symm_locus]; exact hx⟩

theorem ample (hL : IsAmple X L) : (bundle L).Ample := (ample_iff L).mp hL

end UniformSkoda.Polarization.Sheaf
