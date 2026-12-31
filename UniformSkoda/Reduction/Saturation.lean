module

public import Mathlib.Analysis.Complex.Basic
public import Hironaka.Manifold.IdealSheaf.Basic
import Hironaka.Algebra.Local.Regular
import Hironaka.AnalyticSpace.Manifold.Defs
import Hironaka.AnalyticSpace.Noether.Saturation
import Hironaka.Manifold.BlowUp.Transform.StrictSubspaceClosure
import Hironaka.Manifold.BlowUp.Transform.StrictSubspaceReduced
import Hironaka.Manifold.Germ.StalkNoetherian

/-!
# Reduced closure across the missing fibre in Li §3.2

When equations for a punctured family are cleared of denominators, their
extension can have vertical components. Saturate the equations by the
boundary ideal. The analytic Nullstellensatz identifies the resulting
support with the closure, and regularity on the punctured locus suffices for
reducedness on the entire closure.
-/

public section

open Manifold Set TopologicalSpace

namespace UniformSkoda.Reduction

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} (ψ : E ≃L[ℂ] (Fin n → ℂ)) {M : AnalyticManifold.{u} ℂ E}
  (J F : AnalyticManifold.IdealSheaf M)

private theorem saturation_eq_of_top {R : Type*} [CommRing R] (I : Ideal R) :
    (⨆ k : ℕ, Submodule.colon I (SetLike.coe ((⊤ : Ideal R) ^ k))) = I := by
  refine le_antisymm (iSup_le fun k r hr => ?_) (fun r hr => ?_)
  · have h : (1 : R) ∈ (⊤ : Ideal R) ^ k :=
      by simpa using Ideal.pow_mem_pow (I := (⊤ : Ideal R)) (x := 1) Submodule.mem_top k
    simpa using Submodule.mem_colon.mp hr 1 h
  · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_colon.mpr fun a _ =>
      by simpa [mul_comm] using I.mul_mem_left a hr)

include ψ in
/-- The reduced closure of a punctured smooth analytic subspace exists,
agrees with the given equations off the boundary even on stalks, and has
singular locus contained in the boundary. -/
theorem exists_reduced_closure
    (hreg : J.support \ F.support ⊆ J.regularLocus) :
    ∃ K : AnalyticManifold.IdealSheaf M, K.IsReduced ∧
      (∀ x ∉ F.support, K.stalkIdeal x = J.stalkIdeal x) ∧
      K.support = closure (J.support \ F.support) ∧
      K.support \ K.regularLocus ⊆ F.support := by
  have : FiniteDimensional ℂ E := ψ.symm.toLinearEquiv.finiteDimensional
  have hgen := AnalyticSpace.saturation_hasLocalGenerators (AnalyticSpace.toSpace ψ M) J F
  let K : AnalyticManifold.IdealSheaf M :=
    IdealSheaf.ofStalks (structureSheaf ℂ E M) _ hgen
  have hs (x : M) : K.stalkIdeal x =
      ⨆ k : ℕ, Submodule.colon (J.stalkIdeal x) (SetLike.coe (F.stalkIdeal x ^ k)) :=
    IdealSheaf.stalkIdeal_ofStalks (𝒪 := structureSheaf ℂ E M) _ hgen x
  have heq (x : M) (hx : x ∉ F.support) : K.stalkIdeal x = J.stalkIdeal x := by
    rw [hs, not_not.mp hx, saturation_eq_of_top]
  have hrad (x : M) (hx : x ∉ F.support) : (J.stalkIdeal x).IsRadical := by
    by_cases hj : x ∈ J.support
    · have : IsRegularLocalRing
          (AnalyticManifold.IdealSheaf.stalkRing M x ⧸ J.stalkIdeal x) :=
        hreg ⟨hj, hx⟩
      exact ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance).isRadical
    · rw [not_not.mp hj]
      exact fun _ _ => Submodule.mem_top
  refine ⟨K, ?_, heq, Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro x
    rw [hs]
    rintro f ⟨k, hk⟩
    exact mem_iSup_colon_pow_of_pow_mem ψ J F hrad hk
  · intro x hx
    by_contra h
    let U : Opens M := ⟨(closure (J.support \ F.support))ᶜ, isClosed_closure.isOpen_compl⟩
    have hsub (y : M) (hy : y ∈ U) (hj : y ∈ J.support) : y ∈ F.support := by
      by_contra hf
      exact hy (subset_closure ⟨hj, hf⟩)
    have hle : F.stalkIdeal x ≤ (J.stalkIdeal x).radical := fun _ hf =>
      mem_radical_stalkIdeal_of_cosupport_subset ψ J F (o := U) h hsub hf
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hle
      (IsNoetherian.noetherian _)
    apply (IdealSheaf.mem_support K).mp hx
    rw [hs, Ideal.eq_top_iff_one]
    exact Submodule.mem_iSup_of_mem k (Submodule.mem_colon.mpr fun f hf =>
      by simpa using hk hf)
  · apply closure_minimal _ K.isClosed_support
    rintro x ⟨hj, hf⟩
    rwa [IdealSheaf.mem_support, heq x hf]
  · rintro x ⟨hk, hn⟩
    by_contra hf
    rw [IdealSheaf.mem_support, heq x hf] at hk
    apply hn
    change IsRegularLocalRing (AnalyticManifold.IdealSheaf.stalkRing M x ⧸ K.stalkIdeal x)
    rw [heq x hf]
    exact hreg ⟨hk, hf⟩

end UniformSkoda.Reduction
