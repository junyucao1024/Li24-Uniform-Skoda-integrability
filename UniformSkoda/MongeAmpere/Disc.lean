module

public import UniformSkoda.MongeAmpere.Corrected
public import UniformSkoda.Kolodziej.Estimate
public import UniformSkoda.Kahler.LeviCriterion

/-!
# From smooth Kähler potentials to Li's singular test class

Use the real Hessian on the disc and the existing submean criterion.
The result is a test on the full disc, including circles on which no
single chart of the analytic manifold contains the image.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold 𝓘(ℂ, Space n) ω M] {j : M → Point d}
  {m : ℕ} {t : ℂ} {Ω : KahlerForm n M} {i : Fin d} {x : M}

variable {φ : M → ℝ}

theorem IsFS.circleSubmean (hΩ : IsFS j m t Ω) (hj : Compatible n j)
    (hφ : Ω.IsPotential φ) {U : Set ℂ} (hU : IsOpen U) {y : ℂ → M} (hc : ContinuousOn y U)
    (hi : ∀ z ∈ U, j (y z) ∈ patch i) (ha : DifferentiableOn ℂ (lift i ∘ j ∘ y) U) :
    CircleSubmeanOn (fun z => (φ (y z) : EReal) + (weight j m t i (y z) : EReal)) U := by
  simp only [← EReal.coe_add]
  exact circleSubmean_of_levi (f := (φ + weight j m t i) ∘ y) hU fun z hz =>
    hΩ.disc_levi hj hφ (hc.continuousAt (hU.mem_nhds hz)) (hi z hz)
      (ha.analyticOnNhd hU z hz)

omit [TopologicalSpace M] in
theorem sup_coe (h : Kolodziej.Normalized φ) :
    sSup (range fun x => (φ x : EReal)) = 0 := by
  obtain ⟨x, hx⟩ := h.1
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨x, by simp [hx]⟩)
  rintro _ ⟨y, rfl⟩
  exact (EReal.coe_le_coe_iff.mpr (h.nonpos y)).trans_eq EReal.coe_zero

end UniformSkoda.MongeAmpere
