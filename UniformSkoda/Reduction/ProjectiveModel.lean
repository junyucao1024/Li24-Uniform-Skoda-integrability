module

public import UniformSkoda.Reduction.ProjectiveFamily
public import UniformSkoda.Reduction.Monomial
public import UniformSkoda.Forms.Canonical

/-!
# The proper monomial model and the given polarization

For a projectively embedded family over any open parameter chart, use the
affine Jacobian criterion on the punctured family to obtain the proper
modification. It has compact inverse images of compact subsets of the base.
The normalized representatives of the original projective coordinates give
the required ambient holomorphic lifts of the polarization.
-/

public section
noncomputable section

open Set Filter Metric TopologicalSpace
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction.Projective.Equations

variable {U : Opens ℂ} {d k c : ℕ} (D : Equations U d k)

/-- The polarized family of complex points, in the embedding defined by
the given positive tensor power `m`. -/
@[expose] def fsFamily (m : ℕ) (hm : 0 < m) : FSFamily D.zeroLocus where
  π x := parameter x.val
  continuous := (contMDiff_parameter U d).continuous.comp continuous_subtypeVal
  n := d
  m := m
  m_pos := hm
  point x := point x.val

theorem fsFamily_parameter (m : ℕ) (hm : 0 < m) :
    (D.fsFamily m hm).π = parameter ∘ Subtype.val := rfl

/-- Ambient holomorphic lifts on the original affine patches. The inverse
image of each patch under any holomorphic map uses the same representative. -/
theorem fsFamily_lifts (m : ℕ) (hm : 0 < m) (y : D.zeroLocus) :
    ∃ V : Set (bundle U d), IsOpen V ∧ y.val ∈ V ∧
      ∃ v : bundle U d → Fin (D.fsFamily m hm).n → ℂ,
        ContMDiffOn 𝓘(ℂ, Vec d) 𝓘(ℂ, Fin (D.fsFamily m hm).n → ℂ) ω v V ∧
        (∀ z ∈ V, v z ≠ 0) ∧
        ∀ z : D.zeroLocus, z.val ∈ V → ∃ h : v z.val ≠ 0,
          Projectivization.mk ℂ (v z.val) h = (D.fsFamily m hm).point z := by
  obtain ⟨i, hi⟩ := Projective.cover (point y.val)
  exact ⟨affineOpen U i, (affineOpen U i).isOpen, hi, fun z => lift i (point z),
    contMDiffOn_homogeneousLift U i, fun _ hz => lift_ne_zero hz,
    fun _ hz => ⟨lift_ne_zero hz, mk_lift hz⟩⟩

theorem fsFamily_hasFrames (m : ℕ) (hm : 0 < m) :
    FSFamily.HasFrames (bundle U d) (D.fsFamily m hm) :=
  D.fsFamily_lifts m hm

theorem isClosed_zeroLocus : IsClosed D.zeroLocus := by
  rw [← D.zeroLocus_eq]
  exact D.localEquations.isClosed_zeroLocus

/-- Compactness of the family over any compact part of the parameter domain. -/
theorem fsFamily_isCompact_preimage (m : ℕ) (hm : 0 < m)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact ((D.fsFamily m hm).π ⁻¹' K) :=
  D.isClosed_zeroLocus.isProperMap_subtypeVal.isCompact_preimage
    (isCompact_preimage_parameter d hK hKU)

/-- In particular the closed family is proper over a smaller closed disc. -/
theorem fsFamily_proper (m : ℕ) (hm : 0 < m) (h0 : (0 : ℂ) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((D.fsFamily m hm).π ⁻¹' closedBall 0 ρ) := by
  obtain ⟨ρ, hρ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds h0)
  exact ⟨ρ, hρ, D.fsFamily_isCompact_preimage m hm (isCompact_closedBall _ _) hs⟩

/-- A form of the analytic resolution input phrased directly in terms of
the punctured projective family. -/
theorem exists_resolution_input (h : D.JacobianCondition c) :
    ∃ J : AnalyticManifold.IdealSheaf (bundle U d),
      J.support \ {x | parameter x = 0} = D.punctured ∧
      D.punctured ⊆ J.regularLocus ∧
      HasAdaptedCharts (ContinuousLinearEquiv.refl ℂ (Vec d)) D.punctured c := by
  obtain ⟨J, hJ, hr, ha⟩ := D.exists_ideal h
  exact ⟨J, by rw [hJ]; rfl, hr, ha⟩

/-- Li §3.2 for a family in projective space, before removing the
multiplicities. Every point of the resulting central fibre has a centred
holomorphic unit polydisc chart. The analytic inverse over the puncture
is expressed by a holomorphic germ in the original ambient space. -/
theorem exists_projective_model (h : D.JacobianCondition c) :
    ∃ (X : AnalyticManifold.{0} ℂ (Vec (d - c))) (f : X → bundle U d),
      ContMDiff 𝓘(ℂ, Vec (d - c)) 𝓘(ℂ, Vec d) ω f ∧ IsProperMap f ∧
      range f = closure D.punctured ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → IsCompact ((parameter ∘ f) ⁻¹' K)) ∧
      BijOn f {y | parameter (f y) ≠ 0} D.punctured ∧
      (∀ y, parameter (f y) ≠ 0 → ∃ g : bundle U d → X,
        ContMDiffAt 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec (d - c)) ω g (f y) ∧
        ∀ᶠ z in 𝓝 (f y), ∀ w, f w = z → g z = w) ∧
      ∀ x, parameter (f x) = 0 → ∃ p q : ℕ, p + q + 1 = d - c ∧
        ∃ e : OpenPartialHomeomorph X (Ambient p q), x ∈ e.source ∧ e x = 0 ∧
          e.target = ball 0 1 ∧
          ContMDiffOn 𝓘(ℂ, Vec (d - c)) 𝓘(ℂ, Ambient p q) ω e e.source ∧
          ContMDiffOn 𝓘(ℂ, Ambient p q) 𝓘(ℂ, Vec (d - c)) ω e.symm e.target ∧
          ∃ (a : ℂ) (b : Option (Fin p) → ℕ), a ≠ 0 ∧ (∀ i, 0 < b i) ∧
            ∀ z ∈ ball (0 : Ambient p q) 1, parameter (f (e.symm z)) = a * ∏ i, z.1 i ^ b i := by
  obtain ⟨J, hJ, hr, ha⟩ := D.exists_resolution_input h
  rw [← hJ] at hr ha
  obtain ⟨X, f, hf, hp, him, hb, hi, hc⟩ := exists_monomial_model
    (ContinuousLinearEquiv.refl ℂ (Vec d)) (contMDiff_parameter U d) J hr ha
  rw [hJ] at him hb
  exact ⟨X, f, hf, hp, him, fun K hK hKU =>
    hp.isCompact_preimage (isCompact_preimage_parameter d hK hKU), hb, hi, hc⟩

end UniformSkoda.Reduction.Projective.Equations
