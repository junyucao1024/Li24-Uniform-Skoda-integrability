module

public import UniformSkoda.MongeAmpere.Disc
public import UniformSkoda.Reduction.Projective
public import UniformSkoda.Fibre
public import UniformSkoda.Skoda.Statement
import UniformSkoda.Forms.FSPoleLog

/-!
# Testing on the projective image

A smooth potential on the fibre defines an extended-real function
on the ambient space, with no conditions off the fibre. Holomorphic
lifts with one coordinate equal to one recover the very same local
Fubini–Study potential in the submean condition of Theorem 1.3.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

variable {d n m : ℕ} {M : Type*} [TopologicalSpace M] {j : M → Point d}
    {K : Set (Point d)} {t : ℂ}

variable [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  {Ω : KahlerForm n M} {φ : M → ℝ}
local notation "χ" => chartAt (Space n)
local notation "Iℝ" => 𝓘(ℝ, Space n)

theorem projective_normalized (hj : Topology.IsEmbedding j) (hr : range j = K)
    (ha : Compatible n j) (hΩ : IsFS j m t Ω) (hφ : Ω.IsPotential φ)
    (hz : Kolodziej.Normalized φ) :
    ∃ u : Point d → EReal, Projective.Normalized K m t u ∧
      u ∘ j = fun x => (φ x : EReal) := by
  let u := Function.extend j (fun x => (φ x : EReal)) (fun _ => 0)
  have he : u ∘ j = fun x => (φ x : EReal) := Function.extend_comp hj.injective _ _
  have hv : Continuous (u ∘ j) := he ▸ (continuous_coe_real_ereal.comp hφ.1.continuous)
  obtain ⟨p, -⟩ := hz.1
  have : Nonempty M := ⟨p⟩
  refine ⟨u, ⟨?_, ?_, ?_⟩, he⟩
  · rw [← hr]
    let H := hj.toHomeomorph
    have h : (u ∘ j) ∘ H.symm = (range j).domRestrict u :=
      funext fun x => congrArg ((range j).domRestrict u) (H.apply_symm_apply x)
    have hc := hv.comp H.symm.continuous
    rw [h] at hc
    exact (continuousOn_iff_continuous_domRestrict.mpr hc).upperSemicontinuousOn
  · rw [← hr, ← range_comp, he]
    exact sup_coe hz
  intro U hU g hg v hd hvg i hi
  let y := Function.invFun j ∘ g
  have hy (z) (hz : z ∈ U) : j (y z) = g z := by
    apply Function.invFun_eq
    change g z ∈ range j
    rw [hr]
    exact hg hz
  have hc : ContinuousOn y U := by
    apply hj.isInducing.continuousOn_iff.mpr
    let hn (z : U) : v z ≠ 0 := (hvg z z.property).choose
    have heq : U.domRestrict (j ∘ y) = fun z : U => Projectivization.mk ℂ (v z) (hn z) :=
      funext fun z => (hy _ z.property).trans (hvg z z.property).choose_spec.symm
    rw [continuousOn_iff_continuous_domRestrict, heq]
    exact Projectivization.continuous_mk
      (continuousOn_iff_continuous_domRestrict.mp hd.continuousOn) hn
  have hp (z) (hz : z ∈ U) : j (y z) ∈ patch i := by
    obtain ⟨hn, heq⟩ := hvg z hz
    rw [hy z hz, ← heq, mk_mem_patch_iff, hi z hz]
    exact one_ne_zero
  have hl : EqOn (lift i ∘ j ∘ y) v U := by
    intro z hz
    obtain ⟨hn, heq⟩ := hvg z hz
    simp only [Function.comp_apply, hy z hz, ← heq, lift_mk, hi z hz, inv_one, one_smul]
  apply (hΩ.circleSubmean ha hφ hU hc hp (hd.congr hl)).congr
  intro z hz
  have hu : u (j (y z)) = (φ (y z) : EReal) := congrFun he _
  have hw : lift i (j (y z)) = v z := hl hz
  dsimp only
  rw [weight, hw, ← hu, hy z hz]

theorem projective_skoda [MeasurableSpace M] {ρ : Measure M} {μ : Measure (Point d)}
    (hj : Topology.IsEmbedding j) (hm : MeasurableEmbedding j) (hr : range j = K)
    (he : ρ.map j = μ) (hs : μ Kᶜ = 0) (ha : Compatible n j) (hΩ : IsFS j m t Ω)
    {α A : ℝ} (hb : ∀ u, Projective.Normalized K m t u →
      (∫⁻ x in K, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A) :
    Kolodziej.SkodaBound Ω ρ α A := by
  intro φ hφ hz
  obtain ⟨u, hu, h⟩ := projective_normalized hj hr ha hΩ hφ hz
  have hi := hb u hu
  have hres : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
  rw [hres, ← he, hm.lintegral_map] at hi
  have hx (x) : u (j x) = (φ x : EReal) := congrFun h x
  simpa only [hx, Skoda.exponentialWeight_coe] using hi

end UniformSkoda.MongeAmpere
