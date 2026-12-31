module

public import UniformSkoda.MongeAmpere.Metric

/-!
# Local potential of the perturbed metric

Work at the centre of each chart first. This is sufficient for the
Levi criterion on a disc and does not presuppose a projective ambient
extension of the unknown function.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open UniformSkoda.TestFunction

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold 𝓘(ℂ, Space n) ω M] {j : M → Point d}
  {m : ℕ} {t : ℂ} {Ω : KahlerForm n M} {i : Fin d} {x : M}
variable {φ : M → ℝ}

local notation "χ" => chartAt (Space n)

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem smoothAt_iff :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ φ x ↔
      ContDiffAt ℝ ∞ (φ ∘ (χ x).symm) (χ x x) := by
  rw [contMDiffAt_iff_source]
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ]
  exact contMDiffAt_iff_contDiffAt

theorem IsFS.corrected (hΩ : IsFS j m t Ω) (hj : Compatible n j)
    (hφ : Ω.IsPotential φ) (hi : j x ∈ patch i) :
    ContDiffAt ℝ ∞ ((φ + weight j m t i) ∘ (χ x).symm) (χ x x) ∧
    mddbar n (φ + weight j m t i) x = Ω.perturb φ hφ x := by
  have hf := smoothAt_iff.mp (hφ.1 x)
  have hg := smoothAt_iff.mp (hj.smooth hi m t)
  refine ⟨hf.add hg, ?_⟩
  rw [KahlerForm.perturb_apply, hΩ x i hi, add_comm (mddbar n _ x)]
  change ddbar ((φ ∘ (χ x).symm) + weight j m t i ∘ (χ x).symm) (χ x x) = _
  exact ddbar_add (hf.of_le (by simp)) (hg.of_le (by simp))

theorem IsFS.levi_nonneg (hΩ : IsFS j m t Ω) (hj : Compatible n j)
    (hφ : Ω.IsPotential φ) (hi : j x ∈ patch i) (v : Space n) :
    0 ≤ levi ((φ + weight j m t i) ∘ (χ x).symm) (χ x x) v := by
  obtain ⟨hs, he⟩ := hΩ.corrected hj hφ hi
  have h := ((Ω.perturb φ hφ).isPositive x).isNonneg.2 v
  rw [← he] at h
  change 0 ≤ ddbar ((φ + weight j m t i) ∘ (χ x).symm) (χ x x) ![v, Complex.I • v] at h
  rw [ddbar_eval (hs.of_le (by simp))] at h
  simpa only [zero_mul] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h

theorem IsFS.disc_levi (hΩ : IsFS j m t Ω) (hj : Compatible n j)
    (hφ : Ω.IsPotential φ) {y : ℂ → M} {z : ℂ} (hc : ContinuousAt y z)
    (hi : j (y z) ∈ patch i) (ha : AnalyticAt ℂ (lift i ∘ j ∘ y) z) :
    ContDiffAt ℝ 2 ((φ + weight j m t i) ∘ y) z ∧
      ∀ v, 0 ≤ levi ((φ + weight j m t i) ∘ y) z v := by
  let c := χ (y z)
  have hz : y z ∈ c.source := mem_chart_source _ _
  have hd : ContDiffAt ℂ 2 (c ∘ y) z :=
    ((hj.2 (y z)).coordinates hc hz fun _ hk =>
      analyticAt_change_lift (hj.1.continuousAt.comp hc) hi ha hk).contDiffAt
  have hf : ContDiffAt ℝ 2 ((φ + weight j m t i) ∘ c.symm) ((c ∘ y) z) :=
    (hΩ.corrected hj hφ hi).1.of_le (by simp)
  have he : ((φ + weight j m t i) ∘ y) =ᶠ[𝓝 z]
      ((φ + weight j m t i) ∘ c.symm) ∘ (c ∘ y) := by
    filter_upwards [hc.eventually (c.eventually_left_inverse hz)] with w hw
    exact congrArg (φ + weight j m t i) hw.symm
  refine ⟨(hf.comp z (hd.restrict_scalars ℝ)).congr_of_eventuallyEq he, fun v => ?_⟩
  rw [levi_congr he, levi_comp hf hd]
  exact hΩ.levi_nonneg hj hφ hi _

end UniformSkoda.MongeAmpere
