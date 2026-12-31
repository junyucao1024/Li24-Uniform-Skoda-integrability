module

public import UniformSkoda.Kolodziej.Volume
import UniformSkoda.Kolodziej.Cutoff
import Comparator.Assembly
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The auxiliary Monge–Ampère equation

Use Yau's theorem with the solution metric as background, then add the
old potential back and normalize. Only existence on each single compact
fibre is needed. There is no uniform estimate hidden in this step.
-/

public section
noncomputable section

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set

namespace UniformSkoda.Kolodziej

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {Ω : KahlerForm n M} {μ : Measure M} {φ : M → ℝ}

/-- Solve for a positive smooth density with the right total mass. -/
theorem solve_positive (Ω : KahlerForm n M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ f)
    (hp : ∀ x, 0 < f x) (hm : ∫ x, f x ∂Ω.volume = Ω.volume.real univ) :
    ∃ η : M → ℝ, Ω.IsPotential η ∧ (∀ x, Ω.mongeAmpere η x = f x) ∧
      ∀ ψ : M → ℝ, Ω.IsPotential ψ → (∀ x, Ω.mongeAmpere ψ x = f x) →
        ∃ c : ℝ, ∀ x, ψ x = η x + c := by
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ (Real.log ∘ f) :=
    fun x => (Real.contDiffAt_log.mpr (hp x).ne').comp_contMDiffAt (hf x)
  have he : (fun x => Real.exp ((Real.log ∘ f) x)) = f := funext fun x => Real.exp_log (hp x)
  have hm' : ∫ x, Real.exp ((Real.log ∘ f) x) ∂Ω.volume = Ω.volume.real univ := by
    rw [he, hm]
  simpa only [Function.comp_apply, Real.exp_log (hp _)] using
    CalabiYau.complexMongeAmpere_assembled Ω _ hs hm'

theorem auxiliary (h : Solves Ω μ φ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ f)
    (hp : ∀ x, 0 < f x) (hm : ∫ x, f x ∂μ = 1) :
    ∃ ψ : M → ℝ, Ω.IsPotential ψ ∧ Normalized ψ ∧
      ∀ x, Ω.mongeAmpere ψ x = Ω.mongeAmpere φ x * f x := by
  have hm' : ∫ x, f x ∂(Ω.perturb φ h.isPotential).volume =
      (Ω.perturb φ h.isPotential).volume.real univ := by
    rw [measureReal_def, volume_invariant h.isPotential, h.volume_eq, integral_smul_measure,
      hm, smul_eq_mul, mul_one]
  obtain ⟨η, hη, he, -⟩ := solve_positive _ hf hp hm'
  have hsum := (KahlerForm.isPotential_perturb_iff h.isPotential).mp hη
  obtain ⟨c, hc⟩ := normalize hsum
  refine ⟨_, hsum.add_const c, hc, fun x => ?_⟩
  rw [KahlerForm.mongeAmpere_add_const, KahlerForm.mongeAmpere_add h.isPotential hη.1, he]

/-- A comparison with a normalized potential on the original background. -/
theorem sublevel (h : Solves Ω μ φ) {s t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) (hm : μ.real {x | φ x < -s} < r ^ n) :
    ∃ ψ : M → ℝ, Ω.IsPotential ψ ∧ Normalized ψ ∧
      {x | φ x < -(s + 2 * t)} ⊆ {x | ψ x < -(t / r)} := by
  have := h.probability
  obtain ⟨f, hf, hp, hi, hlarge⟩ := cutoff h.isPotential.1 μ ht hm
  obtain ⟨ψ, hψ, hz, he⟩ := auxiliary h hf hp hi
  refine ⟨ψ, hψ, hz, compare h.isPotential hψ hz hr hr' ?_⟩
  intro x hx
  rw [he, mul_left_comm]
  exact lt_mul_of_one_lt_right (KahlerForm.mongeAmpere_pos h.isPotential x) (hlarge x hx)

end UniformSkoda.Kolodziej
