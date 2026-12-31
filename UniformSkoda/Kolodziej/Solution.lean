module

public import UniformSkoda.Kolodziej.Estimate
import CalabiYau.MongeAmpere.Uniqueness
import UniformSkoda.Kolodziej.Auxiliary
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic.TypeStar

/-!
# Solving the normalized equation for a smooth probability

First recover the equality of the continuous densities from the
equality of Borel measures. Calabi uniqueness leaves only the additive
constant, which is fixed by the two suprema. Then apply Yau's theorem
with precisely the mass factor from the normalized equation.
-/

public section
noncomputable section

open scoped Manifold ContDiff ENNReal
open MeasureTheory Filter Set

namespace UniformSkoda.Kolodziej

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {Ω : KahlerForm n M} {μ : Measure M} {φ ψ : M → ℝ}

omit [ConnectedSpace M] in
theorem Solves.density_eq (h : Solves Ω μ φ) (h' : Solves Ω μ ψ) :
    Ω.mongeAmpere φ = Ω.mongeAmpere ψ := by
  have hc : Continuous (Ω.mongeAmpere φ) :=
    (KahlerForm.contMDiff_mongeAmpere h.isPotential.1).continuous
  have hc' : Continuous (Ω.mongeAmpere ψ) :=
    (KahlerForm.contMDiff_mongeAmpere h'.isPotential.1).continuous
  have he := h.volume_eq.trans h'.volume_eq.symm
  rw [KahlerForm.volume_perturb h.isPotential, KahlerForm.volume_perturb h'.isPotential] at he
  have ha := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hc'.measurable).aemeasurable).mp he
  apply (hc.ae_eq_iff_eq Ω.volume hc').mp
  filter_upwards [ha] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (KahlerForm.mongeAmpere_pos h.isPotential x).le
    (KahlerForm.mongeAmpere_pos h'.isPotential x).le).mp hx

theorem Solves.unique (h : Solves Ω μ φ) (h' : Solves Ω μ ψ) : φ = ψ := by
  obtain ⟨c, he⟩ := KahlerForm.eq_add_const_of_mongeAmpere_eq h.isPotential h'.isPotential
    (h.density_eq h')
  obtain ⟨p, hp⟩ := h.1.1
  obtain ⟨q, hq⟩ := h'.1.1
  have hc : c = 0 := by linarith [he p, he q, h.1.nonpos q, h'.1.nonpos p]
  exact funext fun x => by rw [he, hc, add_zero]

/-- A normalized solution exists and is unique, provided the given
probability has smooth positive density relative to the background. -/
theorem solve_density (Ω : KahlerForm n M) (μ : Measure M) [IsProbabilityMeasure μ]
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ f)
    (hp : ∀ x, 0 < f x) (hμ : μ = Ω.volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃! φ, Solves Ω μ φ := by
  let V := Ω.volume.real univ
  have hV : 0 < V := ENNReal.toReal_pos
    (isOpen_univ.measure_pos Ω.volume univ_nonempty).ne' (measure_ne_top _ _)
  have hi : (∫ x, f x ∂Ω.volume) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (hp x).le)
      hf.continuous.aestronglyMeasurable, ← setLIntegral_univ, ← withDensity_apply _
      MeasurableSet.univ, ← hμ, measure_univ, ENNReal.toReal_one]
  have hvf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ (fun x => V * f x) :=
    (show ContDiff ℝ ∞ (fun r : ℝ => V * r) from
      contDiff_const.mul contDiff_id).comp_contMDiff hf
  obtain ⟨φ, hφ, he, -⟩ := solve_positive Ω hvf (fun x => mul_pos hV (hp x)) (by
    rw [integral_const_mul, hi, mul_one])
  obtain ⟨c, hc⟩ := normalize hφ
  have hs : Solves Ω μ (fun x => φ x + c) := by
    refine ⟨hc, hφ.add_const c, ?_⟩
    rw [KahlerForm.volume_perturb (hφ.add_const c), KahlerForm.mongeAmpere_add_const, hμ,
      ← withDensity_smul' _ _ (measure_ne_top _ _)]
    congr 1
    funext x
    rw [he, ENNReal.ofReal_mul hV.le]
    simp only [V, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      Pi.smul_apply, smul_eq_mul]
  exact ⟨_, hs, fun _ h => h.unique hs⟩

end UniformSkoda.Kolodziej
