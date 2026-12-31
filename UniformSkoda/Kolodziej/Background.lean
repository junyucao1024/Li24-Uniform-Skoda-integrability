module

public import UniformSkoda.Kolodziej.Solution
import Mathlib.Tactic.TypeStar

/-!
# Independence of the solution form from the Kähler representative

Changing the background by a smooth relative potential absorbs that
function into the solution. The two applications of the mass identity
belong to one Kähler class. Uniqueness then identifies the two forms.
-/

public section
noncomputable section

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set

namespace UniformSkoda.Kolodziej

variable {M : Type*} {φ ψ r : M → ℝ}

/-- A shift by a function bounded by K changes the potential by at
most 2K after normalization. -/
theorem Normalized.shift (hz : Normalized φ) (hz' : Normalized ψ)
    {K c : ℝ} (hK : ∀ x, |r x| ≤ K) (he : ∀ x, φ x = r x + ψ x + c) :
    |c| ≤ K ∧ ∀ x, |φ x - ψ x| ≤ 2 * K := by
  obtain ⟨p, hp⟩ := hz.1
  obtain ⟨q, hq⟩ := hz'.1
  have hc : |c| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [(abs_le.mp (hK p)).2, he p, hz'.nonpos p]
    · linarith [(abs_le.mp (hK q)).1, he q, hz.nonpos q]
  refine ⟨hc, fun x => ?_⟩
  rw [he, add_right_comm, add_sub_cancel_right, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hK x) hc)

variable {n : ℕ} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {Ω Ω' : KahlerForm n M} {μ : Measure M}

/-- Recenter the sum of the two potentials without changing the
solution form or rescaling the probability. -/
theorem Solves.recenter (h : Solves Ω' μ ψ) (hr : Ω.IsPotential r) (he : Ω.perturb r hr = Ω') :
    ∃ c : ℝ, ∃ h' : Solves Ω μ (fun x => r x + ψ x + c),
      Ω.perturb _ h'.isPotential = Ω'.perturb ψ h.isPotential := by
  subst Ω'
  have := h.probability
  have := nonempty_of_isProbabilityMeasure μ
  have hs := (KahlerForm.isPotential_perturb_iff hr).mp h.isPotential
  obtain ⟨c, hc⟩ := normalize hs
  have ht := hs.add_const c
  have hform : Ω.perturb _ ht = (Ω.perturb r hr).perturb ψ h.isPotential :=
    (KahlerForm.perturb_add_const hs c).trans (KahlerForm.perturb_perturb hr h.isPotential).symm
  have hm := h.volume_eq
  rw [volume_invariant hr, ← hform] at hm
  exact ⟨c, ⟨hc, ht, hm⟩, hform⟩

theorem Solves.same_metric [ConnectedSpace M] (h : Solves Ω μ φ) (h' : Solves Ω' μ ψ)
    (hr : Ω.IsPotential r) (he : Ω.perturb r hr = Ω') :
    Ω.perturb φ h.isPotential = Ω'.perturb ψ h'.isPotential ∧
      ∃ c : ℝ, ∀ x, φ x = r x + ψ x + c := by
  obtain ⟨c, hs, heq⟩ := h'.recenter hr he
  have hu := h.unique hs
  subst φ
  exact ⟨heq, c, fun _ => rfl⟩

end UniformSkoda.Kolodziej
