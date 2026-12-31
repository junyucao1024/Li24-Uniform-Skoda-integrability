module

public import CalabiYau.MongeAmpere.Operator
import CalabiYau.Geometry.Complex.Forms.Positive
import Mathlib.Tactic.TypeStar

/-!
# Comparison at a contact point

For smooth strictly positive potentials the sublevel comparison needed in
Li, Theorem 3.1, only uses the complex Hessian at one maximum. In particular
there is no regularity assertion about the boundary of the sublevel set.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff Topology
open Set ContinuousAlternatingMap

namespace UniformSkoda.Kolodziej

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
variable {Ω : KahlerForm n M} {φ ψ : M → ℝ} {r s t : ℝ}

/-- Normalization by the attained supremum. -/
def Normalized (φ : M → ℝ) : Prop := IsGreatest (range φ) 0

omit [TopologicalSpace M] in
theorem Normalized.nonpos (hφ : Normalized φ) (x : M) : φ x ≤ 0 :=
  hφ.2 (mem_range_self x)

theorem normalize [CompactSpace M] [Nonempty M] (hφ : Ω.IsPotential φ) :
    ∃ c : ℝ, Normalized (fun x => φ x + c) := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.1.continuous.continuousOn
  refine ⟨-φ p, ⟨p, by simp⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa [← sub_eq_add_neg] using sub_nonpos.mpr (show φ x ≤ φ p from hp (mem_univ x))

/-- At a local maximum of `r ψ - φ` one has
`ω + ddᶜφ ≥ r(ω + ddᶜψ)`. Taking determinants gives a factor of `rⁿ`. -/
theorem at_contact (hφ : Ω.IsPotential φ) (hψ : Ω.IsPotential ψ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {p : M} (hp : IsLocalMax (r • ψ - φ) p) :
    r ^ n * Ω.mongeAmpere ψ p ≤ Ω.mongeAmpere φ p := by
  have hs := (hψ.smul hr hr').1
  have h := isNonneg_neg_mddbar_of_isLocalMax (φ := r • ψ - φ) (hs.sub hφ.1) hp
  rw [mddbar_sub hs hφ.1, mddbar_smul hψ.1] at h
  have hle : ((Ω p + mddbar n φ p) - r • (Ω p + mddbar n ψ p)).IsNonneg := by
    refine ⟨(hφ.2 p).1.sub ((hψ.2 p).1.smul r), fun v => ?_⟩
    have h₁ := h.2 v
    have h₂ := mul_nonneg (sub_nonneg.mpr hr') ((Ω.isPositive p).isNonneg.2 v)
    simp only [Pi.sub_apply, Pi.smul_apply, neg_apply, sub_apply,
      smul_apply, add_apply, smul_eq_mul] at h₁ ⊢
    linarith
  have hdet := pow_le_relDet_of_isNonneg_sub_smul (hψ.2 p) (hφ.2 p).1 hr hle
  rw [mul_comm, KahlerForm.mongeAmpere, KahlerForm.mongeAmpere,
    ← relDet_mul_relDet (β := Ω p + mddbar n φ p) (Ω.isPositive p) (hψ.2 p)]
  exact mul_le_mul_of_nonneg_left hdet (KahlerForm.mongeAmpere_pos hψ p).le

/-- The comparison on one smaller sublevel is strict, so a global
contact point cannot belong to it. This controls the entire function. -/
theorem compare [CompactSpace M] [Nonempty M]
    (hφ : Ω.IsPotential φ) (hψ : Ω.IsPotential ψ) (hzero : Normalized ψ)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hlt : ∀ p, φ p < -s - t → Ω.mongeAmpere φ p < r ^ n * Ω.mongeAmpere ψ p) :
    {x | φ x < -(s + 2 * t)} ⊆ {x | ψ x < -(t / r)} := by
  have hc : Continuous (r • ψ - φ) := (hψ.1.continuous.const_smul r).sub hφ.1.continuous
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hge : -s - t ≤ φ p := le_of_not_gt fun h =>
    (hlt p h).not_ge (at_contact hφ hψ hr.le hr' (hp.isLocalMax Filter.univ_mem))
  intro x hx
  have hm : (r • ψ - φ) x ≤ (r • ψ - φ) p := hp (mem_univ x)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
  change φ x < -(s + 2 * t) at hx
  change ψ x < -(t / r)
  rw [← neg_div, lt_div_iff₀ hr]
  linarith [mul_nonpos_of_nonneg_of_nonpos hr.le (hzero.nonpos p)]

end UniformSkoda.Kolodziej
