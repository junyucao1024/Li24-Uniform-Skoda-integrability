module

public import UniformSkoda.MongeAmpere.Image

/-!
# Theorem 1.4 from homogeneous equations

This version is directly applicable to the worked examples. In
particular the volume on the analytic fibre has to project to the
normalized volume of the specified algebraic form.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}
    {F : AlgebraicFamily s d k}

/-- The normalized Calabi–Yau measures of the homogeneous family,
with existence, uniqueness, Ricci curvature and the uniform bounds. -/
@[expose] def Bound (A : CurveChart s) (m : ℕ) (η : F.Trivialization (n + 1)) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧
    ∃ (ν : Measure (ℂ × Point d)) (μ : Measure (F.fibre (A.away t))),
      (∀ ν', VolumeAt A η t (A.away t) ν' ↔ ν' = ν) ∧ 0 < ν univ ∧ ν univ < ⊤ ∧
      IsProbabilityMeasure μ ∧ μ.map Subtype.val = projectVolume ν ∧
      MongeAmpere.CalabiYauBound n Subtype.val m t μ C

/-- Solve and estimate directly from the polynomial family and
the canonical generator, allowing degenerations at zero. -/
theorem theorem_1_4 (A : CurveChart s) (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    Bound A m η := by
  obtain ⟨δ, α, B, hδ, hα, hB, h⟩ := theorem_1_3 A F m hm hs hr hc η
  obtain ⟨r, hr, hreg⟩ := Metric.mem_nhdsWithin_iff.mp (eventually_regular A F hs hr hc)
  obtain ⟨C, hC, hb⟩ := MongeAmpere.projective_uniform n hα hB
  refine ⟨min (min δ r) 1, C, lt_min (lt_min hδ hr) zero_lt_one, min_le_right _ _, hC, ?_⟩
  intro t ht hmin
  obtain ⟨hδr, ht1⟩ := lt_min_iff.mp hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp hδr
  obtain ⟨hU, q, ν, hq, hv, hp, hf, hμ, hout, hu⟩ := h t ht htδ
  have hn := norm_pos_iff.mp ht
  have heq : A.away t = q := (hq _).mp ((above_iff A hU hn _).mpr rfl)
  subst q
  have hK := F.isCompact_fibre A hU hn
  have hl : 0 < logLength t := neg_pos.mpr (Real.log_neg ht ht1)
  have ha : MongeAmpere.Regular n (F.fibre (A.away t)) (projectVolume ν) :=
    hreg (a := t) ⟨mem_ball_zero_iff.mpr htr, hn⟩ η ν ((hv ν).mpr rfl) hp hf
  obtain ⟨μ, hρ, he, hMA⟩ := hb hK (hc _) hμ hout ha hm hl hu
  exact ⟨hU, ν, μ, hv, hp, hf, hρ, he, hMA⟩

end UniformSkoda.Paper
