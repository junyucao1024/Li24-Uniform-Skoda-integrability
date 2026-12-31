module

public import UniformSkoda.OriginalMA
public import UniformSkoda.MongeAmpere.Scale

/-!
# Li §3.2 and Theorem 1.4 under finite base change

The relative volume before normalization gains the squared modulus
of the derivative. The probability is unchanged. Rescaling the
background length gives an exact formula for the new solution on
this very fibre, as well as a uniform bound.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory Filter Set
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open UniformSkoda.Canonical UniformSkoda.Connected
open scoped ENNReal Topology

namespace UniformSkoda.Original

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] {L : Z.Modules} [IsInvertibleModule Z L]

open Punctured.ComplexFibre MongeAmpere

/-- The multiplier in the formula for the potential uses the actual
logarithms even for a ramified non-monomial germ. -/
theorem theorem_1_4_baseChange (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 → (¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) →
          ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ τ : ℂ, 0 < ‖τ‖ → ‖τ‖ < δ →
            f τ ≠ 0 ∧ f τ ∈ A.chart.source ∧ A.chart (f τ) ≠ p ∧
            deriv f τ ≠ 0 ∧ (∃ ρ, Paper.InverseAt f ρ τ) ∧
            ∃ μ, EquationTwo π A n (f τ) μ ∧
              (∀ η : GlobalGenerator (complexBase π) (n + 1), ∀ ρ, Paper.InverseAt f ρ τ →
                ∀ ν, RawVolume A η (f τ) ν →
                  ∃ ντ, RawVolumeIn A η (f τ) ρ ντ ∧
                    ντ = ENNReal.ofReal (‖deriv f τ‖ ^ 2) • ν ∧ normalizedMeasure ντ = μ) ∧
              CalabiYauBound n (toProjective e.map e.projection_eq) m τ μ C ∧
              ∃! u, Equation n (toProjective e.map e.projection_eq) m (f τ) μ u ∧
                ∀ v, Equation n (toProjective e.map e.projection_eq) m τ μ v ↔
                  v = (logLength (f τ) / logLength τ) • u := by
  obtain ⟨s, A, hA, h0, he, h⟩ := theorem_1_3_baseChange π hp hL hc hη
  refine ⟨s, A, hA, h0, he, ?_⟩
  intro m hm e f hf hz hn
  obtain ⟨δ, α, B, hδ, hα, hB, hu⟩ := h m hm e f hf hz hn 1 zero_lt_one
  obtain ⟨r, C, hr, hC, hb⟩ := from_skoda (n := n) π hp hc A hA hm e hα hB
  obtain ⟨R', _, hR, hR', _, ht⟩ := theorem_1_4_parameter π hp hc hη A hA hm e
  obtain ⟨ε, hε, hε'⟩ := Metric.continuousAt_iff.mp hf.continuousAt _ (lt_min hr hR)
  refine ⟨min (min δ ε) 1, C, lt_min (lt_min hδ hε) zero_lt_one, min_le_right _ _, hC, ?_⟩
  intro τ hτ hmin
  obtain ⟨hδε, hτ1⟩ := lt_min_iff.mp hmin
  obtain ⟨hτδ, hτε⟩ := lt_min_iff.mp hδε
  have hr' := hε' (x := τ) (by rwa [dist_zero_right])
  rw [hz, dist_zero_right] at hr'
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp hr'
  obtain ⟨hn', hU, hp', hd, hi, hμ, hv, hsk⟩ := hu τ hτ hτδ
  have hq := (equationTwo_iff π A _ _).mpr hμ
  have hτl : 0 < logLength τ := neg_pos.mpr (Real.log_neg hτ hτ1)
  have htn := norm_pos_iff.mpr hn'
  have htl : 0 < logLength (f τ) := neg_pos.mpr (Real.log_neg htn (ht₂.trans_le hR'))
  have hnew := hb _ htn ht₁ hp' τ hτl _ hq fun u hψ =>
    hsk u (by rw [one_div]; exact normalized_iff_scaled.mp hψ)
  have hold := (ht _ htn ht₂).2.2.2 _ hq
  refine ⟨hn', hU, hp', hd, hi, _, hq, ?_, hnew, ?_⟩
  · intro η ρ hρ ν hν
    obtain ⟨w, wτ, hw, hwτ, heq, -, -, -, -, -, hnorm⟩ := hv η
    exact ⟨wτ, (hwτ ρ hρ wτ).mpr rfl, by rwa [(hw ν).mp hν], hnorm⟩
  · obtain ⟨u, hu, huniq⟩ := hold.1.1
    refine ⟨u, ⟨hu, ?_⟩, fun _ h => huniq _ h.1⟩
    have hu' := hu.change_length htl hτl
    exact fun v => ⟨fun hv => hnew.1.1.unique hv hu', fun heq => heq.symm ▸ hu'⟩

end UniformSkoda.Original
