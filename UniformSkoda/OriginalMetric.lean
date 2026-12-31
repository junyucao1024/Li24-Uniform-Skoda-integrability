module

public import UniformSkoda.OriginalMA
public import UniformSkoda.MongeAmpere.Common

/-!
# Li §§3.2–3.3 and independence of the Ricci-flat metric

First one system of sections supplies a common radius, an atlas and
a Ricci-flat form for all systems. The uniform bounds for normalized
potentials may depend on the system. For a fixed pair the change of
normalization is bounded using the finite pole orders from §3.2.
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


open Punctured.ComplexFibre

/-- Each sufficiently small original fibre carries one Ricci-flat form
for the given polarization. The quantifier over all embeddings occurs
inside `CommonMetric`, after the radius and that form are fixed. -/
theorem theorem_1_4_independent (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
        t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        EquationTwo π A n t (probability π A n t) ∧
        Sheaf.Embedding.CommonMetric π L n t (probability π A n t) := by
  have := isProper_of_isProjective hp
  obtain ⟨s, A, hA, h0, he, h⟩ := theorem_1_4 π hp hL hc hη
  obtain ⟨m, ⟨e⟩, hm⟩ := (he.and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, _, hδ, hd, -, hb⟩ := h m hm e
  refine ⟨s, A, hA, h0, he, δ, hδ, hd, ?_⟩
  intro t ht htδ
  obtain ⟨htA, htp, hμ, hsol⟩ := hb t ht htδ
  have : ConnectedSpace (ComplexFibre π (A.chart t)) :=
    (connectedFibre_iff_pullback π _ htp).mpr (hc _ htp)
  exact ⟨htA, htp, hμ, e.commonMetric hm (neg_pos.mpr (Real.log_neg ht (htδ.trans_le hd))) hsol⟩

/-- The actual solutions for any two fixed systems of sections differ
by the scaled relative potential and a uniformly bounded constant.
Here K is the same bound as for that relative potential. -/
theorem theorem_1_4_changeMetric (hp : AlgebraicGeometry.IsProjective π)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ)))
    {s : R} (A : CurveChart s) (hA : A.chart 0 = p)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (e : Sheaf.Embedding L (complexBase π) m)
    (f : Sheaf.Embedding L (complexBase π) k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      EquationTwo π A n t (probability π A n t) ∧
      (∀ x : ComplexFibre π (A.chart t), |e.relativePotential f x / logLength t| ≤ K) ∧
      ∃! φ, MongeAmpere.Equation n (toProjective e.map e.projection_eq) m t
        (probability π A n t) φ ∧
        ∃! ψ, MongeAmpere.Equation n (toProjective f.map f.projection_eq) k t
          (probability π A n t) ψ ∧
          ∃ c : ℝ, |c| ≤ K ∧ (∀ x, φ x = e.relativePotential f x / logLength t + ψ x + c) ∧
            ∀ x, |φ x - ψ x| ≤ 2 * K := by
  have := isProper_of_isProjective hp
  have hs : p s = 0 := by rw [← hA]; exact A.parameter _ A.zero
  obtain ⟨K, hK, hks⟩ := e.scaled_relativePotential_bound f hm hk A hs
  obtain ⟨δ, _, hδ, hd, -, hb⟩ := theorem_1_4_parameter π hp hc hη A hA hm e
  refine ⟨K, hK, ?_⟩
  filter_upwards [hks, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ),
    self_mem_nhdsWithin] with t h ht hn
  have htδ := mem_ball_zero_iff.mp ht
  have ht' := norm_pos_iff.mpr (show t ≠ 0 from hn)
  obtain ⟨-, htp, hμ', hb'⟩ := hb t ht' htδ
  have hμ := (hμ' _).mpr rfl
  have hsol := hb' _ hμ
  have hl : 0 < logLength t := neg_pos.mpr (Real.log_neg ht' (htδ.trans_le hd))
  have : ConnectedSpace (ComplexFibre π (A.chart t)) :=
    (connectedFibre_iff_pullback π _ htp).mpr (hc _ htp)
  obtain ⟨φ, hφ, hu⟩ := hsol.1.1
  obtain ⟨-, -, _, _, _, -, hg⟩ := e.commonMetric hm hl hsol
  obtain ⟨-, _, -, ⟨ψ, hψ, hv⟩, -⟩ := hg k hk f
  exact ⟨hμ, h, φ, ⟨hφ, ψ, ⟨hψ, e.compare_potentials f hm hk hl hsol h hφ hψ⟩,
    fun _ h' => hv _ h'.1⟩, fun _ h' => hu _ h'.1⟩

end UniformSkoda.Original
