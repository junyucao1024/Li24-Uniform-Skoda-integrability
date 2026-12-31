module

public import UniformSkoda.Descent.Measure
public import UniformSkoda.Uniform

/-!
# Applying Theorem 2.9 to the actual measures on a smooth model

The orders of the canonical form need only be given in the chosen
coordinate atlas. Each compact piece gives a genuine measure on the
whole fibre. Apply the four-quantifier estimate to this measure, then
use the finite covering of the central fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric
open scoped Topology ENNReal

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {n m : ℕ}
    {S : Snc.Family E X I (n + 1)} [MeasurableSpace X] [BorelSpace X]
    {L : Model X} {μ : ℂ → Measure X}
    {b : (c : Chart X) → Option (Fin c.p) → ℝ}

theorem one_piece (h : S.KahlerPotentials) (hπ : L.π = S.π) (hs : L.atlas ⊆ S.model.atlas)
    (ho : L.Orders m b) (hμ : L.ClassUpper μ m b) (c : Chart X) (hc : c ∈ L.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ β ≤ α, (∫⁻ x in L.fibre t ∩ c.core, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A := by
  obtain ⟨P,V,_,hv,rfl⟩ := hs hc
  obtain ⟨a,ha,hz,hle,hm⟩ := extend_weights P (ho _ hc).1 (ho _ hc).2
  have hloc := local_class P V hv hπ hc hμ hle hm
  obtain ⟨ρ,s,_,_,_,_,happly⟩ := Original.theorem_2_9 S h one_pos
  obtain ⟨δ,α,A,hδ,hα,hA,hbound⟩ := happly a ha hz (pieceMeasure P μ) (hloc.classBound ρ s)
  refine ⟨α,A,hα,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)] with t ht hsmall
  intro u hu β hβ
  have hb := (hbound t (norm_pos_iff.mpr ht) (mem_ball_zero_iff.mp hsmall)).2
  have he := (Snc.Family.fibre_estimate_iff (pieceMeasure P μ t) α A).mp hb u hu
  rw [piece_map,Measure.restrict_restrict'
    (show MeasurableSet (S.fibre t ∩ P.core) from
      (S.model.isClosed_fibre t).measurableSet.inter (P.toChart V hv).isCompact_core.measurableSet),
    inter_eq_self_of_subset_right inter_subset_left] at he
  have heq : L.fibre t = S.fibre t := by rw [Model.fibre,Snc.Family.fibre,hπ]
  rw [heq]
  refine le_trans ?_ he
  apply setLIntegral_mono' ((S.model.isClosed_fibre t).measurableSet.inter
    (P.toChart V hv).isCompact_core.measurableSet)
  exact fun x hx => weight_le_of_nonpos hβ (hu.fibreNormalized.nonpos ⟨x,hx.1⟩)

/-- A subatlas suffices. The pullback has to pass the analytic disc
test on the smooth family, including discs lying in a polar set. -/
theorem uniform_of_orders (h : S.KahlerPotentials) (hπ : L.π = S.π)
    (hs : L.atlas ⊆ S.model.atlas) (ho : L.Orders m b) (hμ : L.ClassUpper μ m b) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      (∫⁻ x in L.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨s,hc,hcov⟩ := L.finite_cover
  obtain ⟨α,A,hα,hA,hb⟩ := L.uniform_union_of_core
    (one_piece h hπ hs ho hμ) s hc
  refine ⟨α,A,hα,hA,?_⟩
  filter_upwards [hb,hcov] with t ht ht'
  intro u hu
  exact (lintegral_mono_set (subset_inter (Subset.refl _) ht')).trans (ht u hu α le_rfl)

end UniformSkoda.Descent
