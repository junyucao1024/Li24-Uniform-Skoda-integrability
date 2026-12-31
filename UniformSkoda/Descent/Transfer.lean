module

public import UniformSkoda.Descent.ByParts
public import UniformSkoda.TransportMeasure
import UniformSkoda.Skoda.MeasurableWeight

/-!
# Descending Theorem 2.9 along the punctured fibre isomorphisms

Lifting the probability gives a measure on the new total space. Its
restriction to the compact fibre pushes forward to the given measure.
The bound is applied to the unchanged singular function composed with
the projection. Its exponential is measured on the fibre only.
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

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : X → Y} {N : ℕ} {A : FSFamily Y} {vol : ℂ → Measure Y}

/-- The fibre bounds on the semistable family imply those on the
original family in every sufficiently small nonzero parameter. -/
theorem transfer (h : S.KahlerPotentials) (hπ : L.π = S.π) (hs : L.atlas ⊆ S.model.atlas)
    (ho : L.Orders m b) (hN : 0 < N)
    (hc : ∀ c ∈ L.atlas, c.ImageClassUpper L F vol N m (b c)) (hF : Continuous F)
    (hi : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), BijOn F (L.fibre τ) (A.fibre (τ ^ N)))
    (hp : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, A.Normalized (τ ^ N) u → S.Normalized τ (u ∘ F)) :
    A.HasSkodaEstimate (fun t => normalizedMeasure (vol t)) := by
  have hμ := Model.classUpper_liftMeasure hF (hi.mono fun _ hi => hi.injOn) hc
  obtain ⟨α,C,hα,hC,hb⟩ := uniform_of_orders h hπ hs ho hμ
  obtain ⟨δ,hδ,hroot⟩ := small_pow_roots hN
    (hb.and (hi.and (hp.and L.eventually_isCompact_fibre)))
  refine ⟨δ,α,C,hδ,hα,hC,?_⟩
  intro t ht ht' u hu
  obtain ⟨τ,rfl,hb',hi',hp',hk⟩ := hroot t ht ht'
  have hm := Model.map_liftMeasure hF hk hi'.injOn (normalizedMeasure (vol (τ ^ N)))
  rw [hi'.image_eq] at hm
  have hf := Skoda.aemeasurable_exponentialWeight_restrict
    (A.isClosed_fibre (τ ^ N)).measurableSet hu.1 α (normalizedMeasure (vol (τ ^ N)))
  rw [← hm] at hf ⊢
  rw [lintegral_map' hf hF.measurable.aemeasurable]
  exact hb' _ (hp' u hu)

end UniformSkoda.Descent
