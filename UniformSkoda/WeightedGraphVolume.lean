module

public import UniformSkoda.WeightedGraph
import UniformSkoda.LogSimplex

/-!
# Volume on the image of a power chart

Li, §3.2. On each branch of the inverse of the independent powers, the
definition on a holomorphic graph in the original variables supplies the
local volume formula. Real change of variables gives the pullback density.
The multiplicity estimate then bounds both integrals, allowing arbitrary
overlaps and an arbitrary nonnegative measurable test function.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q N : ℕ} {a b τ : ℂ} {e m : Option (Fin p) → ℕ}
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Ambient p q → Y} {g : Ambient p q → ℂ}

/-- A positive power preserves convergence through the punctured disc. -/
theorem tendsto_pow_punctured (hN : 0 < N) :
    Tendsto (fun τ : ℂ => τ ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [id_eq, zero_pow hN.ne'] using
      ((tendsto_id' (x := 𝓝[≠] (0 : ℂ)) (y := 𝓝 0)).mpr nhdsWithin_le_nhds).pow N
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact pow_ne_zero _ (show τ ≠ 0 from hτ)

/-- Small nonzero upstairs parameters give small nonzero downstairs
parameters. -/
theorem GraphVolume.base_change {vol : ℂ → Measure Y}
    (hv : GraphVolume vol f a m g) (hN : 0 < N) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), GraphVolumeAt (vol (τ ^ N)) f a m g (τ ^ N) := by
  exact (tendsto_pow_punctured hN).eventually hv

/-- The coefficient change for one local inverse of the independent powers. -/
theorem GraphVolumeAt.lintegral_patch (hv : GraphVolumeAt ν f a m g (τ ^ N))
    (he : ∀ i, 0 < e i) (hem : ∀ i, e i * m i = N)
    (hab : b ^ N = a) (hb : b ≠ 0) (hτ : τ ≠ 0)
    {V : Set (LogSpace p q)} (ho : IsOpen V) (hV : V ⊆ independentDomain p q (τ / b))
    {r : LogSpace p q → LogSpace p q} (hinv : LeftInvOn r (independentPowers e) V)
    (hr : DifferentiableOn ℂ r (independentPowers e '' V))
    (h : Y → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ y in (f ∘ powerCoordinates e ∘ cartesianFibre (τ / b)) '' V, h y ∂ν) =
      ∫⁻ z in V, powerFibreDensity a m e g (τ / b) z *
        h (f (powerCoordinates e (cartesianFibre (τ / b) z))) := by
  let : (volume : Measure (LogSpace p q)).IsAddHaarMeasure := logSpace_haar p q
  let σ := powerCoordinates e ∘ cartesianFibre (τ / b) ∘ r
  obtain ⟨hd, hmap, hp, ht⟩ := powerFibre_graph he hem hab hb hτ hV hinv hr
  have hgraph := hv _ (isOpenMap_independentPowers he V ho) σ hd hmap hp ht h hh
  have him : (f ∘ σ) '' (independentPowers e '' V) =
      (f ∘ powerCoordinates e ∘ cartesianFibre (τ / b)) '' V := by
    rw [← Set.image_comp]
    exact Set.image_congr fun w hw => by simp only [σ, Function.comp_apply, hinv hw]
  have hderiv (w : LogSpace p q) (_ : w ∈ V) :
      HasFDerivWithinAt (independentPowers e) (fderiv ℝ (independentPowers e) w) V w :=
    ((differentiable_independentPowers e w).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [him, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ho.measurableSet
    hderiv hinv.injOn] at hgraph
  refine hgraph.trans (setLIntegral_congr_fun ho.measurableSet ?_)
  intro z hz
  simp only [powerFibreDensity, σ, Function.comp_apply, hinv hz, mul_assoc]

variable [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]

/-- Both directions of the volume comparison. The number of lifts at a
point is bounded by the independent ramification degrees. -/
theorem GraphVolumeAt.lintegral_power (hv : GraphVolumeAt ν f a m g (τ ^ N))
    (he : ∀ i, 0 < e i) (hem : ∀ i, e i * m i = N)
    (hab : b ^ N = a) (hb : b ≠ 0) (hτ : τ ≠ 0)
    (hf : ContinuousOn f (Branches.punctured p q)) (hi : InjOn f (Branches.punctured p q))
    {K : Set (LogSpace p q)} (hK : MeasurableSet K) (hKS : K ⊆ independentDomain p q (τ / b)) :
    let P := f ∘ powerCoordinates e ∘ cartesianFibre (τ / b)
    MeasurableSet (P '' K) ∧ ∀ h : Y → ℝ≥0∞, Measurable h →
      (∫⁻ y in P '' K, h y ∂ν) ≤
        (∫⁻ z in K, powerFibreDensity a m e g (τ / b) z * h (P z)) ∧
      (∫⁻ z in K, powerFibreDensity a m e g (τ / b) z * h (P z)) ≤
        (↑(∏ j, e (some j)) : ℝ≥0∞) * ∫⁻ y in P '' K, h y ∂ν := by
  have hs := div_ne_zero hτ hb
  refine lintegral_image_of_bounded_multiplicity_local ?_
    (encard_powerFibre_le hs he hi) hK hKS
  intro z hz
  obtain ⟨V, r, hzV, ho, hsub, hinv, hr⟩ := local_inverse_independentPowers he hz
  refine ⟨V, hzV, ho, hsub, ?_, hv.lintegral_patch he hem hab hb hτ ho hsub hinv hr⟩
  let := ho.polishSpace
  have hc := continuousOn_iff_continuous_domRestrict.mp
    ((continuousOn_powerFibre hs he hf).mono hsub)
  apply hc.measurableEmbedding
  apply injOn_iff_injective.mp
  intro x hx y hy h
  have hxy := hi (mapsTo_powerFibre hs he (hsub hx)) (mapsTo_powerFibre hs he (hsub hy)) h
  exact hinv.injOn hx hy (congrArg independentProjection hxy)

end UniformSkoda
