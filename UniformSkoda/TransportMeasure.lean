module

public import UniformSkoda.Transport
public import UniformSkoda.WeightedRamifiedClass
public import UniformSkoda.Uniform

/-!
# Pullback of (4) to the actual ramified model

On a compact nearby fibre the map to the original family is injective.
Its restriction is a measurable embedding. We pull the normalized
measure back by this restriction and regard it as a measure on the
entire model supported on that fibre. Then the comparison on images of
charts implies exactly the class inequality of Theorem 2.9 upstairs.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace UniformSkoda.Model

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] (M : Model X) (F : X → Y)

/-- Pull a measure back to a fibre and extend it by zero to the model.
We only use this operation when the restricted map embeds the fibre. -/
@[expose] def liftMeasure (τ : ℂ) (μ : Measure Y) : Measure X :=
  (μ.comap ((M.fibre τ).domRestrict F)).map (Subtype.val : M.fibre τ → X)

theorem liftMeasure_restrict (τ : ℂ) (μ : Measure Y) :
    (M.liftMeasure F τ μ).restrict (M.fibre τ) = M.liftMeasure F τ μ := by
  rw [liftMeasure, Measure.restrict_map measurable_subtypeVal (M.isClosed_fibre τ).measurableSet,
    Subtype.coe_preimage_self, Measure.restrict_univ]

variable [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    {M F} {τ : ℂ} (hF : Continuous F)
    (hk : IsCompact (M.fibre τ)) (hi : InjOn F (M.fibre τ))

include hF hk hi in
theorem fibre_embedding : MeasurableEmbedding ((M.fibre τ).domRestrict F) := by
  have := isCompact_iff_compactSpace.mp hk
  exact ((hF.comp continuous_subtypeVal).isClosedEmbedding
    (injOn_iff_injective.mp hi)).measurableEmbedding

include hF hk hi in
/-- The lifted measure pushes forward to the original measure on the
image of the fibre. -/
theorem map_liftMeasure (μ : Measure Y) :
    ((M.liftMeasure F τ μ).restrict (M.fibre τ)).map F =
      μ.restrict (F '' M.fibre τ) := by
  rw [liftMeasure_restrict, liftMeasure,
    Measure.map_map hF.measurable measurable_subtypeVal, ← range_domRestrict]
  exact (fibre_embedding hF hk hi).map_comap μ

include hF hk hi in
/-- Uniqueness on the fibre. The original measure may have mass outside
the image and the candidate may have mass away from this fibre. -/
theorem eq_liftMeasure_iff (μ : Measure Y) (ν : Measure X) :
    ν.restrict (M.fibre τ) = M.liftMeasure F τ μ ↔
      (ν.restrict (M.fibre τ)).map F = μ.restrict (F '' M.fibre τ) := by
  constructor
  · intro h
    rw [h]
    simpa only [liftMeasure_restrict] using map_liftMeasure hF hk hi μ
  · intro h
    have he := fibre_embedding hF hk hi
    have hs := (MeasurableEmbedding.subtypeVal (M.isClosed_fibre τ).measurableSet).map_comap ν
    rw [Subtype.range_val] at hs
    rw [← hs, Measure.map_map hF.measurable measurable_subtypeVal, ← range_domRestrict] at h
    rw [← hs, liftMeasure]
    exact congrArg (Measure.map Subtype.val) (he.map_injective (h.trans (he.map_comap μ).symm))

include hF hk hi in
theorem liftMeasure_mass (μ : Measure Y) :
    M.liftMeasure F τ μ univ = μ (F '' M.fibre τ) := by
  have h := congrArg (fun ν : Measure Y => ν univ) (map_liftMeasure hF hk hi μ)
  simpa only [liftMeasure_restrict, Measure.map_apply hF.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] using h

include hF hk hi in
theorem lintegral_image (μ : Measure Y) {K : Set X} (hc : IsCompact K) (hK : K ⊆ M.fibre τ)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in F '' K, g y ∂μ) = ∫⁻ x in K, g (F x) ∂M.liftMeasure F τ μ := by
  have hs := (hc.image hF).measurableSet
  rw [← Measure.restrict_restrict_of_subset (image_mono (f := F) hK),
    ← map_liftMeasure hF hk hi, setLIntegral_map hs hg hF.measurable,
    Measure.restrict_restrict (hF.measurable hs), hi.preimage_image_inter hK]

variable [T2Space X]

variable {N m : ℕ} {vol : ℂ → Measure Y} {a : (c : Chart X) → Option (Fin c.p) → ℝ}

include hF in
/-- Li (4) for the normalized measures on the model. A measurable
function on the fibre extends along its closed embedding. The equality
of chart integrals uses injectivity only on that fibre. -/
theorem classUpper_liftMeasure
    (hinj : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), InjOn F (M.fibre τ))
    (hb : ∀ c ∈ M.atlas, c.ImageClassUpper M F vol N m (a c)) :
    M.ClassUpper (fun τ => M.liftMeasure F τ (normalizedMeasure (vol (τ ^ N)))) m a := by
  intro c hc
  obtain ⟨C, hC, h⟩ := hb c hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, hinj, M.eventually_isCompact_fibre, self_mem_nhdsWithin] with τ hτ hi hk hn
  intro f hf
  obtain ⟨g, hg, he⟩ := (fibre_embedding hF hk hi).exists_measurable_extend
    (hf.comp measurable_subtypeVal) (fun _ => inferInstance)
  have he' (x : X) (hx : x ∈ M.fibre τ) : g (F x) = f x := congrFun he ⟨x, hx⟩
  have hbound := hτ g hg
  have hK := hk.inter c.isCompact_core
  rw [lintegral_image hF hk hi _ hK inter_subset_left hg, ← c.independentBox_eq hn,
    ← c.lintegral_lift_innerBox hn (a c) (fun x => g (F x))] at hbound
  refine le_trans ?_ (hbound.trans ?_)
  · exact le_of_eq (setLIntegral_congr_fun hK.measurableSet fun x hx => (he' x hx.1).symm)
  · apply mul_le_mul_right
    refine le_of_eq (setLIntegral_congr_fun (isCompact_innerBox _ _ _).measurableSet ?_)
    intro z hz
    exact congrArg (_ * ·) (he' _ (M.lift_mem_fibre hc hn (innerBox_subset_tube _ _ _ hz)))

end UniformSkoda.Model
