module

public import UniformSkoda.WeightedGraphDensity
public import UniformSkoda.WeightedBasePartial

/-!
# The graph formula in an ambient space

The fibre volume can be regarded as a measure on the total family or
on a larger space by a measurable embedding. Neither view changes any
graph integral. The graph formula also depends only on the restriction
of the parametrization and the coefficient to the specified open set.
-/

public section
noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace UniformSkoda.GraphDensityAt

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {p q : ℕ} {μ : Measure X} {s : ℂ} {t : Y → ℂ}
    {f : Ambient p q → X} {V : Set (Ambient p q)} {g : Ambient p q → ℂ}

/-- The same formula after extending the measure by a measurable embedding. -/
theorem map_iff {e : X → Y} (he : MeasurableEmbedding e) :
    GraphDensityAt (μ.map e) t s (e ∘ f) V g ↔ GraphDensityAt μ (t ∘ e) s f V g := by
  constructor
  · intro h U hU σ hd hm hp hb hn k hk
    obtain ⟨K, hK, rfl⟩ := he.exists_measurable_extend hk (fun _ => inferInstance)
    have h' := h U hU σ hd hm hp hb hn K hK
    rw [Function.comp_assoc, image_comp, he.restrict_map,
      he.injective.preimage_image, he.lintegral_map] at h'
    exact h'
  · intro h U hU σ hd hm hp hb hn k hk
    rw [Function.comp_assoc, image_comp, he.restrict_map,
      he.injective.preimage_image, he.lintegral_map]
    exact h U hU σ hd hm hp hb hn (k ∘ e) (hk.comp he.measurable)

theorem congr {ν : Measure Y} {a b : Ambient p q → Y} {g' : Ambient p q → ℂ}
    (h : GraphDensityAt ν t s a V g) (hV : IsOpen V) (he : EqOn a b V) (hg : EqOn g g' V) :
    GraphDensityAt ν t s b V g' := by
  intro U hU σ hd hm hp hb hn k hk
  have he' : EqOn (a ∘ σ) (b ∘ σ) U := fun _ hz => he (hm hz)
  have hv (z) (hz : z ∈ U) : basePartial t a (σ z) = basePartial t b (σ z) :=
    basePartial_congr (eventuallyEq_of_mem (hV.mem_nhds (hm hz)) (fun _ h' => he h'))
  rw [← image_congr he', h U hU σ hd hm hp (fun z hz => (congrArg t (he (hm hz))).trans
    (hb z hz)) (fun z hz => (hv z hz).trans_ne (hn z hz)) k hk]
  refine setLIntegral_congr_fun hU.measurableSet ?_
  intro z hz
  dsimp only
  rw [hg (hm hz), hv z hz, he (hm hz)]

theorem of_empty {ν : Measure Y} {a : Ambient p q → Y} :
    GraphDensityAt ν t s a ∅ g := by
  intro U _ σ _ hm _ _ _ k _
  have hU : U = ∅ := eq_empty_of_forall_notMem fun _ hz => hm hz
  simp [hU]

end UniformSkoda.GraphDensityAt
