module

public import UniformSkoda.Paper.Density

/-!
# Graph density under two embeddings of a fibre

Li §1, (2). Two parametrizations of the total family may take values in
different measurable spaces. Their graph formulas agree if they induce
the same base function on the open chart and describe the same points
of one fixed fibre through measurable embeddings. No lift of the full
chart to the fibre, nor any measurable structure on a graph image, is
required.
-/

public section
noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace UniformSkoda.GraphDensityAt

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure X} {i : X → Y} {j : X → Z} {r : Y → ℂ} {s : Z → ℂ} {t : ℂ}
    {a b : ℕ} {f : Ambient a b → Y} {g : Ambient a b → Z}
    {V : Set (Ambient a b)} {c : Ambient a b → ℂ}

private theorem map_fibre (hi : MeasurableEmbedding i) (hj : MeasurableEmbedding j)
    (hV : IsOpen V) (hr : EqOn (r ∘ f) (s ∘ g) V)
    (he : ∀ w ∈ V, r (f w) = t → ∃ x, i x = f w ∧ j x = g w)
    (h : GraphDensityAt (ν.map i) r t f V c) :
    GraphDensityAt (ν.map j) s t g V c := by
  intro U hU σ hd hm hp hb hn k hk
  have hbase (z) (hz : z ∈ U) : r (f (σ z)) = t := (hr (hm hz)).trans (hb z hz)
  have hderiv (z) (hz : z ∈ U) : basePartial r f (σ z) = basePartial s g (σ z) :=
    basePartial_congr (t := id) (f := r ∘ f) (g := s ∘ g)
      (eventuallyEq_of_mem (hV.mem_nhds (hm hz)) (fun _ hw => hr hw))
  have hpoint (z) (hz : z ∈ U) := he (σ z) (hm hz) (hbase z hz)
  have himage : i ⁻¹' ((f ∘ σ) '' U) = j ⁻¹' ((g ∘ σ) '' U) := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      obtain ⟨y, hy, hy'⟩ := hpoint z hz
      exact ⟨z, hz, hy'.symm.trans (congrArg j (hi.injective (hy.trans hx)))⟩
    · rintro ⟨z, hz, hx⟩
      obtain ⟨y, hy, hy'⟩ := hpoint z hz
      exact ⟨z, hz, hy.symm.trans (congrArg i (hj.injective (hy'.trans hx)))⟩
  obtain ⟨K, hK, hkj⟩ := hi.exists_measurable_extend (hk.comp hj.measurable)
    (fun _ => inferInstance)
  have hgraph := h U hU σ hd hm hp hbase (fun z hz => (hderiv z hz).trans_ne (hn z hz)) K hK
  rw [hi.restrict_map, hi.lintegral_map, himage] at hgraph
  rw [hj.restrict_map, hj.lintegral_map]
  refine Eq.trans ?_ (hgraph.trans ?_)
  · exact congrArg (fun l : X → ℝ≥0∞ => ∫⁻ x in j ⁻¹' ((g ∘ σ) '' U), l x ∂ν) hkj.symm
  · refine setLIntegral_congr_fun hU.measurableSet ?_
    intro z hz
    obtain ⟨x, hx, hx'⟩ := hpoint z hz
    dsimp only
    rw [hderiv z hz, ← hx, ← hx', show K (i x) = k (j x) from congrFun hkj x]

/-- The fibre formula (2) is independent of its ambient realization. Only
the base functions need to agree off the chosen fibre. -/
theorem map_fibre_iff (hi : MeasurableEmbedding i) (hj : MeasurableEmbedding j)
    (hV : IsOpen V) (hr : EqOn (r ∘ f) (s ∘ g) V)
    (he : ∀ w ∈ V, r (f w) = t → ∃ x, i x = f w ∧ j x = g w) :
    GraphDensityAt (ν.map i) r t f V c ↔ GraphDensityAt (ν.map j) s t g V c := by
  refine ⟨map_fibre hi hj hV hr he, map_fibre hj hi hV hr.symm ?_⟩
  intro w hw ht
  obtain ⟨x, hx, hx'⟩ := he w hw ((hr hw).trans ht)
  exact ⟨x, hx', hx⟩

end UniformSkoda.GraphDensityAt
