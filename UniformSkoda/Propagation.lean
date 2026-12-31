module

public import UniformSkoda.Heights
public import UniformSkoda.RegularMove

/-!
# Propagation across the whole central fibre

Li, Lemma 2.3, Proposition 2.4 and Lemma 2.6. First work on a connected
component of the smooth open stratum. The vertex height gives a common
upper bound on each fixed neighbourhood there, with error of order
`1 / logLength t`. The ball submean argument propagates a matching lower
bound. Extrapolating inside the logarithmic tube then reaches every slice,
including the other vertices. This avoids any induction from convex
boundary data or any appeal to a new semistable model.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda.Model

variable {X : Type*} [TopologicalSpace X] {M : Model X} {s : Finset (Chart X)}
  {ι : Type*} {l : Ultrafilter ι} {t : ι → ℂ} {u : ι → X → EReal}

/-- A regular face meeting a connected component of the open stratum is
entirely contained in that component. -/
theorem patch_subset_component {c : Chart X} (hc : c ∈ M.atlas)
    {i : Option (Fin c.p)} {x : X}
    (h : (c.patch i ∩ connectedComponentIn M.regular x).Nonempty) :
    c.patch i ⊆ connectedComponentIn M.regular x := by
  obtain ⟨y, hy, hy'⟩ := h
  rw [connectedComponentIn_eq hy']
  exact (c.isPreconnected_patch i).subset_connectedComponentIn hy (M.patch_regular hc i)

/-- Propagation along a single component followed by logarithmic
extrapolation in the destination chart. -/
theorem allSlices_of_height (ht : Tendsto t (l : Filter ι) (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in (l : Filter ι), M.Normalized (t n) (u n))
    (ha : ∀ c ∈ s, c ∈ M.atlas) (hc : M.fibre 0 ⊆ ⋃ c ∈ s, c.small)
    {x : X} {H : ℝ} (hH : 0 ≤ H)
    (hhi : ∀ᶠ n in (l : Filter ι),
      -H ∈ heights s (connectedComponentIn M.regular x) (t n) (u n))
    {d : Chart X} (hd : d ∈ s) {j : Option (Fin d.p)}
    (hj : (d.patch j ∩ connectedComponentIn M.regular x).Nonempty) :
    AllSlices l t u d := by
  let S := connectedComponentIn M.regular x
  let b n := sSup (heights s S (t n) (u n))
  have hbdd : ∀ᶠ n in (l : Filter ι), BddAbove (heights s S (t n) (u n)) :=
    M.eventually_heights_bddAbove ht hu ha
  have hb : ∀ᶠ n in (l : Filter ι), -H ≤ b n := by
    filter_upwards [hbdd, hhi] with n hb' hn
    exact le_csSup hb' hn
  have hub (c : Chart X) (hc' : c ∈ s) (i : Option (Fin c.p))
      (hi : (c.patch i ∩ S).Nonempty) :
      ∀ᶠ n in (l : Filter ι), SliceBound (u n ∘ c.lift (t n)) (vertex (c.length (t n)) i) (b n) :=
    hbdd.mono fun _ h => vertex_bound_csSup h hc' hi
  have hreg : S ⊆ M.regular := connectedComponentIn_subset _ _
  have hupper : ∀ y ∈ S, M.UpperAt l t u b y := by
    intro y hy
    obtain ⟨c, hs, z, hz, rfl⟩ := mem_iUnion₂.mp (hc (hreg hy).1)
    obtain ⟨i, hi⟩ := M.regular_in_chart (ha c hs) (c.coreDomain_subset (interior_subset hz))
      (hreg hy)
    exact M.upperAt_of_vertex ht hu (ha c hs) hz hi hb
      (hub c hs i ⟨c.map z, ⟨z, hi, rfl⟩, hy⟩)
  have hne : ∀ᶠ n in (l : Filter ι), (heights s S (t n) (u n)).Nonempty :=
    hhi.mono fun _ h => ⟨-H, h⟩
  obtain ⟨c, hs, i, hi, y, hy, hg⟩ := M.goodAt_from_heights ht ha hne
  have hy' := M.patch_subset_component (ha c hs) hi hy
  have href := M.patch_subset_component (ha d hd) hj
    (show d.map (d.reference j) ∈ d.patch j from
      mem_image_of_mem _ (d.reference_mem j))
  have hgood := M.goodAt_of_preconnected ht hu isPreconnected_connectedComponentIn hreg
    hupper hy' hg _ href
  exact M.allSlices_of_reference ht hu (ha d hd) hH hb (hub d hd j hj) hgood

/-- Passing between overlapping charts uses a common smooth point of the
central fibre. Its two local labels may be completely different. -/
theorem allSlices_overlap (ht : Tendsto t (l : Filter ι) (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in (l : Filter ι), M.Normalized (t n) (u n))
    (ha : ∀ c ∈ s, c ∈ M.atlas) (hc : M.fibre 0 ⊆ ⋃ c ∈ s, c.small)
    (c : Chart X) (hc' : c ∈ s) (d : Chart X) (hd : d ∈ s)
    (h : (M.regular ∩ (c.region ∩ d.region)).Nonempty)
    (hg : AllSlices l t u c) : AllSlices l t u d := by
  obtain ⟨x, hx, ⟨w, hw, hw'⟩, z, hz, hz'⟩ := h
  obtain ⟨i, hi⟩ := M.regular_in_chart (ha c hc') hw (hw' ▸ hx)
  obtain ⟨j, hj⟩ := M.regular_in_chart (ha d hd) hz (hz' ▸ hx)
  obtain ⟨H, hH, htop⟩ := hg
  refine M.allSlices_of_height ht hu ha hc hH (x := x) ?_ hd
    (j := j) ⟨x, ⟨z, hj, hz'⟩, mem_connectedComponentIn hx⟩
  filter_upwards [htop, ht.eventually (c.eventually_length (c.p + 1))] with n hn hL
  exact ⟨c, hc', i, ⟨x, ⟨w, hi, hw'⟩, mem_connectedComponentIn hx⟩,
    hn _ (vertex_inside hL.1 i)⟩

/-- A near maximum is in a fixed chart after partial selection by the
ultrafilter. A vertex of that chart provides the first component. -/
theorem first_chart (ht : Tendsto t (l : Filter ι) (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in (l : Filter ι), M.Normalized (t n) (u n))
    (ha : ∀ c ∈ s, c ∈ M.atlas) (hc : M.fibre 0 ⊆ ⋃ c ∈ s, c.small) :
    ∃ c ∈ s, AllSlices l t u c := by
  have hsub := M.eventually_subset_of_central
    (isOpen_iUnion fun c => isOpen_iUnion fun _ => c.isOpen_small) hc
  have hseed : ∀ᶠ n in (l : Filter ι), ∃ c ∈ s, ∃ r,
      Inside (c.length (t n)) r ∧ SlicePoint (u n ∘ c.lift (t n)) r (-1) := by
    filter_upwards [hu, ht.eventually self_mem_nhdsWithin,
      (ht.mono_right nhdsWithin_le_nhds).eventually hsub] with n h hn hs
    obtain ⟨x, hx, hv⟩ := h.exists_near_max
    obtain ⟨c, hc', hcx⟩ := mem_iUnion₂.mp (hs hx)
    have hmem : x ∈ M.fibre (t n) ∩ c.core := ⟨hx, c.small_subset_core hcx⟩
    rw [M.core_eq_image (ha c hc') hn] at hmem
    obtain ⟨z, hz, rfl⟩ := hmem
    exact ⟨c, hc', radial z, fun j => (show (1 : ℝ) ≤ c.p + 4 by
      linarith [Nat.cast_nonneg (α := ℝ) c.p]).trans (hz.1 j), z, rfl, hz.2.2, hv⟩
  obtain ⟨c, hcs, hseed'⟩ := ultra_finset hseed
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  let H := 2 * (c.p + 1 : ℝ) * (2 * P + 2)
  have hvertex : ∀ᶠ n in (l : Filter ι), ∃ i, SlicePoint (u n ∘ c.lift (t n))
      (vertex (c.length (t n)) i) (-H) := by
    filter_upwards [hu, hseed', ht.eventually self_mem_nhdsWithin,
      (tendsto_logLength.comp ht).eventually (eventually_ge_atTop 1),
      ht.eventually (c.eventually_length (c.p + 1))] with n h hs hn hl he
    obtain ⟨r, hr, hh⟩ := hs
    exact (h.tubePsh hn (ha c hcs) hP).vertex_of_point hp hl he.1 hr hh
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp hvertex
  obtain ⟨x, hx⟩ := c.patch_nonempty i
  have hx' : (c.patch i ∩ connectedComponentIn M.regular x).Nonempty :=
    ⟨x, hx, mem_connectedComponentIn (M.patch_regular (ha c hcs) i hx)⟩
  exact ⟨c, hcs, M.allSlices_of_height ht hu ha hc (show 0 ≤ H by dsimp [H]; positivity)
    (hi.mono fun _ h => ⟨c, hcs, i, hx', h⟩) hcs hx'⟩

/-- A uniform height on every slice of every chart of the fixed cover,
along an arbitrary ultrafilter tending to the puncture. -/
theorem allSlices_at_ultrafilter [T2Space X] (ht : Tendsto t (l : Filter ι) (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in (l : Filter ι), M.Normalized (t n) (u n))
    (ha : ∀ c ∈ s, c ∈ M.atlas) (hc : M.fibre 0 ⊆ ⋃ c ∈ s, c.small) :
    ∀ c ∈ s, AllSlices l t u c :=
  M.all_charts_of_overlap ha hc (M.first_chart ht hu ha hc) (M.allSlices_overlap ht hu ha hc)

end UniformSkoda.Model
