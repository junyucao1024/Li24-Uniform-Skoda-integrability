module

public import UniformSkoda.Modification.Open
public import UniformSkoda.Kahler
public import UniformSkoda.Snc.RefineByParts

/-!
# The reduced auxiliary family and Proposition 2.4

The open restriction has the same small fibres. Its global labels are
realized rays. Connectedness of individual labels is not assumed. The
refinement in the integration-by-parts proof takes care of it.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold Metric TopologicalSpace
open scoped ContDiff Manifold

namespace Ground

variable {X I : Type*} [MetricSpace X] {d : ℕ} [ChartedSpace (Disc d) X]
  (S : Ground (Disc d) X I d)

/-- Extra facts for the last stage only. -/
structure Reduced : Prop where
  nonempty : ∀ i, (S.C i).Nonempty
  vertical : ∀ i, S.C i ⊆ S.fibre 0
  simple : ∀ x, S.π x = 0 →
    Snc.SimpleAt (ContinuousLinearEquiv.refl ℂ (Disc d)) S.π S.C x

theorem stays : ∀ᶠ s in 𝓝[≠] (0 : ℂ), S.fibre s ⊆ S.K.domain :=
  eventually_inside S.continuous S.proper S.K.isOpen fun _ hx => S.cover _ hx

namespace Reduced

variable {S} [IsManifold 𝓘(ℂ,Disc d) ω X] (h : S.Reduced)

@[expose] def family : Snc.Family (Disc d) S.K.region I d where
  ψ := ContinuousLinearEquiv.refl ℂ _
  π := S.π ∘ Subtype.val
  continuous := S.continuous.comp continuous_subtypeVal
  proper := by
    obtain ⟨r,hr,_,hc,hu⟩ := small_tube S.continuous S.proper S.K.isOpen
      (fun _ hx => S.cover _ hx)
    refine ⟨r,hr,Topology.IsInducing.subtypeVal.isCompact_preimage' hc ?_⟩
    rwa [Subtype.range_val]
  connected := by
    filter_upwards [S.connected,S.stays] with t hc ht
    exact hc.preimage_of_isOpenMap Subtype.val_injective S.K.region.isOpen.isOpenMap_subtypeVal
      (by rwa [Subtype.range_val])
  component i := Subtype.val ⁻¹' S.C i
  nonempty i := by
    obtain ⟨x,hx⟩ := h.nonempty i
    exact ⟨⟨x,S.cover x (h.vertical i hx)⟩,hx⟩
  vertical i _ hx := h.vertical i hx
  simple x hx := restrict_simple x (h.simple _ hx)
  frames := (S.K.restrict S.K.region).frames
  covered x _ := S.K.cover_region x

theorem kahler : h.family.KahlerPotentials :=
  (S.K.restrict S.K.region).kahler _ rfl S.K.cover_region

theorem normalized :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ u, S.K.Normalized (S.fibre s) s u →
      h.family.Normalized s (u ∘ Subtype.val) := by
  filter_upwards [S.stays] with s hs
  intro u hu
  exact (Background.normalized_iff (S := h.family) (K := S.K.restrict S.K.region)
    rfl _ _).mpr (S.K.restrict_normalized S.K.region hs hu)

end Reduced

variable {n : ℕ} {Y : Type*} [MetricSpace Y] [ChartedSpace (Disc (n+1)) Y]
  [IsManifold 𝓘(ℂ,Disc (n+1)) ω Y] {T : Ground (Disc (n+1)) Y I (n+1)}

omit [MetricSpace X] in
/-- Proposition 2.4 on the newly constructed reduced model. The estimate
is stated in the full modification for ease of use in a local chart. -/
theorem Reduced.high (h : T.Reduced) {W : Set Y} (ho : IsOpen W)
    (hne : (T.fibre 0 ∩ W).Nonempty) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ u, T.K.Normalized (T.fibre s) s u →
      ∃ y ∈ T.fibre s ∩ W, ((-H : ℝ) : EReal) ≤ u y := by
  let := borel T.K.region
  let : BorelSpace T.K.region := ⟨rfl⟩
  obtain ⟨x,hx,hW⟩ := hne
  obtain ⟨H,hH,he⟩ := h.kahler.hasPotentials.high_in_open_refined
    (ho.preimage continuous_subtypeVal) ⟨⟨x,T.cover x hx⟩,hx,hW⟩
  refine ⟨H,hH,?_⟩
  filter_upwards [he,h.normalized] with s hs hn
  intro u hu
  obtain ⟨y,hy,hl⟩ := hs _ (hn u hu)
  exact ⟨y.val,hy,hl⟩

end Ground

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace X] [ChartedSpace E X]
  {I : Type*} {d : ℕ}
 [Fintype I]

namespace Ground

variable {S : Ground E X I d}

namespace Prepared

variable (R : S.Prepared)
  {M : ℕ} (D : Cells S.weight M)

theorem reduced (hd : D.Reduced) :
    let := R.atlas.charted D
    (R.lift D).Reduced := by
  let := R.atlas.charted D
  exact ⟨fun i => i.property, R.frames.vertical D,
    fun q _ => (R.atlas.weighted D q).simple (R.frames.reduced D hd)⟩

end Prepared
end Ground

end UniformSkoda.Toroidal
