module

public import UniformSkoda.Connected.SchemeCharts
public import UniformSkoda.Connected.SchemeLocal

/-!
# From integral affine schemes to arbitrary connected complex schemes

Affine neighbourhoods test the complex topology by regular functions.
Complex points meet every nonempty Zariski open. Local constancy on the
complex points above a Zariski neighbourhood then lets Zariski
connectedness decide clopen sets in the complex topology.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set
open UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Connected

/-- A separation on a dense set would induce a separation by the closures
of its images if each point of the target had a neighbourhood meeting
only one side. -/
theorem connectedSpace_of_dense_clopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ConnectedSpace X] (f : Y → X) (hf : DenseRange f)
    (h : ∀ s : Set Y, IsClopen s → ∀ z : X,
      ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ ∃ y : Y, ∀ x : Y, f x ∈ W → (x ∈ s ↔ y ∈ s)) :
    ConnectedSpace Y := by
  obtain ⟨y, _⟩ := hf.exists_mem_open isOpen_univ univ_nonempty
  refine (connectedSpace_iff Y).mpr ⟨preconnectedSpace_iff_clopen.mpr ?_, ⟨y⟩⟩
  intro s hs
  by_contra! hn
  obtain ⟨u, hu⟩ := hn.1
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hn.2
  have hc : univ ⊆ closure (f '' s) ∪ closure (f '' sᶜ) := by
    rw [← closure_union, ← image_union, union_compl_self, image_univ]
    exact fun x _ => hf x
  obtain ⟨z, _, hz, hz'⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure hc
    ⟨f u, mem_univ _, subset_closure (mem_image_of_mem _ hu)⟩
    ⟨f v, mem_univ _, subset_closure (mem_image_of_mem _ hv)⟩
  obtain ⟨W, ho, hw, t, ht⟩ := h s hs z
  obtain ⟨_, hw₁, a, ha, rfl⟩ := mem_closure_iff.mp hz W ho hw
  obtain ⟨_, hw₂, b, hb, rfl⟩ := mem_closure_iff.mp hz' W ho hw
  exact hb ((ht b hw₂).mpr ((ht a hw₁).mp ha))

variable {Z : Scheme.{0}} (σ : Z ⟶ ground) [LocallyOfFiniteType σ]

/-- The underlying points of complex points are Zariski dense. -/
theorem denseRange_base : DenseRange (fun x : PointsOver σ => x.val.base) := by
  intro z
  refine mem_closure_iff.mpr ?_
  intro W ho hz
  obtain ⟨_, ⟨V, hv, rfl⟩, h, hsub⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open hz ho
  let U : Z.affineOpens := ⟨V, hv⟩
  let _ := affineSectionAlgebra σ U
  obtain ⟨p, _⟩ := U.property.range_fromSpec.ge h
  have := finiteType_affineSections σ U
  obtain ⟨q, _⟩ := affine_specialization (A := AffineSections σ U) p
  exact ⟨_, hsub (chartPoint_mem σ U q), chartPoint σ U q, rfl⟩

/-- Clopen membership on complex points is constant above a Zariski
neighbourhood of each scheme point. -/
theorem scheme_clopen_neighbourhood {s : Set (PointsOver σ)} (hs : IsClopen s)
    (z : Z) : ∃ W : Set Z, IsOpen W ∧ z ∈ W ∧ ∃ y : PointsOver σ,
      ∀ x : PointsOver σ, x.val.base ∈ W → (x ∈ s ↔ y ∈ s) := by
  obtain ⟨_, ⟨V, hv, rfl⟩, h, _⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ z) isOpen_univ
  let U : Z.affineOpens := ⟨V, hv⟩
  let _ := affineSectionAlgebra σ U
  have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
  obtain ⟨p, hp⟩ := U.property.range_fromSpec.ge h
  have := finiteType_affineSections σ U
  obtain ⟨W, ho, hw, q, hq⟩ := affine_clopen_neighbourhood
    (hs.preimage (continuous_chartPoint σ U)) p
  refine ⟨U.property.fromSpec '' W, U.property.fromSpec.isOpenEmbedding.isOpenMap _ ho,
    ⟨p, hw, hp⟩, chartPoint σ U q, ?_⟩
  rintro x ⟨v, hvW, hvx⟩
  obtain ⟨r, rfl⟩ := exists_chartPoint σ U x (U.property.range_fromSpec.le ⟨v, hvx⟩)
  rw [chartPoint_base] at hvx
  have he := U.property.fromSpec.isOpenEmbedding.injective hvx
  exact hq r (he ▸ hvW)

/-- Over a connected scheme locally of finite type over the complex field,
the space of complex points over the identity is connected in the complex
topology. The affine-domain case suffices. -/
theorem schemePoints [ConnectedSpace Z] :
    ConnectedSpace {x : SchemePoint Z // x.hom ≫ σ = 𝟙 ground} :=
  connectedSpace_of_dense_clopen _ (denseRange_base σ)
    (fun _ hs => scheme_clopen_neighbourhood σ hs)

end UniformSkoda.Connected
