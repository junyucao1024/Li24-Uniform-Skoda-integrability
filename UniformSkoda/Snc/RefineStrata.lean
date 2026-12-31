module

public import UniformSkoda.Snc.RefineCharts

/-!
# Strata and weights of the split central divisor

An intersection projecting to a fixed index set has the same number of
branches as its image. Each point in the old intersection determines
exactly one lift. In particular the exponent of Li (4) is unchanged
when each piece inherits its original weight.
-/

public section
noncomputable section

open Set Metric

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}

section Labels

variable [TopologicalSpace X] [ChartedSpace E X] (S : Family E X I d)

/-- Project the finite set of split labels back to the original labels. -/
@[expose] def originalLabels (K : Finset S.RefinedLabel) : Finset I := by
  classical
  exact K.image RefinedLabel.original

theorem mem_originalLabels {K : Finset S.RefinedLabel} {i : I} :
    i ∈ S.originalLabels K ↔ ∃ a ∈ K, a.original = i := by
  classical
  exact Finset.mem_image

theorem originalLabels_mono {K L : Finset S.RefinedLabel} (h : K ⊆ L) :
    S.originalLabels K ⊆ S.originalLabels L := by
  intro i hi
  obtain ⟨a, ha, he⟩ := S.mem_originalLabels.mp hi
  exact S.mem_originalLabels.mpr ⟨a, h ha, he⟩

theorem originalLabels_nonempty {K : Finset S.RefinedLabel} :
    (S.originalLabels K).Nonempty ↔ K.Nonempty := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨a, ha, _⟩ := S.mem_originalLabels.mp hi
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, S.mem_originalLabels.mpr ⟨a, ha, rfl⟩⟩

/-- At a common point, the old label determines the split one. -/
theorem card_originalLabels {K : Finset S.RefinedLabel} {x : X}
    (hx : ∀ a ∈ K, x ∈ S.refine.component a) : (S.originalLabels K).card = K.card := by
  classical
  exact Finset.card_image_of_injOn fun a ha b hb => RefinedLabel.eq_of_mem (hx a ha) (hx b hb)

theorem mem_components_originalLabels {K : Finset S.RefinedLabel} {x : X}
    (hx : ∀ a ∈ K, x ∈ S.refine.component a) :
    ∀ i ∈ S.originalLabels K, x ∈ S.component i := by
  intro i hi
  obtain ⟨a, ha, rfl⟩ := S.mem_originalLabels.mp hi
  exact a.subset (hx a ha)

/-- Each original label through a point has a unique piece through it. -/
theorem exists_refinedLabels {J : Finset I} {x : X} (hx : ∀ i ∈ J, x ∈ S.component i) :
    ∃ K : Finset S.RefinedLabel, S.originalLabels K = J ∧ ∀ a ∈ K, x ∈ S.refine.component a := by
  classical
  let f := fun i : J => S.labelAt i.val x (hx i.val i.property)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · ext i
    rw [S.mem_originalLabels]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      exact j.property
    · intro hi
      exact ⟨f ⟨i, hi⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), rfl⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact S.mem_labelAt (hx j.val j.property)

theorem refinedLabels_subset {K L : Finset S.RefinedLabel} {x : X}
    (hK : ∀ a ∈ K, x ∈ S.refine.component a) (hL : ∀ a ∈ L, x ∈ S.refine.component a)
    (h : S.originalLabels K ⊆ S.originalLabels L) : K ⊆ L := by
  intro a ha
  obtain ⟨b, hb, he⟩ := S.mem_originalLabels.mp (h (S.mem_originalLabels.mpr ⟨a, ha, rfl⟩))
  exact (RefinedLabel.eq_of_mem (hL b hb) (hK a ha) he) ▸ hb

/-- Li (4). Splitting branches does not change the dimension of the largest
zero-weight simplex, including the convention for an empty family. -/
@[simp] theorem refine_exponent [Fintype I] (a : I → ℝ) :
    S.refine.exponent (a ∘ RefinedLabel.original) = S.exponent a := by
  classical
  unfold exponent
  apply le_antisymm
  · apply Finset.sup_le
    intro K hK
    obtain ⟨hne, ⟨x, hx⟩, hz⟩ := (Finset.mem_filter.mp hK).2
    rw [← S.card_originalLabels hx]
    apply Finset.le_sup (f := fun J : Finset I => J.card - 1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.originalLabels_nonempty.mpr hne,
      ⟨x, S.mem_components_originalLabels hx⟩, ?_⟩
    intro i hi
    obtain ⟨b, hb, rfl⟩ := S.mem_originalLabels.mp hi
    exact hz b hb
  · apply Finset.sup_le
    intro J hJ
    obtain ⟨hne, ⟨x, hx⟩, hz⟩ := (Finset.mem_filter.mp hJ).2
    obtain ⟨K, rfl, hK⟩ := S.exists_refinedLabels hx
    rw [S.card_originalLabels hK]
    apply Finset.le_sup (f := fun L : Finset S.RefinedLabel => L.card - 1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.originalLabels_nonempty.mp hne,
      ⟨x, hK⟩, ?_⟩
    exact fun b hb => hz _ (S.mem_originalLabels.mpr ⟨b, hb, rfl⟩)

end Labels

variable [MetricSpace X] [ChartedSpace E X] (S : Family E X I d)

/-- Each intersection is partitioned by the corresponding split intersections. -/
theorem intersection_eq_union_refine (J : Finset I) :
    S.intersection J = ⋃ K : Finset S.RefinedLabel,
      ⋃ (_ : S.originalLabels K = J), S.refine.intersection K := by
  ext x
  constructor
  · intro hx
    obtain ⟨K, he, hk⟩ := S.exists_refinedLabels hx
    exact mem_iUnion₂.mpr ⟨K, he, hk⟩
  · intro hx
    obtain ⟨K, rfl, hk⟩ := mem_iUnion₂.mp hx
    exact S.mem_components_originalLabels hk

theorem disjoint_intersection_refine {K L : Finset S.RefinedLabel}
    (hne : K ≠ L) (he : S.originalLabels K = S.originalLabels L) :
    Disjoint (S.refine.intersection K) (S.refine.intersection L) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne (Finset.Subset.antisymm (S.refinedLabels_subset hx hy he.subset)
    (S.refinedLabels_subset hy hx he.symm.subset))

variable [Fintype I]

theorem originalLabels_mem_strata {K : Finset S.RefinedLabel} (hk : K ∈ S.refine.strata) :
    S.originalLabels K ∈ S.strata := by
  obtain ⟨hn, x, hx⟩ := S.refine.mem_strata.mp hk
  exact S.mem_strata.mpr ⟨S.originalLabels_nonempty.mpr hn, x, S.mem_components_originalLabels hx⟩

theorem originalLabels_mem_deeper {K L : Finset S.RefinedLabel}
    (hl : L ∈ S.refine.deeper K) :
    S.originalLabels L ∈ S.deeper (S.originalLabels K) := by
  obtain ⟨hL, hkl⟩ := S.refine.mem_deeper.mp hl
  obtain ⟨x, hx⟩ := (S.refine.mem_strata.mp hL).2
  refine S.mem_deeper.mpr ⟨S.originalLabels_mem_strata hL, S.originalLabels_mono hkl.1, ?_⟩
  exact fun h => hkl.2 (S.refinedLabels_subset hx (fun a ha => hx a (hkl.1 ha)) h)

/-- An original tube is covered by the split tubes with the same radii.
The deeper exclusions descend because strict inclusion remains strict at
any common point of the branches. -/
theorem region_subset_refine (ρ : Finset I → ℝ) {J : Finset I} (hJ : J ∈ S.strata) :
    S.region ρ J ⊆ ⋃ K ∈ S.refine.strata, ⋃ (_ : S.originalLabels K = J),
      S.refine.region (ρ ∘ S.originalLabels) K := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hx.1
  obtain ⟨K, rfl, hk⟩ := S.exists_refinedLabels hy
  have hK : K ∈ S.refine.strata := S.refine.mem_strata.mpr
    ⟨S.originalLabels_nonempty.mp (S.mem_strata.mp hJ).1, y, hk⟩
  refine mem_iUnion₂.mpr ⟨K, hK, mem_iUnion.mpr ⟨rfl, mem_thickening_iff.mpr ⟨y, hk, hd⟩, ?_⟩⟩
  intro h
  obtain ⟨L, hl, hm⟩ := mem_iUnion₂.mp h
  exact hx.2 (mem_iUnion₂.mpr ⟨S.originalLabels L, S.originalLabels_mem_deeper hl,
    cthickening_subset_of_subset _ (fun _ hz => S.mem_components_originalLabels hz) hm⟩)

end UniformSkoda.Snc.Family
