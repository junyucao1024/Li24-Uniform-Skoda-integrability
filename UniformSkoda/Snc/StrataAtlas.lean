module

public import UniformSkoda.Snc.Strata

/-!
# Exact labelled charts over each quantitative region

Li §2.1 and §2.6. Fix the radii of the deeper strata first. Removing
their open inner tubes leaves a compact subset of the exact central
stratum. Cover this compact subset by finitely many smaller polydiscs
with precisely the desired branch labels. Compactness supplies a radius
for the current intersection. Induction over the finite set of strata
makes all choices before the base point and potential are chosen.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ} (S : Family E X I d)

/-- A finite collection of fixed smaller coordinate images with exact
labels covering the given tubular region. -/
@[expose] def AdaptedAt (ρ : Finset I → ℝ) (J : Finset I) : Prop :=
  ∃ s : Finset S.Polydisc,
    (∀ P ∈ s, P.Framed ∧ P.labels = J) ∧ S.region ρ J ⊆ ⋃ P ∈ s, P.small

/-- A simultaneous choice of sufficiently small radii. -/
@[expose] def AdaptedRadii (ρ : Finset I → ℝ) : Prop :=
  (∀ J, 0 < ρ J) ∧ ∀ J ∈ S.strata, S.AdaptedAt ρ J

private theorem region_mono {J : Finset I} {ρ τ : Finset I → ℝ}
    (hJ : τ J ≤ ρ J) (hK : ∀ K ∈ S.deeper J, τ K = ρ K) :
    S.region τ J ⊆ S.region ρ J := by
  intro x hx
  refine ⟨thickening_mono hJ _ hx.1, fun he => hx.2 ?_⟩
  obtain ⟨K, hk, hxk⟩ := mem_iUnion₂.mp he
  exact mem_iUnion₂.mpr ⟨K, hk, by rwa [hK K hk]⟩

private theorem exists_radius {ρ : Finset I → ℝ} (hρ : ∀ J, 0 < ρ J)
    {J : Finset I} (hJ : J ∈ S.strata) :
    ∃ r : ℝ, 0 < r ∧ ∀ τ : Finset I → ℝ, τ J ≤ r →
      (∀ K ∈ S.deeper J, τ K = ρ K) → S.AdaptedAt τ J := by
  classical
  let W := ⋃ K ∈ S.deeper J, thickening (ρ K / 2) (S.intersection K)
  have hW : IsOpen W := isOpen_biUnion fun _ _ => isOpen_thickening
  have hn := (S.mem_strata.mp hJ).1
  have hk := S.isCompact_intersection hn
  let A := {P : S.Polydisc | P.Framed ∧ P.labels = J}
  have hcov : S.intersection J \ W ⊆ ⋃ P ∈ A, P.small := by
    intro x hx
    obtain ⟨P, hp, rfl⟩ := S.exists_framed (S.intersection_subset hn hx.1)
    have hJP : J ⊆ P.labels := fun i hi => (P.mem_labels_iff i).mpr (hx.1 i hi)
    have he : P.labels = J := by
      refine Finset.Subset.antisymm ?_ hJP
      by_contra h
      have hK : P.labels ∈ S.deeper J :=
        S.mem_deeper.mpr ⟨P.labels_mem_strata, hJP, h⟩
      exact hx.2 (mem_iUnion₂.mpr ⟨P.labels, hK, self_subset_thickening (half_pos (hρ _)) _
        (fun i hi => (P.mem_labels_iff i).mp hi)⟩)
    exact mem_iUnion₂.mpr ⟨P, ⟨hp, he⟩, P.mem_small⟩
  obtain ⟨B, hb, hfin, hsub⟩ := (hk.diff hW).elim_finite_subcover_image
    (fun P _ => P.isOpen_small) hcov
  let s := hfin.toFinset
  have hcovered : S.intersection J ⊆ W ∪ ⋃ P ∈ s, P.small := by
    intro x hx
    by_cases hw : x ∈ W
    · exact Or.inl hw
    · right
      obtain ⟨P, hp, hxp⟩ := mem_iUnion₂.mp (hsub ⟨hx, hw⟩)
      exact mem_iUnion₂.mpr ⟨P, hfin.mem_toFinset.mpr hp, hxp⟩
  obtain ⟨r, hr, ht⟩ := hk.exists_thickening_subset_open
    (hW.union (isOpen_biUnion fun P _ => P.isOpen_small)) hcovered
  refine ⟨r, hr, fun τ hτ he => ⟨s, fun _ hp => hb (hfin.mem_toFinset.mp hp), ?_⟩⟩
  intro x hx
  apply (ht (thickening_mono hτ _ hx.1)).resolve_left
  intro hw
  obtain ⟨K, hK, hkx⟩ := mem_iUnion₂.mp hw
  apply hx.2
  refine mem_iUnion₂.mpr ⟨K, hK, ?_⟩
  rw [he K hK]
  exact thickening_subset_cthickening _ _ hkx

private theorem exists_radii_on {ε : ℝ} (hε : 0 < ε)
    (A : Finset (Finset I)) (hA : A ⊆ S.strata) :
    ∃ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ ∀ J ∈ A, S.AdaptedAt ρ J := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ε, fun _ => ⟨hε, le_rfl⟩, by simp⟩
    obtain ⟨J, hJ, hmin⟩ := A.exists_min_image Finset.card hne
    obtain ⟨ρ, hρ, hgood⟩ := ih (A.erase J) (Finset.erase_ssubset hJ)
      ((Finset.erase_subset _ _).trans hA)
    obtain ⟨r, hr, had⟩ := S.exists_radius (ρ := ρ) (fun K => (hρ K).1) (hA hJ)
    let τ := Function.update ρ J (min ε r)
    have ht (K : Finset I) (hk : K ≠ J) : τ K = ρ K := Function.update_of_ne hk _ _
    have ht' (K : Finset I) (hk : K ∈ A) (L : Finset I) (hl : L ∈ S.deeper K) :
        τ L = ρ L := by
      apply ht
      intro h
      subst L
      exact (Finset.card_lt_card (S.mem_deeper.mp hl).2).not_ge (hmin K hk)
    refine ⟨τ, ?_, ?_⟩
    · intro K
      by_cases h : K = J
      · subst K
        rw [show τ J = min ε r from Function.update_self _ _ _]
        exact ⟨lt_min hε hr, min_le_left _ _⟩
      · rw [ht K h]; exact hρ K
    · intro K hk
      by_cases h : K = J
      · subst K
        exact had τ (by simp [τ]) (ht' J hJ)
      obtain ⟨s, hs, hc⟩ := hgood K (Finset.mem_erase.mpr ⟨h, hk⟩)
      exact ⟨s, hs, (S.region_mono (ht K h).le (ht' K hk)).trans hc⟩

/-- All radii can be taken arbitrarily small. The finite chart sets
and these radii may depend on the family and on the requested margin,
and are independent of the fibre parameter. -/
theorem exists_adapted_radii {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset I → ℝ, S.AdaptedRadii ρ ∧ ∀ J, ρ J ≤ ε := by
  obtain ⟨ρ, hρ, h⟩ := S.exists_radii_on hε S.strata (Finset.Subset.refl _)
  exact ⟨ρ, ⟨fun J => (hρ J).1, h⟩, fun J => (hρ J).2⟩

end UniformSkoda.Snc.Family
