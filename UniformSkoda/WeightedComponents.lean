module

public import UniformSkoda.Model

/-!
# Components and the dimension of the zero-weight strata

Li, §2.6 and §3.1. A branch of the reduced central fibre in an adapted
chart is labelled by its global component. We define the exponent by the
finite maximum over nonempty intersections, prove the local upper bound
and show that a centred chart realizes the maximum. For the latter it
suffices that at least one component has weight zero.
-/

public section

noncomputable section

open Set Metric

namespace UniformSkoda.Model

variable {X I : Type*} [TopologicalSpace X]

/-- The components of a simple normal crossings central fibre. Distinct
branches of a chart belong to distinct global components. -/
structure Components (M : Model X) (I : Type*) where
  /-- The global components as subsets of the total space. -/
  E : I → Set X
  /-- Each label names an actual component. -/
  nonempty : ∀ i, (E i).Nonempty
  /-- Components lie in the central fibre. -/
  vertical : ∀ i, E i ⊆ M.fibre 0
  /-- The global label corresponding to a coordinate hyperplane. -/
  label : (c : Chart X) → Option (Fin c.p) → I
  /-- The local hyperplanes have distinct labels. -/
  inj : ∀ c ∈ M.atlas, Function.Injective (label c)
  /-- A component meets the chart in exactly its coordinate hyperplane. -/
  exact_chart : ∀ c ∈ M.atlas, ∀ z ∈ ball 0 1, ∀ i,
    c.map z ∈ E i ↔ ∃ j, label c j = i ∧ z.1 j = 0

namespace Components

variable {M : Model X} (D : M.Components I)

/-- The local weights of (4) obtained from the component weights. -/
@[expose] def weights (a : I → ℝ) (c : Chart X) (j : Option (Fin c.p)) : ℝ :=
  a (D.label c j)

theorem mem_center_iff {c : Chart X} (hc : c ∈ M.atlas) (i : I) :
    c.map 0 ∈ D.E i ↔ ∃ j, D.label c j = i := by
  rw [D.exact_chart c hc 0 (by simp) i]
  simp

theorem iUnion_eq : (⋃ i, D.E i) = M.fibre 0 := by
  refine subset_antisymm (iUnion_subset D.vertical) ?_
  intro x hx
  obtain ⟨c, hc, rfl⟩ := M.centred x hx
  exact mem_iUnion.mpr ⟨_, (D.mem_center_iff hc _).mpr ⟨none, rfl⟩⟩

variable [Fintype I]

/-- Index sets of nonempty intersections of zero-weight components. -/
@[expose] def zeroStrata (a : I → ℝ) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun J =>
    J.Nonempty ∧ (∃ x, ∀ i ∈ J, x ∈ D.E i) ∧ ∀ i ∈ J, a i = 0

theorem mem_zeroStrata {a : I → ℝ} {J : Finset I} :
    J ∈ D.zeroStrata a ↔
      J.Nonempty ∧ (∃ x, ∀ i ∈ J, x ∈ D.E i) ∧ ∀ i ∈ J, a i = 0 := by
  classical
  simp [zeroStrata]

/-- The exponent `m` in Li's (4), with value zero for an empty family. -/
@[expose] def exponent (a : I → ℝ) : ℕ :=
  (D.zeroStrata a).sup fun J => J.card - 1

/-- The labels of the zero-weight hyperplanes meet at the chart centre. -/
theorem zero_count_le (a : I → ℝ) {c : Chart X} (hc : c ∈ M.atlas) :
    (Finset.univ.filter (fun j => D.weights a c j = 0)).card ≤ D.exponent a + 1 := by
  classical
  let s := Finset.univ.filter (fun j => D.weights a c j = 0)
  change s.card ≤ _
  by_cases hs : s.Nonempty
  · have hJ : s.image (D.label c) ∈ D.zeroStrata a := by
      refine D.mem_zeroStrata.mpr ⟨hs.image _, ⟨c.map 0, ?_⟩, ?_⟩
      · intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact (D.mem_center_iff hc _).mpr ⟨j, rfl⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
    have h : (s.image (D.label c)).card - 1 ≤ D.exponent a :=
      Finset.le_sup (f := fun J => J.card - 1) hJ
    rw [Finset.card_image_of_injective _ (D.inj c hc)] at h
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
    exact Nat.zero_le _

/-- The numerical hypotheses for the local weighted integrals. -/
theorem orders {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    M.Orders (D.exponent a) (D.weights a) :=
  fun _ hc => ⟨fun _ => ha _, D.zero_count_le a hc⟩

/-- A component of weight zero ensures that the maximum is attained at an
actual intersection, including when the exponent is zero. -/
theorem exponent_attained {a : I → ℝ} (hz : ∃ i, a i = 0) :
    ∃ J ∈ D.zeroStrata a, J.card = D.exponent a + 1 := by
  classical
  obtain ⟨i, hi⟩ := hz
  obtain ⟨x, hx⟩ := D.nonempty i
  have h : (D.zeroStrata a).Nonempty := by
    refine ⟨{i}, D.mem_zeroStrata.mpr ⟨Finset.singleton_nonempty _, ⟨x, ?_⟩, ?_⟩⟩
    · simpa using hx
    · simpa using hi
  obtain ⟨J, hJ, he⟩ := Finset.exists_mem_eq_sup _ h (fun J => J.card - 1)
  have hpos := Finset.card_pos.mpr (D.mem_zeroStrata.mp hJ).1
  refine ⟨J, hJ, ?_⟩
  rw [exponent, he]
  omega

/-- A centred chart through the maximizing intersection has exactly
`m + 1` weight-zero hyperplanes, so it supplies the lower mass bound. -/
theorem maximal_chart {a : I → ℝ} (hz : ∃ i, a i = 0) :
    ∃ c ∈ M.atlas, (Finset.univ.filter (fun i => D.weights a c i = 0)).card =
      D.exponent a + 1 := by
  classical
  obtain ⟨J, hJ, he⟩ := D.exponent_attained hz
  obtain ⟨⟨i, hi⟩, ⟨x, hx⟩, ha⟩ := D.mem_zeroStrata.mp hJ
  obtain ⟨c, hc, hcx⟩ := M.centred x (D.vertical i (hx i hi))
  let s := Finset.univ.filter (fun j => D.weights a c j = 0)
  have hsub : J ⊆ s.image (D.label c) := by
    intro k hk
    obtain ⟨j, hj⟩ := (D.mem_center_iff hc k).mp (hcx.symm ▸ hx k hk)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
    rw [weights, hj]
    exact ha k hk
  exact ⟨c, hc, le_antisymm (D.zero_count_le a hc)
    (he ▸ (Finset.card_le_card hsub).trans Finset.card_image_le)⟩

end Components

end UniformSkoda.Model
