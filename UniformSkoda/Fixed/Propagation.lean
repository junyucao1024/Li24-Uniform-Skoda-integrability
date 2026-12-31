module

public import UniformSkoda.Uniform
public import UniformSkoda.Skoda.FiniteCover

/-!
# Propagating local estimates in Li 1.1

Keep the set containing a near-maximum and the set of integration separate.
On an overlap of positive measure, the first integral bound supplies
a uniform lower bound at some point for the next local estimate.
Connectedness propagates this to each pair of points. A finite cover of
the product makes the constants independent of both points.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Fixed

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {F : Set (X → EReal)} {μ : Measure X}

/-- Local uniform integrability, given one controlled value on the same open set. -/
@[expose] def Step (F : Set (X → EReal)) (μ : Measure X) : Prop :=
  ∀ y, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧ ∀ H : ℝ, 0 ≤ H →
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u ∈ F, (∃ z ∈ V, ((-H : ℝ) : EReal) ≤ u z) →
      (∫⁻ w in V, Skoda.exponentialWeight α (u w) ∂μ) ≤ ENNReal.ofReal A

private def Good (F : Set (X → EReal)) (μ : Measure X) (x y : X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u ∈ F, (∃ z ∈ U, ((-1 : ℝ) : EReal) ≤ u z) →
      (∫⁻ w in V, Skoda.exponentialWeight α (u w) ∂μ) ≤ ENNReal.ofReal A

variable [BorelSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

private theorem overlap {D : Set X} (ho : IsOpen D) (hne : D.Nonempty)
    {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ u : X → EReal,
      (∫⁻ w in D, Skoda.exponentialWeight α (u w) ∂μ) ≤ ENNReal.ofReal A →
        ∃ z ∈ D, ((-H : ℝ) : EReal) ≤ u z := by
  have hm : 0 < μ.real D :=
    ENNReal.toReal_pos (ho.measure_pos μ hne).ne' (measure_ne_top _ _)
  let H := Real.log (A / μ.real D + 1) / α
  have hp : 0 < H := div_pos (Real.log_pos (lt_add_of_pos_left _ (div_pos hA hm))) hα
  refine ⟨H, hp.le, ?_⟩
  intro u hu
  by_contra! h
  have hlow : ENNReal.ofReal (Real.exp (α * H)) * μ D ≤ ENNReal.ofReal A := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' ho.measurableSet ?_).trans hu
    intro z hz
    rw [← neg_mul_neg, ← Skoda.exponentialWeight_coe]
    apply EReal.exp_monotone
    rw [EReal.coe_neg, EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (h z hz).le (EReal.coe_nonneg.mpr hα.le)
  have hmass : ENNReal.ofReal (μ.real D) = μ D :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have ht : ENNReal.ofReal (Real.exp (α * H) * μ.real D) ≤ ENNReal.ofReal A := by
    rwa [ENNReal.ofReal_mul (Real.exp_pos _).le, hmass]
  rw [ENNReal.ofReal_le_ofReal_iff hA.le, show α * H = _ from mul_div_cancel₀ _ hα.ne',
    Real.exp_log (by positivity), add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at ht
  linarith

variable [ConnectedSpace X]

private theorem Step.good (h : Step F μ) (x y : X) : Good F μ x y := by
  let S := {z | Good F μ x z}
  have hx : x ∈ S := by
    obtain ⟨V, ho, hx, hv⟩ := h x
    exact ⟨V, V, ho, hx, ho, hx, hv 1 zero_le_one⟩
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨U, V, hu, hx', hv, hz, he⟩
    exact mem_of_superset (hv.mem_nhds hz) fun w hw => ⟨U, V, hu, hx', hv, hw, he⟩
  have hc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro w hw
    obtain ⟨V, hv, hw', hv'⟩ := h w
    obtain ⟨z, hz, U, W, hu, hx', hw'', hz', α, A, hα, hA, hb⟩ :=
      (mem_closure_iff.mp hw) V hv hw'
    obtain ⟨H, hH, hh⟩ := overlap (μ := μ) (hv.inter hw'') ⟨z, hz, hz'⟩ hα hA
    obtain ⟨β, B, hβ, hB, hb'⟩ := hv' H hH
    refine ⟨U, V, hu, hx', hv, hw', β, B, hβ, hB, ?_⟩
    intro u hu' hs
    obtain ⟨p, hp, hp'⟩ := hh u ((lintegral_mono_set inter_subset_right).trans (hb u hu' hs))
    exact hb' u hu' ⟨p, hp.1, hp'⟩
  change y ∈ S
  rw [IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, hx⟩]
  exact mem_univ _

variable [CompactSpace X]

theorem Step.global (h : Step F μ) (hn : ∀ u ∈ F, sSup (range u) = 0) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u ∈ F,
      (∫⁻ w, Skoda.exponentialWeight α (u w) ∂μ) ≤ ENNReal.ofReal A := by
  classical
  choose U V hu hx hv hy α A hα hA he using fun i : X × X => h.good i.1 i.2
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => U i ×ˢ V i)
    (fun i => (hu i).prod (hv i)) (fun i _ => mem_iUnion.mpr ⟨i, hx i, hy i⟩)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hne : s.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (hs (mem_univ (x, x)))
    exact ⟨i, hi⟩
  have hsum := Finset.sum_pos (s := s) (fun i _ => hA i) hne
  refine ⟨s.inf' hne α, ∑ i ∈ s, A i, (Finset.lt_inf'_iff hne).mpr fun i _ => hα i,
    hsum, ?_⟩
  intro u hu'
  have hnonpos (x : X) : u x ≤ 0 := (le_sSup (mem_range_self x)).trans_eq (hn u hu')
  obtain ⟨z, hz⟩ : ∃ z, ((-1 : ℝ) : EReal) ≤ u z := by
    by_contra! hc
    have hl : sSup (range u) ≤ ((-1 : ℝ) : EReal) := by
      apply sSup_le
      rintro _ ⟨w, rfl⟩
      exact (hc w).le
    rw [hn u hu', ← EReal.coe_zero, EReal.coe_le_coe_iff] at hl
    linarith
  let t := s.filter (fun i => z ∈ U i)
  have ht : (univ : Set X) ⊆ ⋃ i ∈ t, V i := by
    intro w _
    obtain ⟨i, hi, hui, hvi⟩ := mem_iUnion₂.mp (hs (mem_univ (z, w)))
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hui⟩, hvi⟩
  let f := fun w => Skoda.exponentialWeight (s.inf' hne α) (u w)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hA i).le), ← setLIntegral_univ]
  refine (lintegral_mono_set ht).trans ((Skoda.lintegral_finset_biUnion_le μ t V f).trans ?_)
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ s))
  intro i hi
  obtain ⟨his, hzi⟩ := Finset.mem_filter.mp hi
  exact (lintegral_mono fun w =>
    weight_le_of_nonpos (Finset.inf'_le α his) (hnonpos w)).trans (he i u hu' ⟨z, hzi, hz⟩)

end UniformSkoda.Fixed
