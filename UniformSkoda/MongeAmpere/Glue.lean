module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.TypeStar
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Gluing positive densities on open sets

A continuous representative of a density on an open subset is unique
pointwise for a reference measure of full support. Hence local density
ratios glue with no measurable choices and no exceptional sets.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace UniformSkoda.MongeAmpere

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {μ ν : Measure M} {U V : Set M} {f g : M → ℝ}

omit [TopologicalSpace M] [BorelSpace M] in
theorem restrict_eq_of_measurable (hU : MeasurableSet U)
    (h : ∀ S : Set M, MeasurableSet S → S ⊆ U → μ S = ν S) :
    μ.restrict U = ν.restrict U := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  exact h _ (hS.inter hU) inter_subset_right

omit [BorelSpace M] in
theorem measure_eq_of_local [CompactSpace M]
    (h : ∀ x : M, ∃ U, IsOpen U ∧ x ∈ U ∧ μ.restrict U = ν.restrict U) : μ = ν := by
  choose W ho hm he using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ => mem_iUnion.mpr ⟨x, hm x⟩)
  exact Measure.ext_of_biUnion_eq_univ s.countable_toSet (eq_univ_of_forall (fun x =>
    hs (mem_univ x))) (fun x _ => he x)

/-- A local continuous positive density of `μ` relative to `ν`. -/
structure DensityOn (μ ν : Measure M) (U : Set M) (f : M → ℝ) : Prop where
  isOpen : IsOpen U
  continuous : ContinuousOn f U
  pos : ∀ x ∈ U, 0 < f x
  eq : μ.restrict U = (ν.withDensity (fun x => ENNReal.ofReal (f x))).restrict U

omit [BorelSpace M] in
theorem DensityOn.mono (h : DensityOn μ ν U f) (ho : IsOpen V) (hs : V ⊆ U) :
    DensityOn μ ν V f := by
  refine ⟨ho, h.continuous.mono hs, fun x hx => h.pos x (hs hx), ?_⟩
  simpa only [Measure.restrict_restrict_of_subset hs] using
    congrArg (fun ρ : Measure M => ρ.restrict V) h.eq

theorem DensityOn.unique [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (h : DensityOn μ ν U f) (h' : DensityOn μ ν U g) : EqOn f g U := by
  have hf := ENNReal.continuous_ofReal.comp_continuousOn h.continuous
  have hg := ENNReal.continuous_ofReal.comp_continuousOn h'.continuous
  have hm := h.isOpen.measurableSet
  have he := h.eq.symm.trans h'.eq
  rw [restrict_withDensity hm, restrict_withDensity hm] at he
  have ha := (withDensity_eq_iff_of_sigmaFinite (hf.aemeasurable hm)
    (hg.aemeasurable hm)).mp he
  intro x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (h.pos _ hx).le (h'.pos _ hx).le).mp
    (Measure.eqOn_open_of_ae_eq ha h.isOpen hf hg hx)

theorem glue [CompactSpace M] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {W : M → Set M} {ρ : M → M → ℝ} (hm : ∀ x, x ∈ W x)
    (h : ∀ x, DensityOn μ ν (W x) (ρ x)) :
    ∃ F : M → ℝ, (∀ x, EqOn F (ρ x) (W x)) ∧ (∀ x, 0 < F x) ∧
      μ = ν.withDensity (fun x => ENNReal.ofReal (F x)) := by
  let F := fun x => ρ x x
  have he (x : M) : EqOn F (ρ x) (W x) := by
    intro y hy
    have ho := (h y).isOpen.inter (h x).isOpen
    exact ((h y).mono ho inter_subset_left).unique ((h x).mono ho inter_subset_right)
      (show y ∈ W y ∩ W x from ⟨hm y, hy⟩)
  refine ⟨F, he, fun x => (h x).pos x (hm x), measure_eq_of_local fun x =>
    ⟨W x, (h x).isOpen, hm x, ?_⟩⟩
  have hs := (h x).isOpen.measurableSet
  rw [(h x).eq, restrict_withDensity hs, restrict_withDensity hs]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hs] with y hy
  exact congrArg ENNReal.ofReal (he x hy).symm

end UniformSkoda.MongeAmpere
