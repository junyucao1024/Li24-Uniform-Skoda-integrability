module

public import UniformSkoda.Reduction.Smooth
public import Hironaka.Manifold.Submanifold
import Hironaka.Manifold.AdaptedChart
import Hironaka.Manifold.Germ.StalkMap
import Hironaka.Manifold.Sheaf.LocalRing
import Hironaka.Manifold.IdealSheaf.Vanishing
import Hironaka.Manifold.Snc.NonSingular
import Hironaka.Manifold.Submanifold.Charts
import Hironaka.Manifold.Submanifold.Ideal
import Hironaka.Resolution.Analytic.Wlo09.BoundaryBridge

/-!
# From local equations and the Jacobian criterion to the input of resolution

Equations on different affine charts of a projective family differ by
holomorphic scalar factors on the overlaps. Construct their analytic ideal
sheaf, identify its support, and deduce regularity from independent local
equations. Redundant equations are allowed. Their germwise membership in
the ideal of a defining subsystem follows from the analytic Hadamard lemma.
-/

public section

open Manifold Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {ι : Type w} {k c n : ℕ}

/-- Equations for a closed analytic subset on an open cover. The transition
law states proportionality in both directions, as for local expressions of
sections of line bundles. -/
structure AnalyticEquations (M : AnalyticManifold.{u} ℂ E) (ι : Type w) (k : ℕ) where
  domain : ι → Opens M
  cover : ∀ x : M, ∃ i, x ∈ domain i
  eqn : ι → Fin k → M → ℂ
  analytic : ∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (eqn i j) (domain i)
  transition : ∀ i l j, ∃ a : M → ℂ,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω a (domain i ∩ domain l : Set M) ∧
    ∀ x ∈ (domain i ∩ domain l : Set M), eqn i j x = a x * eqn l j x

namespace AnalyticEquations

variable (D : AnalyticEquations M ι k)

/-- Common zero locus in every chart containing the point. -/
@[expose] def zeroLocus : Set M :=
  {x | ∀ i, x ∈ D.domain i → ∀ j, D.eqn i j x = 0}

/-- At the point there is a subsystem of `c` equations defining the same
set nearby, with independent differentials. -/
@[expose] def HasFullRankAt (c : ℕ) (x : M) : Prop :=
  ∃ i, x ∈ D.domain i ∧ ∃ σ : Fin c ↪ Fin k,
    HasIndependentDifferentialsAt E (fun a => D.eqn i (σ a)) x ∧
    ∀ᶠ y in 𝓝 x, (∀ a, D.eqn i (σ a) y = 0) → ∀ j, D.eqn i j y = 0

theorem mem_zeroLocus_iff {i : ι} {x : M} (hx : x ∈ D.domain i) :
    x ∈ D.zeroLocus ↔ ∀ j, D.eqn i j x = 0 := by
  refine ⟨fun h => h i hx, ?_⟩
  intro h l hl j
  obtain ⟨a, _, ha⟩ := D.transition l i j
  rw [ha x ⟨hl, hx⟩, h j, mul_zero]

private noncomputable def germ (i : ι) (x : M) (hx : x ∈ D.domain i) (j : Fin k) :
    AnalyticManifold.IdealSheaf.stalkRing M x :=
  (structureSheaf ℂ E M).presheaf.germ (D.domain i) x hx
    (sectionOfContMDiffOn (D.eqn i j) (D.domain i) (D.analytic i j))

private theorem germ_eq (i : ι) (x : M) (hx : x ∈ D.domain i) (j : Fin k) :
    stalkToGerm 𝓘(ℂ, E) ω M x (D.germ i x hx j) = (D.eqn i j : (𝓝 x).Germ ℂ) :=
  stalkToGerm_germ_sectionOfContMDiffOn _ _ _ hx

private theorem span_le (i l : ι) (x : M) (hi : x ∈ D.domain i) (hl : x ∈ D.domain l) :
    Ideal.span (range (D.germ i x hi)) ≤ Ideal.span (range (D.germ l x hl)) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨a, ha, he⟩ := D.transition i l j
  let W := D.domain i ⊓ D.domain l
  have hx : x ∈ W := ⟨hi, hl⟩
  let s := (structureSheaf ℂ E M).presheaf.germ W x hx (sectionOfContMDiffOn a W ha)
  have hs : D.germ i x hi j = s * D.germ l x hl j := by
    apply stalkToGerm_injective 𝓘(ℂ, E) ω M x
    rw [map_mul, germ_eq, germ_eq, show stalkToGerm 𝓘(ℂ, E) ω M x s = ↑a from
      stalkToGerm_germ_sectionOfContMDiffOn a W ha hx, ← Germ.coe_mul, Germ.coe_eq]
    exact eventuallyEq_of_mem (W.isOpen.mem_nhds hx) he
  rw [hs]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private noncomputable def equationIdeal (x : M) :
    Ideal ((structureSheaf ℂ E M).presheaf.stalk x) :=
  Ideal.span (range (D.germ (D.cover x).choose x (D.cover x).choose_spec))

private theorem equationIdeal_eq (i : ι) (x : M) (hx : x ∈ D.domain i) :
    D.equationIdeal x = Ideal.span (range (D.germ i x hx)) :=
  le_antisymm (D.span_le _ _ x (D.cover x).choose_spec hx)
    (D.span_le _ _ x hx (D.cover x).choose_spec)

private theorem hasGenerators :
    IdealSheaf.HasLocalGenerators (𝒪 := structureSheaf ℂ E M) D.equationIdeal := by
  intro x
  obtain ⟨i, hi⟩ := D.cover x
  refine ⟨D.domain i, hi, Fin k, inferInstance,
    fun j => sectionOfContMDiffOn _ _ (D.analytic i j), ?_⟩
  intro y hy
  rw [D.equationIdeal_eq i y hy]
  rfl

private theorem exists_ideal_stalks :
    ∃ J : AnalyticManifold.IdealSheaf M,
      ∀ i (x : M) (hx : x ∈ D.domain i), J.stalkIdeal x = Ideal.span (range (D.germ i x hx)) :=
  ⟨IdealSheaf.ofStalks (structureSheaf ℂ E M) D.equationIdeal D.hasGenerators,
    fun i x hx => (IdealSheaf.stalkIdeal_ofStalks (𝒪 := structureSheaf ℂ E M)
      D.equationIdeal D.hasGenerators x).trans (D.equationIdeal_eq i x hx)⟩

private theorem exists_ideal :
    ∃ J : AnalyticManifold.IdealSheaf M, J.support = D.zeroLocus ∧
      ∀ i (x : M) (hx : x ∈ D.domain i), J.stalkIdeal x = Ideal.span (range (D.germ i x hx)) := by
  obtain ⟨J, hJ⟩ := D.exists_ideal_stalks
  refine ⟨J, ?_, hJ⟩
  choose i hi using D.cover
  ext x
  rw [D.mem_zeroLocus_iff (hi x), IdealSheaf.mem_support, hJ _ _ (hi x), Ne,
    Ideal.span_eq_top_iff_exists_isUnit]
  have hu (j : Fin k) : IsUnit (D.germ (i x) x (hi x) j) ↔ D.eqn (i x) j x ≠ 0 := by
    rw [contMDiffSheafCommRing.isUnit_stalk_iff]
    change eval ℂ E M x (D.germ (i x) x (hi x) j) ≠ 0 ↔ _
    rw [eval_eq_value, germ_eq, Germ.value_ofFun]
  constructor
  · intro hn j
    exact not_not.mp (fun h => hn ⟨_, ⟨j, rfl⟩, (hu j).mpr h⟩)
  · rintro he ⟨_, ⟨j, rfl⟩, hj⟩
    exact (hu j).mp hj (he j)

/-- The common zero locus is closed without any rank condition. -/
theorem isClosed_zeroLocus : IsClosed D.zeroLocus := by
  obtain ⟨J, hJ, _⟩ := D.exists_ideal
  rw [← hJ]
  exact J.isClosed_support

/-- The full-rank condition gives a genuine regular quotient stalk and
adapted coordinates of codimension `c` on the specified open locus. -/
theorem exists_regular_ideal (ψ : E ≃L[ℂ] (Fin n → ℂ)) {U : Set M} (hU : IsOpen U)
    (hrank : ∀ x ∈ D.zeroLocus ∩ U, D.HasFullRankAt c x) :
    ∃ J : AnalyticManifold.IdealSheaf M, J.support = D.zeroLocus ∧
      D.zeroLocus ∩ U ⊆ J.regularLocus ∧ HasAdaptedCharts ψ (D.zeroLocus ∩ U) c := by
  obtain ⟨J, hJ, hs⟩ := D.exists_ideal
  suffices h : ∀ x ∈ D.zeroLocus ∩ U, x ∈ J.regularLocus ∧
      ∃ (φ : OpenPartialHomeomorph M E) (τ : Fin c ↪ Fin n),
        x ∈ φ.source ∧ IsAdaptedChart ψ (D.zeroLocus ∩ U) φ τ from
    ⟨J, hJ, fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
  intro x hx
  obtain ⟨i, hi, σ, hind, hsub⟩ := hrank x hx
  obtain ⟨φ, τ, hφ, hxφ, he0, he⟩ := exists_chart_extending ψ (fun a => D.eqn i (σ a)) x
    (fun a => (D.analytic i (σ a)).contMDiffAt ((D.domain i).isOpen.mem_nhds hi))
    (fun a => hx.1 i hi (σ a)) hind
  have ht (a : Fin c) : ψ (φ x) (τ a) = 0 := by rw [he0, map_zero, Pi.zero_apply]
  obtain ⟨V, hV, ho, hxV⟩ := eventually_nhds_iff.mp
    (hsub.and (((D.domain i).isOpen.inter hU).eventually_mem ⟨hi, hx.2⟩))
  have hzero (y : M) (hy : y ∈ φ.source) (hv : y ∈ V) :
      y ∈ D.zeroLocus ∩ U ↔ ∀ a, ψ (φ y) (τ a) = 0 := by
    obtain ⟨himp, hi', hu⟩ := hV y hv
    refine ⟨fun h a => (he y hy a).symm.trans (h.1 i hi' _), ?_⟩
    exact fun h => ⟨(D.mem_zeroLocus_iff hi').mpr (himp fun a => (he y hy a).trans (h a)), hu⟩
  refine ⟨?_, φ.restrOpen V ho, τ, ⟨hxφ, hxV⟩, ?_, fun y hy => hzero y hy.1 hy.2⟩
  · have heq : J.stalkIdeal x = Ideal.span (range fun a => coord E ψ φ hφ hxφ (τ a)) := by
      rw [hs i x hi]
      apply le_antisymm
      · rw [← Hironaka.Manifold.vanishingStalk_zeroSet_eq_span_coord ψ hφ hxφ τ ht]
        apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, mem_vanishingStalk_iff, germ_eq, Germ.vanishesOn_coe]
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxV)]
          with y hy hv
        exact ((hzero y hy.1 hv).mpr hy.2).1 i (hV y hv).2.1 j
      · apply Ideal.span_le.mpr
        rintro _ ⟨a, rfl⟩
        apply Ideal.subset_span
        refine ⟨σ a, ?_⟩
        apply stalkToGerm_injective 𝓘(ℂ, E) ω M x
        rw [germ_eq, stalkToGerm_coord, Germ.coe_eq]
        filter_upwards [φ.open_source.mem_nhds hxφ] with y hy
        rw [he y hy a, extendSection_of_mem ℂ E _ hy]
        rfl
    change IsRegularLocalRing (AnalyticManifold.IdealSheaf.stalkRing M x ⧸ J.stalkIdeal x)
    rw [heq]
    exact isRegularLocalRing_quotient_span_coord φ hφ hxφ τ ht
  · rw [OpenPartialHomeomorph.restrOpen_eq_restr]
    exact restr_mem_maximalAtlas _ hφ ho

end AnalyticEquations

end UniformSkoda.Reduction
