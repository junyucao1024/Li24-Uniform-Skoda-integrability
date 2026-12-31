module

public import UniformSkoda.TestFunction.Levi
public import CalabiYau.Geometry.Complex.Forms.ComplexHessian
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Local computations with Kähler potentials

Cutting off an individual local potential lets one use the global
change-of-charts and closedness results without imposing a global
potential on a compact Kähler manifold.

The Levi form is that of UniformSkoda.TestFunction.
-/

public section
noncomputable section

open Set Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology MatrixOrder ComplexOrder

namespace UniformSkoda.MongeAmpere

open TestFunction

/-- The model of a complex n-dimensional fibre. -/
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

theorem extend_smooth_germ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    {x : M} {f : M → ℝ} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f y) :
    ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hf
  have hd : Disjoint Uᶜ {x} := disjoint_singleton_right.mpr (not_not.mpr hx)
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, E) (n := ⊤) ho.isClosed_compl isClosed_singleton hd
  refine ⟨fun y => χ y * f y, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ U
    · have mul : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
      exact mul.comp_contMDiffAt ((χ.contMDiff y).prodMk_space (hU hy))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hy))] with w hw
      rw [hw, zero_mul]
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with w hw
    rw [hw, one_mul]

variable {n : ℕ}

theorem form_ext {α β : Space n [⋀^Fin 2]→L[ℝ] ℝ} (ha : α.IsOneOne) (hb : β.IsOneOne)
    (h : ∀ v, α ![v, Complex.I • v] = β ![v, Complex.I • v]) : α = β := by
  apply ha.ext hb
  apply le_antisymm
  · exact (isNonneg_sub_iff hb ha).mp ⟨hb.sub ha, fun v => sub_nonneg.mpr (h v).le⟩
  · exact (isNonneg_sub_iff ha hb).mp ⟨ha.sub hb, fun v => sub_nonneg.mpr (h v).ge⟩

theorem ddbar_eval {f : Space n → ℝ} {z : Space n} (hf : ContDiffAt ℝ 2 f z) (v : Space n) :
    ddbar f z ![v, Complex.I • v] = levi f z v / 2 := by
  rw [ddbar_apply hf, smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg, sub_neg_eq_add,
    add_comm, levi]
  rfl

/-- The second-order operator is local even for functions which are not
differentiable outside the domain where they agree. -/
theorem ddbar_congr {f g : Space n → ℝ} {z : Space n} (h : f =ᶠ[𝓝 z] g) : ddbar f z = ddbar g z := by
  have hf : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g := h.fderiv
  unfold ddbar
  congr 1
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [hf] with w hw
  rw [hw]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] {x : M} {z : Space n}
    {A B : FormField (Space n) M 2} {f g : M → ℝ}

theorem mddbar_congr (h : f =ᶠ[𝓝 x] g) : mddbar n f x = mddbar n g x := by
  unfold mddbar
  apply ddbar_congr
  have hc := (continuousAt_extChartAt_symm'' (I := 𝓘(ℝ, Space n)) (mem_extChartAt_target x)).tendsto
  rw [(extChartAt 𝓘(ℝ, Space n) x).left_inv (mem_extChartAt_source x)] at hc
  exact h.comp_tendsto hc

variable [IsManifold 𝓘(ℂ, Space n) ω M]

theorem chartRep_congr (hz : z ∈ (extChartAt 𝓘(ℝ, Space n) x).target) (he : A =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, Space n) x).symm z)] B) :
    A.chartRep x =ᶠ[𝓝 z] B.chartRep x := by
  filter_upwards [(continuousAt_extChartAt_symm'' hz).eventually he] with w hw
  unfold FormField.chartRep
  rw [hw]

/-- It suffices to provide a different smooth representative in the
germ at each point. -/
@[expose] def LocallyPotential (A : FormField (Space n) M 2) : Prop :=
  ∀ y, ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ f ∧ A =ᶠ[𝓝 y] mddbar n f

theorem LocallyPotential.smooth (h : LocallyPotential A) : A.IsSmooth := by
  intro x z hz
  obtain ⟨f, hf, he⟩ := h ((extChartAt 𝓘(ℝ, Space n) x).symm z)
  exact (isSmooth_mddbar hf x z hz).congr_of_eventuallyEq
    ((chartRep_congr hz he).filter_mono nhdsWithin_le_nhds) (chartRep_congr hz he).eq_of_nhds

theorem LocallyPotential.closed (h : LocallyPotential A) : A.IsClosed := by
  funext x
  obtain ⟨f, hf, he⟩ := h x
  have hx : A =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, Space n) x).symm (extChartAt 𝓘(ℝ, Space n) x x))] mddbar n f := by
    rwa [(extChartAt 𝓘(ℝ, Space n) x).left_inv (mem_extChartAt_source x)]
  exact (chartRep_congr (mem_extChartAt_target x) hx).extDeriv_eq.trans
    (congrFun (isClosed_mddbar hf) x)

theorem chartRep_of_local (hz : z ∈ (extChartAt 𝓘(ℝ, Space n) x).target)
    (hf : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ f) (he : A =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, Space n) x).symm z)] mddbar n f)
    {u : Space n → ℝ} (hu : f ∘ (extChartAt 𝓘(ℝ, Space n) x).symm =ᶠ[𝓝 z] u) :
    A.chartRep x z = ddbar u z :=
  (chartRep_congr hz he).eq_of_nhds.trans ((chartRep_mddbar hf x hz).trans (ddbar_congr hu))

end UniformSkoda.MongeAmpere
