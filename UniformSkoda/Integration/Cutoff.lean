module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PshLines.TestLeviPairing
import Mathlib.Tactic

/-!
# Localization of the weak Levi pairing

A local potential only needs to be smooth on the chart. Extend it near
the compact support of each test before applying the distributional
identity for functions on the entire coordinate vector space.
-/

public section
noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Distributions ContDiff

namespace UniformSkoda.Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K U : Set E} {f : E → ℝ}

/-- A function that is smooth in a neighbourhood of its topological
support is smooth everywhere. -/
theorem smooth_of_tsupport {n : ℕ∞ω} (ho : IsOpen U)
    (hs : tsupport f ⊆ U) (hf : ContDiffOn ℝ n f U) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt (ho.mem_nhds (hs hx))
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

/-- Multiply a test function by a smooth factor defined only on the
domain of testing. Its support does not increase. -/
@[expose] def mulTest {U : Opens E} (ψ : 𝓓(U, ℝ)) (c : E → ℝ)
    (hc : ContDiffOn ℝ ∞ c U) : 𝓓(U, ℝ) where
  toFun x := ψ x * c x
  contDiff' := smooth_of_tsupport U.isOpen
    (tsupport_mul_subset_left.trans ψ.tsupport_subset) (ψ.contDiff.contDiffOn.mul hc)
  hasCompactSupport' := ψ.hasCompactSupport.mul_right (f' := c)
  tsupport_subset' := tsupport_mul_subset_left.trans ψ.tsupport_subset

variable [FiniteDimensional ℝ E]

/-- A smooth cutoff which is one near a compact set and vanishes near
every point outside the prescribed open set. -/
theorem exists_cutoff (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨V, hv, hkv, hvu⟩ := hK.exists_isOpen_closure_subset (ho.mem_nhdsSet.mpr hs)
  obtain ⟨W, hw, hkw, hwv⟩ := hK.exists_isOpen_closure_subset (hv.mem_nhdsSet.mpr hkv)
  obtain ⟨a, ha, had, har⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, hb, hbd, hbr⟩ := isClosed_closure.isOpen_compl.exists_contDiff_support_eq
    (n := ⊤) (s := (closure W)ᶜ)
  have ha' (x : E) : 0 ≤ a x := (har (mem_range_self x)).1
  have hb' (x : E) : 0 ≤ b x := (hbr (mem_range_self x)).1
  have hab (x : E) : 0 < a x + b x := by
    by_cases hx : x ∈ closure W
    · have h : x ∈ Function.support a := ha.symm ▸ hwv hx
      exact add_pos_of_pos_of_nonneg ((ha' x).lt_of_ne' h) (hb' x)
    · have h : x ∈ Function.support b := hb.symm ▸ (show x ∈ (closure W)ᶜ from hx)
      exact add_pos_of_nonneg_of_pos (ha' x) ((hb' x).lt_of_ne' h)
  refine ⟨fun x => a x / (a x + b x), had.div (had.add hbd) (fun x => (hab x).ne'),
    ?_, ?_, ?_⟩
  · refine (closure_mono ?_).trans hvu
    intro x hx
    rw [← ha]
    exact fun h => hx (by simp [h])
  · exact fun x => ⟨div_nonneg (ha' x) (hab x).le, (div_le_one (hab x)).mpr
      (le_add_of_nonneg_right (hb' x))⟩
  · intro x hx
    filter_upwards [hw.eventually_mem (hkw hx)] with y hy
    have hby : b y = 0 := by
      by_contra h
      have h' : y ∈ (closure W)ᶜ := hb ▸ (show y ∈ Function.support b from h)
      exact h' (subset_closure hy)
    have hay : y ∈ Function.support a := ha.symm ▸ hwv (subset_closure hy)
    rw [hby, add_zero, div_self hay]

theorem extend_smooth_near {n : ℕ∞} (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ g : E → ℝ, ContDiff ℝ n g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hd, ht, _, he⟩ := exists_cutoff hK ho hs
  refine ⟨fun x => χ x * f x, smooth_of_tsupport ho (tsupport_mul_subset_left.trans ht)
    (((hd.of_le (by simp)).contDiffOn).mul hf), ?_⟩
  intro x hx
  filter_upwards [he x hx] with y hy
  rw [hy, one_mul]

end UniformSkoda.Integration
