module

public import UniformSkoda.MongeAmpere.Kahler
public import UniformSkoda.MongeAmpere.Disc

/-!
# Singular and smooth test potentials on a fixed Kähler manifold

The circle formulation includes identically polar lines. For the smooth
subclass, positive definiteness of the Hessian implies the line tests.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open UniformSkoda.TestFunction ContinuousAlternatingMap PshLines

universe u

variable {M : Type u} [TopologicalSpace M]

/-- Normalized ω-psh functions, tested by circle submeans in each
complex line of each coordinate domain. Values at poles are retained. -/
@[expose] def Psh (n : ℕ) [ChartedSpace (Space n) M]
    (U : M → Set M) (p : M → M → ℝ) (u : M → EReal) : Prop :=
  UpperSemicontinuous u ∧ sSup (range u) = 0 ∧ ∀ x, ∀ a b : Space n,
    let e := chartAt (Space n) x
    CircleSubmeanOn (fun z => u (e.symm (a + z • b)) + (p x (e.symm (a + z • b)) : EReal))
      ((fun z : ℂ => a + z • b) ⁻¹' (e '' U x))

variable {n : ℕ} [ChartedSpace (Space n) M]
  {U : M → Set M} {p : M → M → ℝ} {u : M → EReal}

local notation "χ" => chartAt (Space n)

theorem Psh.nonpos (hu : Psh n U p u) (y) : u y ≤ 0 :=
  (le_sSup (mem_range_self y)).trans_eq hu.2.1

omit [ChartedSpace (Space n) M] in
theorem PositiveIn.continuousOn {e : OpenPartialHomeomorph M (Space n)}
    {W : Set M} {f : M → ℝ} (h : PositiveIn e W f) :
    ContinuousOn (f ∘ e.symm) (e '' W) := by
  rintro _ ⟨y, hy, rfl⟩
  exact (h y hy).1.continuousAt.continuousWithinAt

theorem Psh.local_psh (hu : Psh n U p u) (h : LocalKahler n U p) (x : M) :
    PlurisubharmonicOn (fun z => u ((χ x).symm z) + (p x ((χ x).symm z) : EReal))
      (χ x '' U x) := by
  have hi := (h x).2.2.1
  have he : χ x '' U x ⊆ (χ x).target := ((χ x).mapsTo.mono_left hi).image_subset
  apply psh_of_circleSubmeanOn_lines ((χ x).isOpen_image_of_subset_source (h x).1 hi)
  · intro z _
    exact ((add_le_add_left (hu.nonpos _) _).trans_lt (by simp [EReal.coe_lt_top])).ne
  · exact upperSemicontinuousOn_add_coe ((hu.1.upperSemicontinuousOn univ).comp
      ((χ x).symm.continuousOn.mono he) (mapsTo_univ _ _)) (h x).2.2.2.1.continuousOn
  · exact hu.2.2 x

omit [ChartedSpace (Space n) M] in
theorem PositiveIn.levi_nonneg {e : OpenPartialHomeomorph M (Space n)}
    {W : Set M} {f : M → ℝ} (h : PositiveIn e W f) {z : Space n} (hz : z ∈ e '' W) :
    ContDiffAt ℝ 2 (f ∘ e.symm) z ∧ ∀ v, 0 ≤ levi (f ∘ e.symm) z v := by
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨hd, hp⟩ := h y hy
  have hd' := hd.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  rw [hessian_eq hd'] at hp
  have hpos : (ddbar (f ∘ e.symm) (e y)).IsPositive :=
    isPositive_iff.mpr ⟨isOneOne_ddbar hd', hp⟩
  refine ⟨hd', fun v => ?_⟩
  have hl := hpos.isNonneg.2 v
  rw [ddbar_eval hd'] at hl
  linarith

variable [IsManifold 𝓘(ℂ, Space n) ω M]

theorem LocalKahler.continuous_of_positive (h : LocalKahler n U p) {ψ : M → ℝ}
    (hp : ∀ x, PositiveIn (χ x) (U x) (ψ + p x)) : Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro x
  have hd := smooth_of_chart ((h x).2.2.1 (h x).2.1) ((hp x) x (h x).2.1).1
  simpa only [add_sub_cancel_right] using
    (hd.continuousAt.sub (h.smooth x (h x).2.1).continuousAt)

theorem Psh.of_smooth (h : LocalKahler n U p) {ψ : M → ℝ} (hz : IsGreatest (range ψ) 0)
    (hp : ∀ x, PositiveIn (χ x) (U x) (ψ + p x)) :
    Psh n U p (fun x => (ψ x : EReal)) := by
  have hψ := h.continuous_of_positive hp
  refine ⟨(continuous_coe_real_ereal.comp hψ).upperSemicontinuous, sup_coe hz, ?_⟩
  intro x a b
  dsimp only
  simp only [← EReal.coe_add]
  let g := fun z : ℂ => a + z • b
  have hg : ContDiff ℂ 2 g := by unfold g; fun_prop
  have ho := (χ x).isOpen_image_of_subset_source (h x).1 (h x).2.2.1
  apply circleSubmean_of_levi (f := ((ψ + p x) ∘ (χ x).symm) ∘ g) (ho.preimage hg.continuous)
  intro z hz
  obtain ⟨hd, hl⟩ := (hp x).levi_nonneg (show g z ∈ χ x '' U x from hz)
  refine ⟨hd.comp z ((hg.contDiffAt).restrict_scalars ℝ), fun v => ?_⟩
  rw [levi_comp hd hg.contDiffAt]
  exact hl _

end UniformSkoda.MongeAmpere
