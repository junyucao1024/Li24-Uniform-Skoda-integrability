module

public import UniformSkoda.Fixed.Tian
public import UniformSkoda.Forms.CoordinatePshPullback
public import PshLines.PshAddition

/-!
# Independence of the PSH test from local choices of potentials

Start with a single corrected PSH germ in some frame at each point.
Its upper semicontinuity descends to the manifold. On overlaps use
the equality of the Hessians and the holomorphic pullback theorem
for singular PSH functions, even along polar lines.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open PshLines ContinuousAlternatingMap

variable {M : Type*} [TopologicalSpace M] {n : ℕ} [ChartedSpace (Space n) M]
  [IsManifold 𝓘(ℂ, Space n) ω M] {Ω : KahlerForm n M}
  {x y : M} {V W : Set M} {p r : M → ℝ} {u : M → EReal}

local notation "χ" => chartAt (Space n)

/-- Intrinsic normalized ω-psh functions. Choose only one frame and
one PSH germ through each point. -/
@[expose] def NormalizedPsh (Ω : KahlerForm n M) (u : M → EReal) : Prop :=
  sSup (range u) = 0 ∧ ∀ x, ∃ (V : Set M) (p : M → ℝ), x ∈ V ∧ LocalMetric Ω x V p ∧
    PlurisubharmonicAt (fun z => u ((χ x).symm z) + (p ((χ x).symm z) : EReal)) (χ x x)

theorem NormalizedPsh.upperSemicontinuous (h : NormalizedPsh Ω u) :
    UpperSemicontinuous u := by
  apply upperSemicontinuousOn_univ_iff.mp
  intro x hx'
  obtain ⟨V, p, hx, hv, hu⟩ := h.2 x
  have hsc := hu.upperSemicontinuousAt.comp ((χ x).continuousAt (hv.subset hx))
  have hn : ContinuousAt (fun y => ((-p y : ℝ) : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp (hv.smooth _ hx).continuousAt.neg
  apply ((hsc.upperSemicontinuousWithinAt _).add'
    (hn.upperSemicontinuousAt.upperSemicontinuousWithinAt _) (EReal.continuousAt_add
      (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))).congr_of_eventuallyEq hx'
  rw [nhdsWithin_univ]
  filter_upwards [(χ x).eventually_left_inverse (hv.subset hx)] with y hy
  simp only [Function.comp_apply, hy, add_assoc, ← EReal.coe_add, add_neg_cancel,
    EReal.coe_zero, add_zero]

theorem analytic_transition (hx : y ∈ (χ x).source) :
    AnalyticAt ℂ (χ y ∘ (χ x).symm) (χ x y) := by
  have ha : ContMDiffOn 𝓘(ℂ, Space n) 𝓘(ℂ, Space n) ω (χ y) (χ y).source :=
    contMDiffOn_chart
  have hb : ContMDiffOn 𝓘(ℂ, Space n) 𝓘(ℂ, Space n) ω (χ x).symm (χ x).target :=
    contMDiffOn_chart_symm
  have hy : (χ x).symm (χ x y) ∈ (χ y).source := by
    rw [(χ x).left_inv hx]
    exact mem_chart_source _ _
  have h := (ha.contMDiffAt ((χ y).open_source.mem_nhds hy)).comp (χ x y)
    (hb.contMDiffAt ((χ x).open_target.mem_nhds ((χ x).map_source hx)))
  exact (contMDiffAt_iff_contDiffAt.mp h).analyticAt

variable [CompactSpace M] [T2Space M]

theorem LocalMetric.frame (hp : LocalMetric Ω y V p) (hr : LocalMetric Ω x W r) :
    PlurisubharmonicOn (fun z =>
      ((r ((χ x).symm z) - p ((χ x).symm z) : ℝ) : EReal)) (χ x '' (W ∩ V)) := by
  have hw : W ∩ V ⊆ (χ x).source := inter_subset_left.trans hr.subset
  have hq : LocalMetric Ω x (W ∩ V) p :=
    ⟨hr.isOpen.inter hp.isOpen, hw, fun _ hz => hp.smooth _ hz.2, fun _ hz => hp.eq _ hz.2⟩
  apply psh_of_levi ((χ x).isOpen_image_of_subset_source hq.isOpen hw)
  rintro _ ⟨z, hz, rfl⟩
  have hd := (hr.positive _ hz.1).1.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have hd' := (hq.positive _ hz).1.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have hsub : ContDiffAt ℝ 2 ((r ∘ (χ x).symm) - (p ∘ (χ x).symm)) (χ x z) := hd.sub hd'
  have heq := (hr.hessian_eq_metric hz.1).trans (hq.hessian_eq_metric hz).symm
  rw [hessian_eq hd, hessian_eq hd'] at heq
  have hd0 := (isOneOne_ddbar hd).ext (isOneOne_ddbar hd') heq
  refine ⟨hsub, fun v => ?_⟩
  have h := ddbar_eval hsub v
  rw [ddbar_sub hd hd', hd0, sub_self] at h
  apply le_of_eq
  symm
  simpa [Pi.sub_def, Function.comp_def] using h.symm

theorem NormalizedPsh.in_chart (h : NormalizedPsh Ω u) (hr : LocalMetric Ω x W r) :
    PlurisubharmonicOn (fun z => u ((χ x).symm z) + (r ((χ x).symm z) : EReal))
      (χ x '' W) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨V, p, hv, hp, hu⟩ := h.2 y
  have hi := hr.subset hy
  have ht := analytic_transition hi
  have h' : (χ y ∘ (χ x).symm) (χ x y) = χ y y := by
    rw [Function.comp_apply, (χ x).left_inv hi]
  rw [← h'] at hu
  have he := pshAt_comp hu ht
  have hframe := hp.frame hr _ (mem_image_of_mem _ (show y ∈ W ∩ V from ⟨hy, hv⟩))
  apply (he.add hframe).congr
  have hc : ContinuousAt (χ x).symm (χ x y) := (χ x).symm.continuousAt ((χ x).map_source hi)
  have hm : (χ x).symm (χ x y) ∈ (χ y).source := by
    rw [(χ x).left_inv hi]
    exact hp.subset hv
  filter_upwards [hc.eventually ((χ y).eventually_left_inverse hm)] with z hz
  simp only [Function.comp_apply, hz, add_assoc, ← EReal.coe_add, add_sub_cancel]

theorem normalizedPsh_iff {U : M → Set M} {P : M → M → ℝ}
    (hx : ∀ x, x ∈ U x) (hp : ∀ x, LocalMetric Ω x (U x) (P x)) :
    NormalizedPsh Ω u ↔ Psh n U P u := by
  constructor
  · refine fun h => ⟨h.upperSemicontinuous, h.1, fun x a b => ?_⟩
    exact circleSubmeanOn_of_psh
      ((h.in_chart (hp x)).comp_affine (ContinuousLinearMap.toSpanSingleton ℂ b) a)
  · intro h
    have hk := LocalKahler.of_metric hx hp
    exact ⟨h.2.1, fun x => ⟨U x, P x, hx x, hp x,
      h.local_psh hk x _ (mem_image_of_mem _ (hx x))⟩⟩

end UniformSkoda.MongeAmpere
