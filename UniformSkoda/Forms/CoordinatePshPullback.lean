module

public import UniformSkoda.Forms.CoordinatePsh
public import UniformSkoda.Forms.CoordinatePshComparison

/-!
# Holomorphic pullback of singular PSH functions

Li §2, Theorem 2.9. On a holomorphic curve, harmonic comparison implies
the ordinary circle submean inequalities below a finite upper bound.
The boundary argument uses the harmonic approximation and monotone
majorants of `PshLines.FirstPass`. Passing to Euclidean coordinates
removes the inner product hypothesis of the graph calculation. This
identifies the two PSH criteria on every open set in a finite-dimensional
complex normed space, and gives pullback by holomorphic maps.
-/

public section
noncomputable section

open Set Metric Filter PshLines InnerProductSpace
open scoped Topology ENNReal

namespace UniformSkoda

namespace DiscComparison

open PshLines.FirstPass

private theorem center_le_average {w : ℂ → EReal} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hcmp : ∀ h : ℂ → ℝ, HarmonicOnNhd h univ →
      (∀ z ∈ sphere c r, w z ≤ (h z : EReal)) → w c ≤ (h c : EReal))
    {g : ℂ → ℝ} (hg : Continuous g) (hmajor : ∀ z ∈ sphere c r, w z ≤ (g z : EReal)) :
    w c ≤ ((Real.circleAverage g c r : ℝ) : EReal) := by
  by_contra! hbad
  obtain ⟨b, hb, hb'⟩ := EReal.exists_rat_btwn_of_lt hbad
  let ε := ((b : ℝ) - Real.circleAverage g c r) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb))
  obtain ⟨h, hh, ha⟩ :=
    exists_global_harmonic_uniformApproxOn_sphere c (abs_pos.mpr hr.ne') hg.continuousOn hε
  have hupper : w c ≤ ((h c + ε : ℝ) : EReal) := by
    refine hcmp _ (hh.add (harmonicOnNhd_const ε)) ?_
    intro z hz
    apply (hmajor z hz).trans
    change (g z : EReal) ≤ ((h z + ε : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    have := (abs_lt.mp (ha z (by rwa [abs_of_pos hr]))).1
    linarith
  have hi : CircleIntegrable h c r := (hh.continuousOn.mono (subset_univ _)).circleIntegrable'
  have hj : CircleIntegrable g c r := hg.continuousOn.circleIntegrable'
  have hk := circleIntegrable_const ε c r
  have hm : Real.circleAverage h c r ≤ Real.circleAverage (fun z => g z + ε) c r := by
    refine Real.circleAverage_mono hi (hj.add hk) ?_
    intro z hz
    linarith [(abs_lt.mp (ha z hz)).2]
  rw [(hh.mono (subset_univ _)).circleAverage_eq, Real.circleAverage_fun_add hj hk,
    Real.circleAverage_const] at hm
  apply hb'.not_ge (hupper.trans (EReal.coe_le_coe_iff.mpr ?_))
  unfold ε at *
  linarith

/-- An upper semicontinuous function obeying harmonic comparison has
the circle inequalities even on discs contained in its pole set. -/
theorem circleSubmean_of_comparison {w : ℂ → EReal} {V : Set ℂ}
    (hw : UpperSemicontinuousOn w V)
    (hcmp : ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ V →
      ∀ h : ℂ → ℝ, HarmonicOnNhd h univ →
        (∀ z ∈ sphere c r, w z ≤ (h z : EReal)) → w c ≤ (h c : EReal)) :
    CircleSubmeanOn w V := by
  intro c r hr hD C hC
  let K := sphere c r
  have hne : K.Nonempty := ⟨circleMap c r 0, circleMap_mem_sphere c hr.le 0⟩
  have hbound : ∀ z ∈ K, w z ≤ (C : EReal) := fun z hz => hC z (sphere_subset_closedBall hz)
  have ht : ∀ z ∈ K, w z ≠ ⊤ :=
    fun z hz => ((hbound z hz).trans_lt (EReal.coe_lt_top _)).ne
  have husc := hw.mono (show K ⊆ V from sphere_subset_closedBall.trans hD)
  have hdef : circleDeficit w c 1 r C ≤
      ENNReal.ofReal (2 * Real.pi) * ((C : EReal) - w c).toENNReal := by
    refine circleSubmean_of_continuous_antitone_majorants c (uscSupConvolution K w C)
      (continuous_uscSupConvolution hne ht hbound) ?_ ?_ ?_ ?_
    · exact fun n z _ => uscSupConvolution_le hne ht hbound n z
    · exact fun θ i j hij => EReal.coe_le_coe_iff.mpr
        (uscSupConvolution_antitone hne ht hbound _ hij)
    · intro θ
      apply iInf_coe_uscSupConvolution hne husc ht hbound
      simpa [K, circleMap] using circleMap_mem_sphere c hr.le θ
    · intro n
      exact center_le_average hr (hcmp c r hr hD) (continuous_uscSupConvolution hne ht hbound n)
        (fun _ hz => le_coe_uscSupConvolution hne ht hbound n hz)
  simpa [circleDeficit, circleMap] using hdef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem disc_psh_inner {U : Set E} (hU : IsOpen U) {u : E → EReal}
    (hu : PlurisubharmonicOn u U) : HolomorphicDiscPshOn u U := by
  refine ⟨fun x hx => (hu x hx).ne_top, hu.upperSemicontinuousOn, ?_⟩
  intro V hV f hf hm
  refine circleSubmean_of_comparison (hu.upperSemicontinuousOn.comp hf.continuousOn hm) ?_
  intro c r hr hD h hh hs
  exact le_harmonic_center hU hu hV hf hm hr hD (hh.mono (subset_univ V)) hs

end DiscComparison

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On an open set in finite complex dimension, the affine disc criterion
and the criterion using every holomorphic disc are equivalent. -/
theorem holomorphicDiscPshOn_iff_psh {U : Set E} (hU : IsOpen U) {u : E → EReal} :
    HolomorphicDiscPshOn u U ↔ PlurisubharmonicOn u U := by
  refine ⟨fun h => h.psh hU, fun hu => ?_⟩
  obtain ⟨L⟩ : Nonempty (E ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E))) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq finrank_euclideanSpace_fin.symm
  have h := DiscComparison.disc_psh_inner (hU.preimage L.symm.continuous)
    (hu.comp_continuousLinearMap L.symm.toContinuousLinearMap)
  have hm : MapsTo L U (L.symm ⁻¹' U) := fun z hz => by simpa using hz
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
    using h.comp L.differentiable.differentiableOn hm

/-- Pullback by a holomorphic map preserves the extended-real PSH germs,
even if the image lies entirely in the polar set. -/
theorem psh_comp_holomorphic {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {u : E → EReal} (hu : PlurisubharmonicOn u U) {f : F → E}
    (hf : DifferentiableOn ℂ f V) (hm : MapsTo f V U) : PlurisubharmonicOn (u ∘ f) V :=
  (((holomorphicDiscPshOn_iff_psh hU).mpr hu).comp hf hm).psh hV

/-- The same holomorphic pullback property using germs at one point. -/
theorem pshAt_comp {ψ : E → EReal} {f : F → E} {z : F}
    (hp : PlurisubharmonicAt ψ (f z)) (hf : AnalyticAt ℂ f z) :
    PlurisubharmonicAt (ψ ∘ f) z := by
  obtain ⟨U, hu, hz, hs⟩ := hp
  obtain ⟨B, hb, ho, hz'⟩ := _root_.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hf.continuousAt.eventually (hu.eventually_mem hz)))
  exact psh_comp_holomorphic hu ho (hs.plurisubharmonicOn hu)
    (fun w hw => (hb w hw).1.differentiableAt.differentiableWithinAt)
    (fun w hw => (hb w hw).2) z hz'

end UniformSkoda
