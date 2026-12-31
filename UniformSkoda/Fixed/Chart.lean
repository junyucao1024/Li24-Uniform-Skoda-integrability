module

public import UniformSkoda.Fixed.Propagation
public import UniformSkoda.MongeAmpere.ChartDensity
public import UniformSkoda.Local

/-!
# The local step of the fixed-manifold Skoda estimate

Use the same local theorem as in the normal crossings proof. On a
fixed chart the smooth density has a fixed upper bound on a smaller
closed ball, so no scaling of the measure is needed.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory PshLines
open scoped Topology ENNReal
open UniformSkoda.MongeAmpere

namespace UniformSkoda.Fixed

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {e : OpenPartialHomeomorph X (Space n)} {μ : Measure X} {ρ : Space n → ℝ}

/-- Transfer the estimate to the manifold, without assuming that the
chart or its inverse is measurable outside its domain. -/
theorem chart_bound {V : Set X} (hv : MeasurableSet V) (hs : V ⊆ e.source)
    (hm : InChart e μ ρ) (hc : ContinuousOn ρ e.target)
    {K : Set (Space n)} (hk : e '' V ⊆ K)
    {D : ℝ} (hd : ∀ z ∈ K, ρ z ≤ D) {u : X → EReal} (hu : UpperSemicontinuous u) (α : ℝ) :
    (∫⁻ y in V, Skoda.exponentialWeight α (u y) ∂μ) ≤
      ENNReal.ofReal D * ∫⁻ z in K, Skoda.exponentialWeight α (u (e.symm z)) := by
  have ht := chart_image_measurable _ hv hs
  have hi : e '' V ⊆ e.target := (e.mapsTo.mono_left hs).image_subset
  let f := fun z => Skoda.exponentialWeight α (u (e.symm z))
  have hf : AEMeasurable f (volume.restrict (e '' V)) :=
    Skoda.aemeasurable_exponentialWeight_restrict ht ((hu.upperSemicontinuousOn univ).comp
      (e.symm.continuousOn.mono hi) (mapsTo_univ _ _)) α _
  have hf' : AEMeasurable f ((μ.restrict V).map e) := by
    rw [hm.map_eq hv hs]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hd' : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) (volume.restrict (e '' V)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hc.mono hi)).aemeasurable ht
  calc
    _ = ∫⁻ y in V, f (e y) ∂μ := by
      apply setLIntegral_congr_fun hv
      intro y hy
      simp only [f, e.left_inv (hs hy)]
    _ = ∫⁻ z in e '' V, ENNReal.ofReal (ρ z) * f z := by
      rw [← lintegral_map' hf' ((e.continuousOn.mono hs).aemeasurable hv), hm.map_eq hv hs,
        lintegral_withDensity_eq_lintegral_mul₀ hd' hf]
      rfl
    _ ≤ ∫⁻ z in e '' V, ENNReal.ofReal D * f z :=
      setLIntegral_mono' ht fun z hz =>
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hd z (hk hz))) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_mono_set hk) _

variable {F : Set (X → EReal)}

theorem Step.of_charts (n : ℕ)
    (hu : ∀ u ∈ F, UpperSemicontinuous u ∧ ∀ y, u y ≤ 0)
    (hc : ∀ x, ∃ (e : OpenPartialHomeomorph X (Space n)) (W : Set (Space n))
        (ρ p : Space n → ℝ), x ∈ e.source ∧ e x ∈ W ∧ IsOpen W ∧ W ⊆ e.target ∧
        InChart e μ ρ ∧ ContinuousOn ρ e.target ∧ ContinuousOn p W ∧
        ∀ u ∈ F, PlurisubharmonicOn (fun z => u (e.symm z) + (p z : EReal)) W) :
    Step F μ := by
  intro x
  obtain ⟨e, W, ρ, p, hx, hw, ho, ht, hm, hρ, hp, hf⟩ := hc x
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hw)
  obtain ⟨P, hP⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hp.mono hs)
  obtain ⟨D, hD⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (hρ.mono (hs.trans ht))
  let K := closedBall (e x) (r / 2)
  let B := ball (e x) (r / 2)
  let V := e.symm '' B
  have hk : K ⊆ ball (e x) r := closedBall_subset_ball (by linarith)
  have hrw : ball (e x) r ⊆ W := ball_subset_closedBall.trans hs
  have hb : B ⊆ K := ball_subset_closedBall
  have hbt : B ⊆ e.symm.source := hb.trans (hk.trans (hrw.trans ht))
  have hv : IsOpen V := e.symm.isOpen_image_of_subset_source isOpen_ball hbt
  have hvs : V ⊆ e.source := (e.symm.mapsTo.mono_left hbt).image_subset
  have hvi : e '' V ⊆ K := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [e.right_inv (hbt hz)]
    exact hb hz
  refine ⟨V, hv, ⟨e x, mem_ball_self (half_pos hr), e.left_inv hx⟩, ?_⟩
  intro H hH
  have hP' : 0 ≤ P := (norm_nonneg _).trans (hP _ (mem_closedBall_self hr.le))
  obtain ⟨α, A, hα, hA, hest⟩ := local_skoda volume isOpen_ball (convex_ball _ _).isPreconnected
    (isCompact_closedBall _ _) hk hP' hH
  refine ⟨α, (|D| + 1) * A, hα, by positivity, ?_⟩
  intro u huf hseed
  obtain ⟨y, hy, hy'⟩ := hseed
  have hk' : ∃ z ∈ K, ((-H : ℝ) : EReal) ≤ (u ∘ e.symm) z :=
    ⟨e y, hvi (mem_image_of_mem e hy), by
      simpa only [Function.comp_apply, e.left_inv (hvs hy)] using hy'⟩
  have hp' (z) (hz : z ∈ ball (e x) r) : (u ∘ e.symm) z ≤ 0 ∧ |p z| ≤ P :=
    ⟨(hu u huf).2 _, by simpa only [Real.norm_eq_abs] using hP z (ball_subset_closedBall hz)⟩
  have hd (z) (hz : z ∈ K) : ρ z ≤ |D| + 1 := by
    have hl := (le_abs_self _).trans
      (show |ρ z| ≤ D by simpa only [Real.norm_eq_abs] using hD z (ball_subset_closedBall (hk hz)))
    linarith [le_abs_self D]
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (chart_bound hv.measurableSet hvs hm hρ hvi hd (hu u huf).1 α).trans
    (mul_le_mul_right (hest (u ∘ e.symm) p ((hf u huf).mono hrw) hp' hk').2 _)

end UniformSkoda.Fixed
