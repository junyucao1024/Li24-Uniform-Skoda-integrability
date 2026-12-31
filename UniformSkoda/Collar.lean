module

public import UniformSkoda.Strata
public import UniformSkoda.RegularPoint

/-!
# From vertex heights to local upper and lower bounds

The upper bound near the open stratum is quantitative. It has error of order
`1 / logLength t`, even when the vertex height is a fixed distance below zero.
The converse uses a patch with all other logarithmic depths between two
and four. See Li, §§2.3–2.4.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The hypothesis and conclusion used in moving from a component to
all logarithmic scales are local along a filter of nearby fibres. The
uniform constant here is independent of the logarithmic radius. -/
@[expose] def AllSlices (l : Filter ι) (t : ι → ℂ) (u : ι → X → EReal)
    (c : Chart X) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in l,
    ∀ r, Inside (c.length (t n)) r → SlicePoint (u n ∘ c.lift (t n)) r (-H)

namespace Chart
variable (c : Chart X)

/-- Every point of a regular face in the inner chart has a neighbourhood
on which all the remaining coordinates stay bounded away from zero. -/
theorem exists_collar {i : Option (Fin c.p)} {z : Ambient c.p c.q}
    (hz : z ∈ interior c.coreDomain) (hf : z ∈ c.face i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 z, V ⊆ c.coreDomain ∧
      ∀ w ∈ V, ∀ j, j ≠ i → Real.exp (-C) < ‖w.1 j‖ := by
  obtain ⟨B, hb⟩ := (Set.finite_range (fun j => -Real.log ‖z.1 j‖)).bddAbove
  let C := max B 0 + 1
  let V := {w : Ambient c.p c.q | w ∈ c.coreDomain ∧
    ∀ j, j ≠ i → Real.exp (-C) < ‖w.1 j‖}
  refine ⟨C, by dsimp [C]; positivity, V, ?_, fun _ h => h.1, fun _ h => h.2⟩
  have hV : ∀ᶠ w in 𝓝 z, ∀ j, j ≠ i → Real.exp (-C) < ‖w.1 j‖ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall (fun _ h => (h hj).elim)
    have hlt : Real.exp (-C) < ‖z.1 j‖ := by
      rw [← Real.exp_log (norm_pos_iff.mpr (hf.2.2 j hj)), Real.exp_lt_exp]
      have e : -Real.log ‖z.1 j‖ ≤ B := hb (Set.mem_range_self j)
      dsimp [C]
      linarith [le_max_left B 0]
    exact Filter.Eventually.mono ((isOpen_lt continuous_const
      (show Continuous (fun w : Ambient c.p c.q => ‖w.1 j‖) by fun_prop)).mem_nhds hlt :
      ∀ᶠ w in 𝓝 z, Real.exp (-C) < ‖w.1 j‖) (fun _ h _ => h)
  exact inter_mem (mem_interior_iff_mem_nhds.mp hz) hV

/-- The reference point on a face where each other coordinate has modulus
`exp (-3)`. -/
@[expose] def reference (i : Option (Fin c.p)) : Ambient c.p c.q :=
  (fun j => if j = i then 0 else (Real.exp (-3) : ℂ), 0)

theorem reference_mem (i : Option (Fin c.p)) : c.reference i ∈ c.face i := by
  refine ⟨?_, by simp [reference], fun j hj => ?_⟩
  · rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one]
    refine ⟨fun j => ?_, by simp [reference]⟩
    by_cases h : j = i
    · simp [reference, h]
    · norm_num [reference, h, Complex.norm_exp]
  · simp [reference, hj]

/-- A fixed open neighbourhood of the reference point imposes the depth
conditions for extrapolation. -/
theorem reference_nhds (i : Option (Fin c.p)) :
    ∃ V ∈ 𝓝 (c.reference i), V ⊆ ball 0 1 ∧
      ∀ w ∈ V, ‖w.2‖ ≤ 1/4 ∧ (∀ j, ‖w.1 j‖ ≤ Real.exp (-2)) ∧
        ∀ j, j ≠ i → Real.exp (-4) ≤ ‖w.1 j‖ := by
  have hw : ∀ᶠ w in 𝓝 (c.reference i), ‖w.2‖ ≤ 1/4 :=
    Filter.Eventually.mono ((isOpen_lt (show Continuous (fun w : Ambient c.p c.q => ‖w.2‖) by fun_prop)
      continuous_const).mem_nhds (by norm_num [reference]) :
        ∀ᶠ w in 𝓝 (c.reference i), ‖w.2‖ < 1/4) (fun _ h => h.le)
  have hj (j : Option (Fin c.p)) :
      Continuous (fun w : Ambient c.p c.q => ‖w.1 j‖) := by fun_prop
  have hu : ∀ᶠ w in 𝓝 (c.reference i), ∀ j, ‖w.1 j‖ ≤ Real.exp (-2) := by
    refine eventually_all.mpr fun j => ?_
    have h : ‖(c.reference i).1 j‖ < Real.exp (-2) := by
      by_cases e : j = i
      · simpa [reference, e] using Real.exp_pos (-2)
      · norm_num [reference, e, Complex.norm_exp, Real.exp_lt_exp]
    exact Filter.Eventually.mono ((isOpen_lt (hj j) continuous_const).mem_nhds h :
      ∀ᶠ w in 𝓝 (c.reference i), ‖w.1 j‖ < Real.exp (-2)) (fun _ h => h.le)
  have hl : ∀ᶠ w in 𝓝 (c.reference i), ∀ j, j ≠ i → Real.exp (-4) ≤ ‖w.1 j‖ := by
    refine eventually_all.mpr fun j => ?_
    by_cases e : j = i
    · exact Eventually.of_forall (fun _ h => (h e).elim)
    have h : Real.exp (-4) < ‖(c.reference i).1 j‖ := by
      norm_num [reference, e, Complex.norm_exp, Real.exp_lt_exp]
    exact Filter.Eventually.mono ((isOpen_lt continuous_const (hj j)).mem_nhds h :
      ∀ᶠ w in 𝓝 (c.reference i), Real.exp (-4) < ‖w.1 j‖) (fun _ h _ => h.le)
  obtain ⟨V, hv, hv'⟩ := (hw.and (hu.and hl)).exists_mem
  exact ⟨V ∩ ball 0 1, inter_mem hv (isOpen_ball.mem_nhds (c.reference_mem i).1),
    inter_subset_right, fun w h => hv' w h.1⟩

end Chart

namespace Model
variable {M : Model X} {c : Chart X} {l : Filter ι} {t : ι → ℂ}
  {u : ι → X → EReal} {b : ι → ℝ} {H : ℝ}

theorem upperAt_of_vertex (ht : Tendsto t l (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in l, M.Normalized (t n) (u n)) (hc : c ∈ M.atlas)
    {i : Option (Fin c.p)} {z : Ambient c.p c.q}
    (hz : z ∈ interior c.coreDomain) (hf : z ∈ c.face i)
    (hb : ∀ᶠ n in l, -H ≤ b n)
    (hB : ∀ᶠ n in l, SliceBound (u n ∘ c.lift (t n)) (vertex (c.length (t n)) i) (b n)) :
    M.UpperAt l t u b (c.map z) := by
  obtain ⟨C, hC, V, hV, hs, he⟩ := c.exists_collar hz hf
  obtain ⟨P, _, hP⟩ := c.exists_potential_bound
  refine ⟨c.map '' V, c.image_mem_nhds hf.1 hV, 2 * (c.p * C + 1) * H + 2 * P, ?_⟩
  filter_upwards [hu, hb, hB, ht.eventually self_mem_nhdsWithin,
    ht.eventually (c.eventually_length (c.p + 1)),
    (tendsto_logLength.comp ht).eventually
      (eventually_ge_atTop (2 * (c.p * C + 1)))] with n hun hbn hBn htn ht' hL
  rintro _ ⟨hy, w, hw, rfl⟩
  obtain ⟨v, hv, him⟩ := M.exists_lift hc htn (c.coreDomain_subset (hs hw)) hy
  subst w
  have hinner := c.mem_of_logParam_mem_coreDomain htn (hs hw) him
  have hi : Inside (c.length (t n)) (radial v) :=
    fun j => (by linarith [Nat.cast_nonneg (α := ℝ) c.p] : (1 : ℝ) ≤ c.p + 4).trans
      (hinner.1 j)
  have hd (j) (hj : j ≠ i) : depth (c.length (t n)) (radial v) j ≤ C := by
    have ha := he _ hw j hj
    rw [norm_logParam (div_ne_zero htn c.a_ne), Real.exp_lt_exp, neg_lt_neg_iff] at ha
    exact ha.le
  exact (hun.tubePsh htn hc hP).collar_bound hC hL ht'.2.1 hBn hbn hi hd v rfl hinner.2.2

/-- A good point of the regular stratum supplies, for every small fibre, a
point in the prescribed range of depths. -/
theorem slicePoint_of_reference (ht : Tendsto t l (𝓝[≠] (0 : ℂ))) (hc : c ∈ M.atlas)
    {i : Option (Fin c.p)} (hx : M.GoodAt l t u b (c.map (c.reference i))) :
    ∃ D : ℝ, ∀ᶠ n in l, ∃ r : Fin c.p → ℝ,
      (∀ j, 2 ≤ depth (c.length (t n)) r j) ∧
      (∀ j, j ≠ i → depth (c.length (t n)) r j ≤ 4) ∧
      SlicePoint (u n ∘ c.lift (t n)) r (b n - D / logLength (t n)) := by
  obtain ⟨V, hv, hs, he⟩ := c.reference_nhds i
  obtain ⟨D, hd⟩ := hx (c.map '' V) (c.image_mem_nhds (c.reference_mem i).1 hv)
  refine ⟨D, ?_⟩
  filter_upwards [hd, ht.eventually self_mem_nhdsWithin] with n hn htn
  obtain ⟨_, ⟨hy, w, hw, rfl⟩, hmin⟩ := hn
  obtain ⟨z, hz, _⟩ := M.exists_lift hc htn (hs hw) hy
  subst w
  obtain ⟨hw', hlo, hhi⟩ := he _ hw
  refine ⟨radial z, fun j => ?_, fun j hj => ?_, z, rfl, hw', hmin⟩
  · have h := hlo j
    rwa [norm_logParam (div_ne_zero htn c.a_ne), Real.exp_le_exp, neg_le_neg_iff] at h
  · have h := hhi j hj
    rwa [norm_logParam (div_ne_zero htn c.a_ne), Real.exp_le_exp, neg_le_neg_iff] at h

/-- The height at one regular point near the chosen component suffices
for lower bounds on *all* the scales of this chart. -/
theorem allSlices_of_reference (ht : Tendsto t l (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in l, M.Normalized (t n) (u n)) (hc : c ∈ M.atlas)
    {i : Option (Fin c.p)} (hH : 0 ≤ H) (hb : ∀ᶠ n in l, -H ≤ b n)
    (hB : ∀ᶠ n in l, SliceBound (u n ∘ c.lift (t n)) (vertex (c.length (t n)) i) (b n))
    (hx : M.GoodAt l t u b (c.map (c.reference i))) : AllSlices l t u c := by
  obtain ⟨D, hd⟩ := M.slicePoint_of_reference ht hc hx
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  let F := H + 2 * (D + (2 * ((c.p : ℝ) * 8 + 1) * H + 2 * P) + 2 * P) + 1
  refine ⟨max F 0, le_max_right _ _, ?_⟩
  filter_upwards [hu, hb, hB, hd, ht.eventually self_mem_nhdsWithin,
    ht.eventually (c.eventually_length (c.p + 1)),
    (tendsto_logLength.comp ht).eventually
      (eventually_ge_atTop (2 * ((c.p : ℝ) * 8 + 1)))] with n hun hbn hBn hdn htn ht' hL
  obtain ⟨x, hx, hi, h⟩ := hdn
  intro r hr
  have hs := (hun.tubePsh htn hc hP).all_slices_of_collar hL ht'.2.1 ht'.2.2 hBn hbn hx hi h hH hp hr
  obtain ⟨z, hz, hw, he⟩ := hs
  exact ⟨z, hz, hw, (EReal.coe_le_coe_iff.mpr (neg_le_neg (le_max_left F 0))).trans he⟩

end Model

end UniformSkoda
