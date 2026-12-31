module

public import UniformSkoda.Collar

/-!
# Component heights and compactness

We compare with the best height of a vertex over a given component of the
regular stratum, across a *finite* set of charts. Heights are real lower
bounds at actual points. Thus no convention for the real value of a pole is
needed. An ultrafilter is used to keep the chart and vertex fixed when
passing to a limit. The final theorem eliminates the ultrafilter.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- A vertex contributes any finite lower bound realized on its slice.
The intersection in this definition always refers to the central fibre. -/
@[expose] def heights (s : Finset (Chart X)) (S : Set X) (t : ℂ) (u : X → EReal) : Set ℝ :=
  {B | ∃ c ∈ s, ∃ i, (c.patch i ∩ S).Nonempty ∧
    SlicePoint (u ∘ c.lift t) (vertex (c.length t) i) B}

/-- Compare all vertex values on the selected stratum with one common height. -/
theorem vertex_bound_csSup {s : Finset (Chart X)} {S : Set X} {t : ℂ} {u : X → EReal}
    (hb : BddAbove (heights s S t u)) {c : Chart X} (hc : c ∈ s)
    {i : Option (Fin c.p)} (hi : (c.patch i ∩ S).Nonempty) :
    SliceBound (u ∘ c.lift t) (vertex (c.length t) i) (sSup (heights s S t u)) := by
  intro z hz hw
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := EReal.exists_rat_btwn_of_lt h
  have hrmem : (r : ℝ) ∈ heights s S t u := ⟨c, hc, i, hi, z, hz, hw, hr'.le⟩
  exact (not_lt_of_ge (le_csSup hb hrmem)) (EReal.coe_lt_coe_iff.mp hr)

theorem eventually_pick {α : Type*} [Nonempty α] {l : Filter ι} {P : ι → α → Prop}
    (h : ∀ᶠ n in l, ∃ z, P n z) : ∃ z : ι → α, ∀ᶠ n in l, P n (z n) := by
  classical
  refine ⟨fun n => if h : ∃ z, P n z then h.choose else Classical.arbitrary α, ?_⟩
  filter_upwards [h] with n hn
  rw [dite_eq_left hn]
  exact hn.choose_spec

theorem ultra_finset {α : Type*} {l : Ultrafilter ι} {s : Finset α} {P : ι → α → Prop}
    (h : ∀ᶠ n in (l : Filter ι), ∃ c ∈ s, P n c) :
    ∃ c ∈ s, ∀ᶠ n in (l : Filter ι), P n c := by
  obtain ⟨c, hc, hf⟩ := (frequently_exists_finset s).mp h.frequently
  exact ⟨c, hc, Ultrafilter.frequently_iff_eventually.mp hf⟩

namespace Model

variable {M : Model X} {s : Finset (Chart X)} {S : Set X}
  {t : ι → ℂ} {u : ι → X → EReal} {b : ι → ℝ}

theorem eventually_heights_bddAbove {l : Filter ι}
    (ht : Tendsto t l (𝓝[≠] (0 : ℂ))) (hu : ∀ᶠ n in l, M.Normalized (t n) (u n))
    (ha : ∀ c ∈ s, c ∈ M.atlas) :
    ∀ᶠ n in l, BddAbove (heights s S (t n) (u n)) := by
  have hlen : ∀ᶠ n in l, ∀ c ∈ s, (c.p : ℝ) + 1 ≤ c.length (t n) :=
    (s.eventually_all).mpr fun c _ =>
      (ht.eventually (c.eventually_length (c.p + 1))).mono fun _ h => h.1
  filter_upwards [hlen, hu, ht.eventually self_mem_nhdsWithin] with n hn h htn
  refine ⟨0, ?_⟩
  rintro B ⟨c, hc, i, _, z, hz, hw, he⟩
  have hmem := (vertex_inside (hn c hc) i).mem_tube hz hw
  exact EReal.coe_nonpos.mp (he.trans (h.nonpos (M.lift_mem_fibre (ha c hc) htn hmem)))

variable {l : Ultrafilter ι}

/-- A sequence of near-best points on a fixed vertex has a limiting regular
point, because the other moduli stay exactly equal to `exp (-1)`. -/
theorem goodAt_from_vertex (ht : Tendsto t (l : Filter ι) (𝓝[≠] (0 : ℂ)))
    {c : Chart X} (hc : c ∈ M.atlas) (i : Option (Fin c.p))
    (hp : ∀ᶠ n in (l : Filter ι), SlicePoint (u n ∘ c.lift (t n)) (vertex (c.length (t n)) i)
      (b n - 1 / logLength (t n))) :
    ∃ x ∈ c.patch i, M.GoodAt l t u b x := by
  unfold SlicePoint at hp
  obtain ⟨z, hz⟩ := eventually_pick hp
  let w := fun n => logParam (t n / c.a) (z n)
  let R : ℝ := max (Real.exp (-1)) (1 / 4)
  have hr : R < 1 := max_lt (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num)
  have hr' : 0 ≤ R := (Real.exp_pos _).le.trans (le_max_left _ _)
  have hlen := ht.eventually (c.eventually_length (c.p + 1))
  have hn := ht.eventually self_mem_nhdsWithin
  have hw : ∀ᶠ n in (l : Filter ι), w n ∈ closedBall 0 R := by
    filter_upwards [hz, hlen, hn] with n h hL htn
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      pi_norm_le_iff_of_nonneg hr']
    refine ⟨fun j => ?_, h.2.1.trans (le_max_right _ _)⟩
    unfold w
    rw [norm_logParam (div_ne_zero htn c.a_ne), h.1]
    exact (Real.exp_le_exp.mpr (neg_le_neg (vertex_inside hL.1 i j))).trans (le_max_left _ _)
  obtain ⟨z₀, hz₀, hlim⟩ := (isCompact_closedBall (0 : Ambient c.p c.q) R).ultrafilter_le_nhds
    (l.map w) (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hw)
  have hwlim : Tendsto w (l : Filter ι) (𝓝 z₀) := hlim
  have hw₀ := closedBall_subset_ball hr hz₀
  have hxlim := (c.continuousAt_map hw₀).tendsto.comp hwlim
  have hmem : ∀ᶠ n in (l : Filter ι), c.map (w n) ∈ M.fibre (t n) := by
    filter_upwards [hz, hlen, hn] with n h hL htn
    exact M.lift_mem_fibre hc htn ((vertex_inside hL.1 i).mem_tube h.1 h.2.1)
  have hcenter : M.π (c.map z₀) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq ((M.continuous.tendsto _).comp hxlim)
      (ht.mono_right nhdsWithin_le_nhds) hmem
  have hj (j) (hji : j ≠ i) : z₀.1 j ≠ 0 := by
    have he : ‖z₀.1 j‖ = Real.exp (-1) := by
      apply tendsto_nhds_unique_of_eventuallyEq
        ((show Continuous (fun z : Ambient c.p c.q => ‖z.1 j‖) by fun_prop).tendsto _ |>.comp hwlim)
        tendsto_const_nhds
      filter_upwards [hz, hn] with n h htn
      change ‖(logParam (t n / c.a) (z n)).1 j‖ = _
      rw [norm_logParam (div_ne_zero htn c.a_ne), h.1, Chart.length, depth_vertex, ite_eq_right hji, add_zero]
    exact norm_pos_iff.mp (he.symm ▸ Real.exp_pos _)
  have hi : z₀.1 i = 0 := by
    rw [M.equation c hc _ hw₀] at hcenter
    obtain ⟨j, _, he⟩ := Finset.prod_eq_zero_iff.mp
      ((mul_eq_zero.mp hcenter).resolve_left c.a_ne)
    have hji : j = i := by_contra fun hn => hj j hn he
    exact hji ▸ he
  refine ⟨c.map z₀, ⟨z₀, ⟨hw₀, hi, hj⟩, rfl⟩, fun U hU => ⟨1, ?_⟩⟩
  filter_upwards [hz, hmem, hxlim.eventually hU] with n hn' hfn hun
  exact ⟨c.map (w n), ⟨hfn, hun⟩, hn'.2.2⟩

/-- Near the supremum of the real heights one can use a *single* face.
This assertion does not presuppose attainment or integrability. -/
theorem goodAt_from_heights (ht : Tendsto t (l : Filter ι) (𝓝[≠] (0 : ℂ)))
    (ha : ∀ c ∈ s, c ∈ M.atlas)
    (hne : ∀ᶠ n in (l : Filter ι), (heights s S (t n) (u n)).Nonempty) :
    ∃ c ∈ s, ∃ i, (c.patch i ∩ S).Nonempty ∧ ∃ x ∈ c.patch i,
      M.GoodAt l t u (fun n => sSup (heights s S (t n) (u n))) x := by
  let b n := sSup (heights s S (t n) (u n))
  have hp : ∀ᶠ n in (l : Filter ι), ∃ c ∈ s, ∃ i, (c.patch i ∩ S).Nonempty ∧
      SlicePoint (u n ∘ c.lift (t n)) (vertex (c.length (t n)) i)
        (b n - 1 / logLength (t n)) := by
    filter_upwards [hne, (tendsto_logLength.comp ht).eventually (eventually_gt_atTop 0)]
      with n h hn
    have hpos : 0 < logLength (t n) := hn
    obtain ⟨B, ⟨c, hc, i, hi, z, hz, hw, he⟩, hB⟩ := exists_lt_of_lt_csSup h
      (show b n - 1 / logLength (t n) < b n from sub_lt_self _ (by positivity))
    exact ⟨c, hc, i, hi, z, hz, hw, (EReal.coe_le_coe_iff.mpr hB.le).trans he⟩
  obtain ⟨c, hc, h⟩ := ultra_finset hp
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨c, hc, i, hi.exists.choose_spec.1,
    M.goodAt_from_vertex ht (ha c hc) i (hi.mono fun _ h => h.2)⟩

end Model

end UniformSkoda
