module

public import UniformSkoda.Snc.Coordinates

/-!
# From a labelled SNC family to the unit atlas of §2

Li §2, Theorem 2.9. Shrink the normalized local biholomorphism into
any prescribed neighbourhood of the centre. A fixed local potential
then extends continuously over the closed polydisc. The atlas consists
of all such charts. Its crossing locus is the union of the pairwise
intersections of the given global components.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- There are normalized adapted polydiscs centred at any point of
the central fibre and contained in an arbitrary prescribed neighbourhood.
Their coordinate maps are defined on a neighbourhood of the closed ball. -/
theorem exists_polydisc {x : X} (hx : S.π x = 0) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ P : S.Polydisc, P.map 0 = x ∧ MapsTo P.map (closedBall 0 1) W := by
  obtain ⟨p, q, hd, f, hf, hf0, l, v, hv, hn, hnear⟩ := (S.simple x hx).recenter hx
  obtain ⟨g, hg, hg0, hgA, hgB, hge⟩ := absorb_unit (π := S.π ∘ f) hv hn
    (hnear.mono fun _ hz => hz.2.2.1)
  let H := g.trans f
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hgA.continuousAt.tendsto
  have h0 : 0 ∈ H.source := ⟨hg, show g 0 ∈ f.source by rwa [hg0]⟩
  have h0x : H 0 = x := by change f (g 0) = x; rwa [hg0]
  have hw : H ⁻¹' W ∈ 𝓝 0 := (H.continuousAt h0).preimage_mem_nhds (by rwa [h0x])
  have hgood : ∀ᶠ z in 𝓝 (0 : Ambient p q),
      z ∈ H.source ∧ H z ∈ W ∧ ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω H z ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω H.symm (H z) ∧
      S.π (H z) = ∏ i, z.1 i ∧
      ∀ i, H z ∈ S.component i ↔ ∃ j, l j = i ∧ z.1 j = 0 := by
    filter_upwards [H.open_source.mem_nhds h0, hw, hgA.eventually_analyticAt,
      ht.eventually hgB.eventually_analyticAt, ht.eventually hnear, hge]
      with z hz hzw hA hB h hfz
    refine ⟨hz, hzw, h.1.comp z hA.contDiffAt.contMDiffAt, ?_, hfz.1, ?_⟩
    · exact hB.contDiffAt.contMDiffAt.comp_of_eq h.2.1 (f.left_inv hz.2)
    · intro i
      exact (h.2.2.2 i).trans (exists_congr fun j => and_congr_right fun _ => hfz.2 j)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hgood
  have hr0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let L : Ambient p q ≃L[ℂ] Ambient p q :=
    (LinearEquiv.smulOfUnit (Units.mk0 (r : ℂ) hr0)).toContinuousLinearEquiv
  have hL : MapsTo L (closedBall 0 1) (closedBall 0 r) := by
    intro z hz
    change (r : ℂ) • z ∈ closedBall (0 : Ambient p q) r
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr.le).trans_eq (mul_one r)
  let F := L.toHomeomorph.toOpenPartialHomeomorph.trans H
  refine ⟨⟨p, q, hd, F, ?_, ?_, ?_, ∏ _ : Option (Fin p), (r : ℂ), ?_, ?_, l, ?_⟩, ?_, ?_⟩
  · exact fun _ hz => ⟨trivial, (hr' (hL hz)).1⟩
  · exact fun z hz =>
      (hr' (hL hz)).2.2.1.comp z L.contDiff.contDiffAt.contMDiffAt
  · exact fun z hz => L.symm.contDiff.contDiffAt.contMDiffAt.comp
      (H (L z)) (hr' (hL hz)).2.2.2.1
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => hr0
  · intro z hz
    change S.π (H (L z)) = _
    rw [(hr' (hL hz)).2.2.2.2.1, ← Finset.prod_mul_distrib]
    rfl
  · intro z hz i
    refine ((hr' (hL hz)).2.2.2.2.2 i).trans ?_
    apply exists_congr
    intro j
    refine and_congr_right fun _ => ?_
    change (r : ℂ) * z.1 j = 0 ↔ z.1 j = 0
    rw [mul_eq_zero, or_iff_right hr0]
  · change H (L 0) = x
    rwa [map_zero]
  · exact fun _ hz => (hr' (hL hz)).2.1

/-- All adapted unit charts to which a given local potential restricts,
with the potential pulled back unchanged. -/
@[expose] def atlas : Set (Chart X) :=
  {c | ∃ (P : S.Polydisc) (V : Frame X), V ∈ S.frames ∧
    ∃ hm : MapsTo P.map (closedBall 0 1) V.domain, c = P.toChart V hm}

/-- The original total space equipped with the analytic data used in
the proof of §2. This construction leaves the map to the base unchanged. -/
@[expose] def model : Model X where
  π := S.π
  continuous := S.continuous
  proper := S.proper
  connected := S.connected
  crossings := S.crossings
  atlas := S.atlas
  centred x hx := by
    obtain ⟨V, hV, hxV⟩ := S.covered x hx
    obtain ⟨P, hP, hm⟩ := S.exists_polydisc hx (V.isOpen.mem_nhds hxV)
    exact ⟨P.toChart V hm, ⟨P, V, hV, hm, rfl⟩, hP⟩
  equation := by
    rintro _ ⟨P, V, _, hm, rfl⟩ z hz
    exact P.equation _ (ball_subset_closedBall hz)
  crossing := by
    rintro _ ⟨P, V, _, hm, rfl⟩ z hz
    exact P.crossing (ball_subset_closedBall hz)

theorem Polydisc.mem_atlas {S : Family E X I d} (P : S.Polydisc) {V : Frame X}
    (hV : V ∈ S.frames) (hm : MapsTo P.map (closedBall 0 1) V.domain) :
    P.toChart V hm ∈ S.model.atlas :=
  ⟨P, V, hV, hm, rfl⟩

variable [Nonempty I]

theorem exists_label (c : Chart X) :
    ∃ l : Option (Fin c.p) → I, c ∈ S.model.atlas → Function.Injective l ∧
      ∀ z ∈ ball 0 1, ∀ i, c.map z ∈ S.component i ↔ ∃ j, l j = i ∧ z.1 j = 0 := by
  by_cases h : c ∈ S.model.atlas
  · obtain ⟨P, V, _, hm, rfl⟩ := h
    exact ⟨P.label, fun _ => ⟨P.label.injective, fun z hz => P.branches z (ball_subset_closedBall hz)⟩⟩
  exact ⟨fun _ => Classical.arbitrary I, fun hc => (h hc).elim⟩

/-- The component structure is the one specified by the original
divisor. The arbitrary labels of charts outside the atlas are unused. -/
@[expose] def components : S.model.Components I where
  E := S.component
  nonempty := S.nonempty
  vertical := S.vertical
  label c := (S.exists_label c).choose
  inj c hc := ((S.exists_label c).choose_spec hc).1
  exact_chart c hc := ((S.exists_label c).choose_spec hc).2

/-- Intersection dimensions are computed from the same subsets of the
original central fibre before and after normalization of coordinates. -/
theorem exponent_eq [Fintype I] (a : I → ℝ) : S.components.exponent a = S.exponent a := rfl

/-- Labels of a polydisc can be read off at points on just one
coordinate hyperplane, so they do not depend on the atlas presentation. -/
theorem Polydisc.label_eq {S : Family E X I d} (P : S.Polydisc) {V : Frame X}
    (hV : V ∈ S.frames) (hm : MapsTo P.map (closedBall 0 1) V.domain) :
    S.components.label (P.toChart V hm) = P.label := by
  funext j
  change Option (Fin P.p) at j
  let z : Ambient P.p P.q := (fun k => if k = j then 0 else (1/2 : ℂ), 0)
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one]
    refine ⟨fun k => ?_, by simp [z]⟩
    dsimp only [z]
    split <;> norm_num
  have hj : P.map z ∈ S.component (P.label j) :=
    (P.branches z (ball_subset_closedBall hz) _).mpr ⟨j, rfl, by simp [z]⟩
  obtain ⟨k, hk, hk0⟩ :=
    (S.components.exact_chart _ (P.mem_atlas hV hm) z hz (P.label j)).mp hj
  change Option (Fin P.p) at k
  have hkj : k = j := by
    by_contra hne
    change (if k = j then (0 : ℂ) else 1/2) = 0 at hk0
    norm_num [hne] at hk0
  exact hkj ▸ hk

end UniformSkoda.Snc.Family
