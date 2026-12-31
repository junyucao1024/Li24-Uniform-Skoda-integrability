module

public import UniformSkoda.Coordinates
import Mathlib.Analysis.Complex.Convex

/-!
# Open strata and connectedness

Li, §§2.1 and 2.3. Rather than assume a connected intersection graph,
we deduce connectedness of the special fibre from properness and that
of the nearby fibres. Each local punctured face is connected and lies
in one connected component of the open regular stratum.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X]

namespace Chart
variable (c : Chart X)

/-- Open domain of the chart on the total space. -/
@[expose] def region : Set X := c.map '' ball 0 1

theorem isOpen_region : IsOpen c.region := c.opens _ isOpen_ball Subset.rfl

theorem centre_mem : c.map 0 ∈ c.region := mem_image_of_mem _ (mem_ball_self zero_lt_one)

theorem core_subset_region : c.core ⊆ c.region := image_mono c.coreDomain_subset

theorem continuousAt_map {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    ContinuousAt c.map z :=
  c.continuous.continuousAt (isOpen_ball.mem_nhds hz)

theorem image_mem_nhds {z : Ambient c.p c.q} (hz : z ∈ ball 0 1)
    {V : Set (Ambient c.p c.q)} (h : V ∈ 𝓝 z) : c.map '' V ∈ 𝓝 (c.map z) := by
  obtain ⟨W, hW, ho, hw⟩ := _root_.mem_nhds_iff.mp (inter_mem h (isOpen_ball.mem_nhds hz))
  exact mem_of_superset ((c.opens W ho (hW.trans inter_subset_right)).mem_nhds
    (mem_image_of_mem _ hw)) (image_mono (hW.trans inter_subset_left))

private theorem preconnected_punctured :
    IsPreconnected {w : ℂ | ‖w‖ < 1 ∧ w ≠ 0} := by
  have he : {w : ℂ | ‖w‖ < 1 ∧ w ≠ 0} =
      Complex.exp '' {w : ℂ | w.re < 0} := by
    ext w
    constructor
    · rintro ⟨hw, hn⟩
      exact ⟨Complex.log w, by
        simpa [Complex.log_re] using Real.log_neg (norm_pos_iff.mpr hn) hw,
        Complex.exp_log hn⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by simpa [Complex.norm_exp] using hz, Complex.exp_ne_zero _⟩
  rw [he]
  exact (convex_halfSpace_re_lt 0).isPreconnected.image _
    Complex.continuous_exp.continuousOn

theorem isPreconnected_face (i : Option (Fin c.p)) : IsPreconnected (c.face i) := by
  let V : Option (Fin c.p) → Set ℂ := fun j =>
    if j = i then {0} else {w : ℂ | ‖w‖ < 1 ∧ w ≠ 0}
  have hV : ∀ j, IsPreconnected (V j) := by
    intro j
    unfold V
    split
    · exact isPreconnected_singleton
    · exact preconnected_punctured
  have he : c.face i = (Set.pi univ V) ×ˢ ball 0 1 := by
    ext z
    simp only [face, mem_ofPred_eq, mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
      pi_norm_lt_iff zero_lt_one, mem_prod, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · rintro ⟨⟨h, hw⟩, h0, hne⟩
      refine ⟨fun j => ?_, hw⟩
      by_cases hj : j = i
      · simpa [V, hj] using h0
      · simpa [V, hj] using And.intro (h j) (hne j hj)
    · rintro ⟨h, hw⟩
      have h0 : z.1 i = 0 := by simpa [V] using h i
      have hn (j) (hj : j ≠ i) : ‖z.1 j‖ < 1 ∧ z.1 j ≠ 0 := by
        simpa [V, hj] using h j
      refine ⟨⟨fun j => ?_, hw⟩, h0, fun j hj => (hn j hj).2⟩
      by_cases hj : j = i
      · simp [hj, h0]
      · exact (hn j hj).1
  rw [he]
  exact (isPreconnected_univ_pi hV).prod isPreconnected_ball

theorem isPreconnected_patch (i : Option (Fin c.p)) : IsPreconnected (c.patch i) :=
  (c.isPreconnected_face i).image _ (c.continuous.mono (fun _ hz => hz.1))

/-- Points of a given open face occur arbitrarily close to the centre. -/
theorem patch_meets (i : Option (Fin c.p)) {U : Set X} (hU : U ∈ 𝓝 (c.map 0)) :
    (U ∩ c.patch i).Nonempty := by
  have h0 : (0 : Ambient c.p c.q) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((c.continuousAt_map h0).preimage_mem_nhds hU) (isOpen_ball.mem_nhds h0))
  let z : Ambient c.p c.q := (fun j => if j = i then 0 else ((r/2 : ℝ) : ℂ), 0)
  have hz : z ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hr]
    refine ⟨fun j => ?_, by simpa [z]⟩
    by_cases h : j = i
    · simpa [z, h]
    · simp [z, h, abs_of_pos hr]; linarith
  refine ⟨c.map z, (hs hz).1, z, ⟨(hs hz).2, by simp [z], ?_⟩, rfl⟩
  intro j hj
  simp [z, hj, hr.ne']

theorem patch_nonempty (i : Option (Fin c.p)) : (c.patch i).Nonempty :=
  (c.patch_meets i univ_mem).mono inter_subset_right

end Chart

namespace Model
variable (M : Model X) {c : Chart X}

theorem patch_regular (hc : c ∈ M.atlas) (i : Option (Fin c.p)) : c.patch i ⊆ M.regular := by
  rintro _ ⟨z, ⟨hz, he, hn⟩, rfl⟩
  constructor
  · rw [mem_fibre, M.equation c hc _ hz,
      Finset.prod_eq_zero (Finset.mem_univ i) he, mul_zero]
  · intro h
    obtain ⟨j, k, hjk, hj, hk⟩ := (M.crossing c hc _ hz).mp h
    exact hjk ((by_contra fun hji => hn j hji hj : j = i).trans
      (by_contra fun hki => hn k hki hk : k = i).symm)

theorem regular_in_chart (hc : c ∈ M.atlas) {z : Ambient c.p c.q}
    (hz : z ∈ ball 0 1) (hr : c.map z ∈ M.regular) : ∃ i, z ∈ c.face i := by
  have he := M.mem_fibre.mp hr.1
  rw [M.equation c hc _ hz] at he
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left c.a_ne)
  exact ⟨i, hz, hi, fun j hj h => hr.2 ((M.crossing c hc _ hz).mpr ⟨j, i, hj, h, hi⟩)⟩

theorem regular_meets {U : Set X} (ho : IsOpen U) (h : (M.fibre 0 ∩ U).Nonempty) :
    (M.regular ∩ U).Nonempty := by
  obtain ⟨x, hx, hu⟩ := h
  obtain ⟨d, hd, he⟩ := M.centred x hx
  obtain ⟨y, hy, hy'⟩ := d.patch_meets none (ho.mem_nhds (he ▸ hu))
  exact ⟨y, M.patch_regular hd none hy', hy⟩

/-- At a regular point a centred chart has no independent punctured coordinates. -/
theorem regular_chart {x : X} (hx : x ∈ M.regular) :
    ∃ c ∈ M.atlas, c.map 0 = x ∧ c.p = 0 := by
  obtain ⟨d, hd, rfl⟩ := M.centred x hx.1
  refine ⟨d, hd, rfl, ?_⟩
  by_contra hp
  have hj : 0 < d.p := Nat.pos_of_ne_zero hp
  exact hx.2 ((M.crossing d hd 0 (mem_ball_self zero_lt_one)).mpr
    ⟨none, some ⟨0, hj⟩, by simp, rfl, rfl⟩)

theorem eventually_meets {U : Set X} (ho : IsOpen U) (h : (M.fibre 0 ∩ U).Nonempty) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), (M.fibre t ∩ U).Nonempty := by
  obtain ⟨x, hx, hU⟩ := M.regular_meets ho h
  obtain ⟨d, hd, rfl, hp⟩ := M.regular_chart hx
  let z : ℂ → Ambient d.p d.q := fun t => (fun _ => t / d.a, 0)
  have he : z 0 = 0 := by ext <;> simp [z]
  have hz : Continuous z := by unfold z; fun_prop
  have hn : Tendsto z (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    he ▸ hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : (0 : Ambient d.p d.q) ∈ ball 0 1 := mem_ball_self zero_lt_one
  filter_upwards [hn.eventually (isOpen_ball.mem_nhds h0),
    hn.eventually ((d.continuousAt_map h0).preimage_mem_nhds (ho.mem_nhds hU))] with t ht ht'
  refine ⟨d.map (z t), ?_, ht'⟩
  rw [mem_fibre, M.equation d hd _ ht, Fintype.prod_option]
  simp [z, hp, mul_div_cancel₀ _ d.a_ne]

/-- Connectedness at zero follows from properness, connected smooth fibres,
and the local product equation. -/
theorem central_preconnected [T2Space X] : IsPreconnected (M.fibre 0) := by
  apply isPreconnected_closed_iff.mpr
  intro A B ha hb hcov hA hB
  by_contra he
  have hd : Disjoint (M.fibre 0 ∩ A) (M.fibre 0 ∩ B) :=
    Set.disjoint_left.mpr fun x hx hy => he ⟨x, hx.1, hx.2, hy.2⟩
  obtain ⟨U, V, hu, hv, hU, hV, hdis⟩ := SeparatedNhds.of_isCompact_isCompact
    (M.isCompact_central.inter_right ha) (M.isCompact_central.inter_right hb) hd
  have hsub : M.fibre 0 ⊆ U ∪ V := by
    intro x hx
    exact (hcov hx).imp (fun h => hU ⟨hx, h⟩) (fun h => hV ⟨hx, h⟩)
  obtain ⟨x, hx, hxA⟩ := hA
  obtain ⟨y, hy, hyB⟩ := hB
  have h1 := M.eventually_meets hu ⟨x, hx, hU ⟨hx, hxA⟩⟩
  have h2 := M.eventually_meets hv ⟨y, hy, hV ⟨hy, hyB⟩⟩
  have h3 := (M.eventually_subset_of_central (hu.union hv) hsub).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t, hconn, h1', h2', h3'⟩ := (M.connected.and (h1.and (h2.and h3))).exists
  obtain ⟨_, _, hx, hy⟩ := hconn U V hu hv h3' h1' h2'
  exact Set.disjoint_left.mp hdis hx hy

/-- A property of adapted charts that passes across regular overlaps
propagates throughout the atlas. This is the connected-graph step in
Proposition 2.4. -/
theorem all_charts_of_overlap [T2Space X] {P : Chart X → Prop}
    {s : Finset (Chart X)} (ha : ∀ c ∈ s, c ∈ M.atlas)
    (hcover : M.fibre 0 ⊆ ⋃ c ∈ s, c.small)
    (hs : ∃ c ∈ s, P c)
    (hedge : ∀ c ∈ s, ∀ d ∈ s,
      (M.regular ∩ (c.region ∩ d.region)).Nonempty → P c → P d) :
    ∀ c ∈ s, P c := by
  classical
  let V (b : Prop) := ⋃ c : Chart X, ⋃ (_ : c ∈ s), ⋃ (_ : P c ↔ b), c.region
  have ho (b : Prop) : IsOpen (V b) := isOpen_iUnion fun c =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => c.isOpen_region
  have hin {d : Chart X} (hd : d ∈ s) {b : Prop} (h : P d ↔ b) : d.region ⊆ V b :=
    fun _ hx => mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨hd, mem_iUnion.mpr ⟨h, hx⟩⟩⟩
  have hcov : M.fibre 0 ⊆ V True ∪ V False := by
    intro x hx
    obtain ⟨d, hd, hx'⟩ := mem_iUnion₂.mp (hcover hx)
    have hreg := d.core_subset_region (d.small_subset_core hx')
    by_cases h : P d
    · exact Or.inl (hin hd (iff_true_intro h) hreg)
    · exact Or.inr (hin hd (iff_false_intro h) hreg)
  have hcen (d : Chart X) (hd : d ∈ M.atlas) : d.map 0 ∈ M.fibre 0 := by
    rw [mem_fibre, M.equation d hd _ (mem_ball_self zero_lt_one),
      Finset.prod_eq_zero (Finset.mem_univ none) (by rfl), mul_zero]
  obtain ⟨d, hd, hg⟩ := hs
  intro e he
  by_contra hbad
  obtain ⟨x, hx, hu, hv⟩ := M.central_preconnected _ _ (ho True) (ho False) hcov
    ⟨_, hcen d (ha d hd), hin hd (iff_true_intro hg) d.centre_mem⟩
    ⟨_, hcen e (ha e he), hin he (iff_false_intro hbad) e.centre_mem⟩
  simp only [V, mem_iUnion, iff_true, iff_false, exists_prop] at hu hv
  obtain ⟨u, hu, hgu, hxu⟩ := hu
  obtain ⟨v, hv, hgv, hxv⟩ := hv
  exact hgv (hedge u hu v hv (M.regular_meets (u.isOpen_region.inter v.isOpen_region)
    ⟨x, hx, hxu, hxv⟩) hgu)

end Model

end UniformSkoda
