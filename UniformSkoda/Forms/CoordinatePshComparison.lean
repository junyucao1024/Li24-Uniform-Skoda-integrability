module

public import UniformSkoda.Forms.CoordinatePshContact

/-!
# Harmonic comparison on the image of a holomorphic disc

Li §2, Theorem 2.9. A strict violation of the comparison principle at
the centre would give a maximum in a thin compact neighbourhood of the
graph, after adding a small positive quadratic term on the disc and a
large negative quadratic term transversely. The affine tangent test
excludes this maximum. The boundary data and the PSH function can
include negative-infinite values throughout the construction.
-/

public section
noncomputable section

open Set Filter Topology Metric PshLines InnerProductSpace

namespace UniformSkoda.DiscComparison

variable {E : Type*} [NormedAddCommGroup E]

private theorem compact_tube {K : Set ℂ} (hk : IsCompact K) {Z : Set (ℂ × E)}
    (h : ∀ z ∈ K, Z ∈ 𝓝 (z, (0 : E))) :
    ∃ r : ℝ, 0 < r ∧ K ×ˢ closedBall 0 r ⊆ Z := by
  have hi : K ×ˢ ({0} : Set E) ⊆ interior Z := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    change y = 0 at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨_, V, _, hV, hK, h0, hsub⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_interior hi
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0 (mem_singleton _)))
  exact ⟨r, hr, (Set.prod_mono hK hrV).trans (hsub.trans interior_subset)⟩

/-- A function with a larger value at the centre than on the circle
attains a finite local maximum after penalization in the second variable. -/
private theorem exists_penalty_max [ProperSpace E] {D : Set (ℂ × E)} (hD : IsOpen D)
    {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ closedBall c r, (z, (0 : E)) ∈ D)
    {g : ℂ × E → EReal} (hg : UpperSemicontinuousOn g D) (ht : ∀ p ∈ D, g p ≠ ⊤)
    (hc : (B : EReal) < g (c, 0)) (hs : ∀ z ∈ sphere c r, g (z, 0) < (B : EReal)) :
    ∃ (M : ℝ) (p : ℂ × E) (C : ℝ), 0 < M ∧ p ∈ D ∧
      g p + ((-M * ‖p.2‖ ^ 2 : ℝ) : EReal) = C ∧
      ∀ᶠ y in 𝓝 p, g y + ((-M * ‖y.2‖ ^ 2 : ℝ) : EReal) ≤ C := by
  obtain ⟨R, hR, hRD⟩ := compact_tube (isCompact_closedBall c r)
    (fun z hz => hD.mem_nhds (hsub z hz))
  obtain ⟨T, hT, hTs⟩ := compact_tube (isCompact_sphere c r)
    (Z := {p | g p < (B : EReal)}) (by
      intro z hz
      have hd := hsub z (sphere_subset_closedBall hz)
      have h := hg (z, 0) hd _ (hs z hz)
      rwa [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hd)] at h)
  let ρ := min R T
  have hρ : 0 < ρ := lt_min hR hT
  let K : Set (ℂ × E) := closedBall c r ×ˢ closedBall 0 ρ
  have hK : IsCompact K := (isCompact_closedBall c r).prod (isCompact_closedBall _ _)
  have hKD : K ⊆ D :=
    (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (min_le_left R T))).trans hRD
  have h0 : (c, (0 : E)) ∈ K := ⟨mem_closedBall_self hr.le, mem_closedBall_self hρ.le⟩
  obtain ⟨q, hq, hqmax⟩ := (hg.mono hKD).exists_isMaxOn ⟨_, h0⟩ hK
  obtain ⟨b, hb, _⟩ := EReal.exists_rat_btwn_of_lt (lt_top_iff_ne_top.mpr (ht q (hKD hq)))
  let M := (|(b : ℝ) - B| + 1) / ρ ^ 2
  have hM : 0 < M := by unfold M; positivity
  have hMb : (b : ℝ) + -M * ρ ^ 2 ≤ B := by
    rw [neg_mul, show M * ρ ^ 2 = |(b : ℝ) - B| + 1 by
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
    linarith [le_abs_self ((b : ℝ) - B)]
  let F (p : ℂ × E) := g p + ((-M * ‖p.2‖ ^ 2 : ℝ) : EReal)
  have hF : UpperSemicontinuousOn F K :=
    upperSemicontinuousOn_add_coe (hg.mono hKD) (by fun_prop)
  obtain ⟨p, hp, hmax⟩ := hF.exists_isMaxOn ⟨_, h0⟩ hK
  have hBp : (B : EReal) < F p :=
    lt_of_lt_of_le (by simpa [F] using hc : (B : EReal) < F (c, 0)) (hmax h0)
  have hp₁ : p.1 ∈ ball c r := by
    refine mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hp.1) ?_)
    intro he
    have hs' : g p < (B : EReal) :=
      hTs ⟨mem_sphere.mpr he, closedBall_subset_closedBall (min_le_right R T) hp.2⟩
    have hpen : ((-M * ‖p.2‖ ^ 2 : ℝ) : EReal) ≤ 0 :=
      EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le) (sq_nonneg _))
    exact hBp.not_ge ((add_le_of_nonpos_right hpen).trans hs'.le)
  have hp₂ : p.2 ∈ ball 0 ρ := by
    refine mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hp.2) ?_)
    intro he
    rw [dist_zero_right] at he
    apply hBp.not_ge
    unfold F
    rw [he]
    refine (add_le_add_left ((hqmax hp).trans hb.le) _).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hMb
  have hne : F p ≠ ⊤ := EReal.add_ne_top (ht p (hKD hp)) (EReal.coe_ne_top _)
  have he : F p = ((F p).toReal : EReal) :=
    (EReal.coe_toReal hne ((EReal.bot_lt_coe _).trans hBp).ne').symm
  refine ⟨M, p, (F p).toReal, hM, hKD hp, he, ?_⟩
  filter_upwards [(isOpen_ball.prod isOpen_ball).eventually_mem
    (show p ∈ ball c r ×ˢ ball 0 ρ from ⟨hp₁, hp₂⟩)] with y hy
  exact (hmax ⟨ball_subset_closedBall hy.1, ball_subset_closedBall hy.2⟩).trans_eq he

variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Comparison with harmonic functions on a closed disc after composing
a PSH function with a holomorphic curve. -/
theorem le_harmonic_center {U : Set E} (hU : IsOpen U) {u : E → EReal}
    (hu : PlurisubharmonicOn u U) {V : Set ℂ} (hV : IsOpen V)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f V) (hm : MapsTo f V U)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall c r ⊆ V)
    {h : ℂ → ℝ} (hh : HarmonicOnNhd h V)
    (hs : ∀ z ∈ sphere c r, u (f z) ≤ (h z : EReal)) : u (f c) ≤ (h c : EReal) := by
  by_contra! hbad
  have hpos : (0 : EReal) < u (f c) - h c :=
    (EReal.lt_sub_iff_add_lt (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mpr (by simpa using hbad)
  obtain ⟨b, hb, hbc⟩ := EReal.exists_rat_btwn_of_lt hpos
  let B : ℝ := b
  have hB : 0 < B := EReal.coe_pos.mp hb
  let δ := B / (2 * r ^ 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδB : δ * r ^ 2 < B := by
    rw [show δ * r ^ 2 = B / 2 by unfold δ; field_simp]
    linarith
  let G : ℂ × E → E := fun p => f p.1 + p.2
  let W := (Prod.fst ⁻¹' V) ∩ (G ⁻¹' U)
  have hG : ContinuousOn G (Prod.fst ⁻¹' V) :=
    (hf.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz)).add
      continuous_snd.continuousOn
  have hW : IsOpen W := hG.isOpen_inter_preimage (hV.preimage continuous_fst) hU
  have hw : ∀ z ∈ closedBall c r, (z, (0 : E)) ∈ W := by
    intro z hz
    exact ⟨hD hz, show f z + 0 ∈ U by rw [add_zero]; exact hm (hD hz)⟩
  let g : ℂ × E → EReal := fun p => u (G p) + ((δ * ‖p.1 - c‖ ^ 2 - h p.1 : ℝ) : EReal)
  have hg : UpperSemicontinuousOn g W :=
    upperSemicontinuousOn_add_coe
      (hu.upperSemicontinuousOn.comp (hG.mono inter_subset_left) (fun _ hp => hp.2))
      ((show ContinuousOn (fun p : ℂ × E => δ * ‖p.1 - c‖ ^ 2) W by fun_prop).sub
        (hh.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)))
  have ht : ∀ p ∈ W, g p ≠ ⊤ :=
    fun p hp => EReal.add_ne_top (hu (G p) hp.2).ne_top (EReal.coe_ne_top _)
  have hgc : (B : EReal) < g (c, 0) := by simpa [g, G, sub_eq_add_neg] using hbc
  have hgs : ∀ z ∈ sphere c r, g (z, 0) < (B : EReal) := by
    intro z hz
    have hz' : ‖z - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
    simp only [g, G, add_zero, hz']
    refine lt_of_le_of_lt (add_le_add_left (hs z hz) _) ?_
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  let := FiniteDimensional.proper ℂ E
  obtain ⟨M, ⟨a, y⟩, C, hM, ha, he, hm'⟩ := exists_penalty_max hW hr hw hg ht hgc hgs
  have hid (p : ℂ × E) : graphValue u f h c δ M p =
      g p + ((-M * ‖p.2‖ ^ 2 : ℝ) : EReal) := by
    rw [graphValue, neg_mul, sub_eq_add_neg _ (M * _), EReal.coe_add, ← add_assoc]
  exact graph_no_local_max (hu _ ha.2) (hf.analyticAt (hV.mem_nhds ha.1)) (hh a ha.1) hδ hM
    ((hid _).trans he) (hm'.mono fun p hp => (hid p).trans_le hp)

end UniformSkoda.DiscComparison
