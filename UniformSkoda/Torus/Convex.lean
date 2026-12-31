module

public import UniformSkoda.Torus.Average
public import Mathlib.Analysis.Convex.Function

/-!
# Logarithmic convexity of the torus average, Li, Lemma 2.2

On an arbitrary open set the whole phase orbit and the transverse
polydisc must lie in the domain over every point of the segment.
A bound on this set suffices, even on the full open transverse unit
polydisc. For an interior polydisc it follows from compactness, so no
bound or regularity beyond plurisubharmonicity needs to be assumed.
-/

public section
noncomputable section

open Set Filter Metric Topology MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda.Torus

variable {p q : ℕ} {u : LogSpace p q → EReal} {U : Set (LogSpace p q)}
    {x y : Fin p → ℝ} {M r t : ℝ}

private theorem chord_of_deficit {a b c : ℝ≥0∞} (M : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ENNReal.ofReal (1 - t) * a + ENNReal.ofReal t * b ≤ c) :
    (M : EReal) - c ≤ ((1 - t : ℝ) : EReal) * ((M : EReal) - a) +
      (t : EReal) * ((M : EReal) - b) := by
  have he {s : ℝ} (hs : 0 ≤ s) (z : ℝ≥0∞) :
      ((ENNReal.ofReal s * z : ℝ≥0∞) : EReal) = (s : EReal) * (z : EReal) := by
    rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hs]
  have ht' := sub_nonneg.mpr ht.2
  refine (EReal.sub_le_sub (le_refl (M : EReal))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)).trans_eq ?_
  rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht') (EReal.coe_ne_top _),
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht.1) (EReal.coe_ne_top _),
    ← he ht' a, ← he ht.1 b, ← EReal.add_sub_add_comm
      (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ennreal_ne_bot _)),
    EReal.coe_ennreal_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← add_mul, sub_add_cancel, one_mul]

/-- Chord form of Lemma 2.2 on a segment of complete slices. Only the
points being integrated have to satisfy the upper bound. -/
theorem average_chord_of_bound (hr : 0 < r) (hU : IsOpen U) (hu : PlurisubharmonicOn u U)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball 0 r, ∀ a, point (mix x y s) w a ∈ U)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball 0 r, ∀ a,
      u (point (mix x y s) w a) ≤ (M : EReal))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    average u r (mix x y t) ≤ ((1 - t : ℝ) : EReal) * average u r x +
      (t : EReal) * average u r y := by
  have h0 : ∀ w ∈ ball 0 r, ∀ a, u (point x w a) ≤ (M : EReal) := by
    simpa only [mix_zero] using hm 0 (left_mem_Icc.mpr zero_le_one)
  have h1 : ∀ w ∈ ball 0 r, ∀ a, u (point y w a) ≤ (M : EReal) := by
    simpa only [mix_one] using hm 1 (right_mem_Icc.mpr zero_le_one)
  rw [average_eq hr (hm t ht), average_eq hr h0, average_eq hr h1]
  exact chord_of_deficit M ht (meanDeficit_chord hU hu hs hm ht)

/-- A compact cylinder over a log segment admits one common finite
upper bound, even if it is contained in the polar set. -/
theorem exists_segment_bound (hr : 0 < r) (hu : PlurisubharmonicOn u U)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall 0 r, ∀ a, point (mix x y s) w a ∈ U) :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall 0 r, ∀ a,
      u (point (mix x y s) w a) ≤ (M : EReal) := by
  let S := Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : Fin q → ℂ) r ×ˢ (univ : Set (Phase p)))
  let f := fun z : ℝ × (Fin q → ℂ) × Phase p => point (mix x y z.1) z.2.1 z.2.2
  have hc : Continuous f := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (by fun_prop)
    have hg : Continuous (fun a : Phase p => ((a i).toCircle : ℂ)) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))
    exact (show Continuous (fun z : ℝ × (Fin q → ℂ) × Phase p =>
      Complex.exp (mix x y z.1 i)) by unfold mix; fun_prop).mul
      (hg.comp (continuous_snd.comp continuous_snd))
  have hk : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_univ)
  have hn : S.Nonempty :=
    ⟨(0, 0, 0), left_mem_Icc.mpr zero_le_one, mem_closedBall_self hr.le, trivial⟩
  have hi : f '' S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hs z.1 hz.1 z.2.1 hz.2.1 z.2.2
  obtain ⟨z, hz, hmax⟩ :=
    (hu.upperSemicontinuousOn.mono hi).exists_isMaxOn (hn.image f) (hk.image hc)
  refine ⟨(u z).toReal, fun s hs' w hw a => ?_⟩
  exact le_trans (hmax (mem_image_of_mem f (show (s, w, a) ∈ S from ⟨hs', hw, trivial⟩)))
    (EReal.le_coe_toReal (hu z (hi hz)).ne_top)

/-- Chord form without a boundedness assumption when the complete
orbits over the closed transverse polydisc are in the domain. -/
theorem average_chord (hr : 0 < r) (hU : IsOpen U) (hu : PlurisubharmonicOn u U)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall 0 r, ∀ a, point (mix x y s) w a ∈ U)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    average u r (mix x y t) ≤ ((1 - t : ℝ) : EReal) * average u r x +
      (t : EReal) * average u r y := by
  obtain ⟨M, hm⟩ := exists_segment_bound hr hu hs
  exact average_chord_of_bound hr hU hu
    (fun s hs' w hw => hs s hs' w (ball_subset_closedBall hw))
    (fun s hs' w hw => hm s hs' w (ball_subset_closedBall hw)) ht

/-- Real scalars in the convexity inequality act by extended-real
multiplication. This includes `0 • ⊥ = 0` at either endpoint. -/
scoped instance realSMulEReal : SMul ℝ EReal := ⟨fun a b => (a : EReal) * b⟩

variable {D : Set (Fin p → ℝ)}

private theorem convex_of_chord (hD : Convex ℝ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ Icc (0 : ℝ) 1,
      average u r (mix x y t) ≤ ((1 - t : ℝ) : EReal) * average u r x +
        (t : EReal) * average u r y) : ConvexOn ℝ D (average u r) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := h x hx y hy b ⟨hb, by linarith⟩
  rw [mix, show 1 - b = a by linarith] at hc
  exact hc

/-- Li, Lemma 2.2 on an open polydisc with a common upper bound. -/
theorem lemma_2_2_of_bound (hr : 0 < r) (hU : IsOpen U) (hu : PlurisubharmonicOn u U)
    (hD : Convex ℝ D) (hs : ∀ x ∈ D, ∀ w ∈ ball 0 r, ∀ a, point x w a ∈ U)
    (hm : ∀ x ∈ D, ∀ w ∈ ball 0 r, ∀ a, u (point x w a) ≤ (M : EReal)) :
    ConvexOn ℝ D (average u r) := by
  apply convex_of_chord hD
  intro x hx y hy t ht
  have h (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : mix x y s ∈ D :=
    hD hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  exact average_chord_of_bound hr hU hu (fun s h' => hs _ (h s h'))
    (fun s h' => hm _ (h s h')) ht

/-- Li, Lemma 2.2 on a convex set in the real logarithms, with full
angular orbits and an interior transverse polydisc of fixed radius. -/
theorem lemma_2_2 (hr : 0 < r) (hU : IsOpen U) (hu : PlurisubharmonicOn u U)
    (hD : Convex ℝ D) (hs : ∀ x ∈ D, ∀ w ∈ closedBall 0 r, ∀ a, point x w a ∈ U) :
    ConvexOn ℝ D (average u r) := by
  apply convex_of_chord hD
  intro x hx y hy t ht
  exact average_chord hr hU hu (fun s h => hs _ (hD hx hy
    (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 s))) ht

section Annulus

/-- The domain in Li, Lemma 2.2 with all angular orbits included. -/
@[expose] def annulus (p q : ℕ) (Λ : ℝ) : Set (LogSpace p q) :=
  {z | (∀ i, ‖z.1 i‖ ∈ Ioo 1 Λ) ∧ z.2 ∈ ball 0 1}

theorem isOpen_annulus (p q : ℕ) (Λ : ℝ) : IsOpen (annulus p q Λ) := by
  have ho : IsOpen {z : LogSpace p q | ∀ i, ‖z.1 i‖ ∈ Ioo 1 Λ} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
      ((continuous_apply i).comp continuous_fst).norm
  exact ho.inter (isOpen_ball.preimage continuous_snd)

private theorem point_mem_annulus {Λ : ℝ} (hΛ : 1 < Λ)
    (hx : x ∈ univ.pi fun _ => Ioo 0 (Real.log Λ)) {w : Fin q → ℂ} (hw : w ∈ ball 0 1)
    (a : Phase p) : point x w a ∈ annulus p q Λ := by
  refine ⟨fun i => ?_, hw⟩
  rw [norm_point]
  have h := hx i (mem_univ i)
  exact ⟨Real.one_lt_exp_iff.mpr h.1, (Real.exp_lt_exp.mpr h.2).trans_eq
    (Real.exp_log (zero_lt_one.trans hΛ))⟩

/-- On the full product of annuli the transverse radius can be any
fixed positive number strictly less than one. -/
theorem lemma_2_2_annulus {Λ : ℝ} (hΛ : 1 < Λ) (hr : 0 < r) (hr' : r < 1)
    (hu : PlurisubharmonicOn u (annulus p q Λ)) :
    ConvexOn ℝ (univ.pi fun _ => Ioo 0 (Real.log Λ)) (average u r) :=
  lemma_2_2 hr (isOpen_annulus _ _ _) hu (convex_pi fun _ _ => convex_Ioo _ _)
    (fun _ hx _ hw => point_mem_annulus hΛ hx (closedBall_subset_ball hr' hw))

/-- The formula of Lemma 2.2 with the entire unit transverse polydisc
for a bounded-above PSH potential. -/
theorem lemma_2_2_unit {Λ : ℝ} (hΛ : 1 < Λ) (hu : PlurisubharmonicOn u (annulus p q Λ))
    (hm : ∀ z ∈ annulus p q Λ, u z ≤ (M : EReal)) :
    ConvexOn ℝ (univ.pi fun _ => Ioo 0 (Real.log Λ)) (average u 1) :=
  lemma_2_2_of_bound zero_lt_one (isOpen_annulus _ _ _) hu (convex_pi fun _ _ => convex_Ioo _ _)
    (fun _ hx _ hw => point_mem_annulus hΛ hx hw)
    (fun _ hx _ hw a => hm _ (point_mem_annulus hΛ hx hw a))

end Annulus

end UniformSkoda.Torus
