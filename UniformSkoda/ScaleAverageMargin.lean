module

public import UniformSkoda.Uniform
import UniformSkoda.Local

/-!
# Logarithmic scales up to an arbitrary fixed chart margin

Li, §§2.4–2.6. The local pieces in (4) may be restricted to arbitrary
relatively compact parts of an adapted chart. To control a scale close
to a face of the logarithmic tube, select a coordinate of large depth.
Translate so that the other depths are bounded above and below on the
scale. The selected coordinate absorbs the whole displacement. This
gives a finite list of compact sets in connected domains on which the
slice estimate and Proposition 2.7 apply. The margin and the width are
fixed before the parameter, potential and scale.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {T W ε ρ : ℝ}

/-- A principal logarithmic region of bounded width about a scale,
with all coordinates a fixed positive distance from the chart faces. -/
@[expose] def marginScale (q : ℕ) (T ε ρ W : ℝ) (r : Fin p → ℝ) : Set (LogSpace p q) :=
  {z | (∀ j, ε ≤ depth T (radial z) j ∧ |depth T (radial z) j - depth T r j| ≤ W) ∧
    (∀ j, |(z.1 j).im| ≤ Real.pi) ∧ ‖z.2‖ ≤ ρ}

namespace Margin

/-- The common compact set for one choice of the deep coordinate.
The remaining depths range in a fixed interval. -/
@[expose] def K (q : ℕ) (ε ρ B : ℝ) (i : Option (Fin p)) : Set (LogSpace p q) :=
  {z | (∀ j, j ≠ i → depth 0 (radial z) j ∈ Icc (min ε 1) B) ∧
    (∀ j, |(z.1 j).im| ≤ Real.pi) ∧ ‖z.2‖ ≤ max ρ (1 / 4)}

private def Ω (q : ℕ) (B : ℝ) (i : Option (Fin p)) : Set (LogSpace p q) :=
  {z | (∀ j, j ≠ i → depth 0 (radial z) j ∈ Ioo 0 (B + 1)) ∧ ‖z.2‖ < 1}

private theorem continuous_depth (T : ℝ) (j : Option (Fin p)) :
    Continuous (fun z : LogSpace p q => depth T (radial z) j) := by
  cases j <;> simp only [depth_none, depth_some, radial] <;> fun_prop

private theorem isOpen_Ω (q : ℕ) (B : ℝ) (i : Option (Fin p)) : IsOpen (Ω q B i) := by
  rw [Ω, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun j => ?_).inter (isOpen_lt (by fun_prop) continuous_const)
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_Ioo.preimage (continuous_depth _ _)

private theorem convex_Ω (q : ℕ) (B : ℝ) (i : Option (Fin p)) : Convex ℝ (Ω q B i) := by
  intro z hz w hw a b ha hb hab
  constructor
  · intro j hj
    have hrad : radial (a • z + b • w) = mix b (radial z) (radial w) := by
      funext k
      simp only [mix, radial, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        Complex.add_re, Complex.smul_re, smul_eq_mul, show 1 - b = a by linarith]
    rw [hrad, depth_mix, show 1 - b = a by linarith]
    exact convex_Ioo (0 : ℝ) (B + 1) (hz.1 j hj) (hw.1 j hj) ha hb hab
  · have h := convex_ball (0 : Fin q → ℂ) 1
      (x := z.2) (by simpa only [mem_ball, dist_zero_right] using hz.2)
      (y := w.2) (by simpa only [mem_ball, dist_zero_right] using hw.2) ha hb hab
    simpa only [mem_ball, dist_zero_right, Prod.snd_add, Prod.smul_snd] using h

private theorem sub_Ω (q : ℕ) {B : ℝ} (i : Option (Fin p)) (hε : 0 < ε) (hρ : ρ < 1) :
    K q ε ρ B i ⊆ Ω q B i := by
  intro z hz
  exact ⟨fun j hj => ⟨(lt_min hε zero_lt_one).trans_le (hz.1 j hj).1,
    (hz.1 j hj).2.trans_lt (lt_add_one B)⟩, hz.2.2.trans_lt (max_lt hρ (by norm_num))⟩

private theorem compact_K (q : ℕ) {B : ℝ} (i : Option (Fin p))
    (hε : 0 < ε) (hρ : ρ < 1) (hB : 1 ≤ B) : IsCompact (K q ε ρ B i) := by
  let R := ((p : ℝ) + 1) * B + Real.pi
  have hR : 1 ≤ R := by
    unfold R
    nlinarith [Nat.cast_nonneg (α := ℝ) p, Real.pi_pos]
  refine (isCompact_closedBall (0 : LogSpace p q) R).of_isClosed_subset ?_ ?_
  · rw [K, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun j => ?_).inter ((isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_Icc.preimage (continuous_depth _ _)
  · intro z hz
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, ((sub_Ω q i hε hρ hz).2.le.trans hR)⟩
    refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).mpr fun j => ?_
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (hz.2.1 j))
    change |depth 0 (radial z) (some j)| ≤ ((p : ℝ) + 1) * B
    have hp := Nat.cast_nonneg (α := ℝ) p
    by_cases hj : some j = i
    · rw [hj]
      have hlo := depth_ge_of_ne_le (i := i) (fun k hk => (hz.1 k hk).2)
      have hhi := Finset.sum_nonneg (s := Finset.univ.erase i) (f := depth 0 (radial z))
        (fun k hk => ((sub_Ω q i hε hρ hz).1 k (Finset.mem_erase.mp hk).1).1.le)
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sum_depth] at hhi
      apply abs_le.mpr
      constructor <;> nlinarith
    · rw [abs_of_nonneg ((sub_Ω q i hε hρ hz).1 _ hj).1.le]
      exact (hz.1 _ hj).2.trans (by nlinarith)

theorem depth_add (T : ℝ) (r s : Fin p → ℝ) (j : Option (Fin p)) :
    depth T (r + s) j = depth T r j + depth 0 s j := by
  cases j <;> simp [Finset.sum_add_distrib]
  ring

theorem depth_sub (T : ℝ) (r : Fin p → ℝ) (z : LogSpace p q) (j : Option (Fin p)) :
    depth 0 (radial (z - shift q r)) j = depth T (radial z) j - depth T r j := by
  have h : r + radial (z - shift q r) = radial z := by
    funext k
    simp [radial, shift]
  exact eq_sub_of_add_eq' ((depth_add T r _ j).symm.trans (congrArg (fun r => depth T r j) h))

private theorem shift_sub_tube {B : ℝ} {i : Option (Fin p)} {y : Fin p → ℝ}
    (hy : ∀ j, 0 ≤ depth T y j) (hi : p * (B + 1) + 1 ≤ depth T y i)
    {z : LogSpace p q} (hz : z ∈ Ω q B i) : shift q y + z ∈ tube p q T := by
  have hrad : radial (shift q y + z) = y + radial z := by
    funext k
    simp [shift, radial]
  refine ⟨fun j => ?_, by simpa [shift] using hz.2⟩
  rw [hrad, depth_add]
  by_cases hj : j = i
  · subst j
    linarith [depth_ge_of_ne_le (i := i) (fun k hk => (hz.1 k hk).2.le)]
  · exact add_pos_of_nonneg_of_pos (hy j) (hz.1 j hj).1

private theorem shift_inside {B : ℝ} {i : Option (Fin p)} {y : Fin p → ℝ}
    (hB : 1 ≤ B) (hy : ∀ j, 0 ≤ depth T y j) (hi : p * (B + 1) + 1 ≤ depth T y i) :
    Inside T (y + vertex 0 i) := by
  intro j
  rw [depth_add, depth_vertex]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  · rw [ite_eq_right hj]
    linarith [hy j]

private theorem shift_point {B : ℝ} {i : Option (Fin p)} {y : Fin p → ℝ}
    {z : LogSpace p q} (hB : 1 ≤ B)
    (hz : radial z = y + vertex 0 i) (ht : ‖z.2‖ ≤ 1/4) (ha : ∀ j, |(z.1 j).im| ≤ Real.pi) :
    z - shift q y ∈ K q ε ρ B i := by
  refine ⟨fun j hj => ?_, fun j => by simpa [shift] using ha j,
    by simpa [shift] using ht.trans (le_max_right ρ _)⟩
  rw [depth_sub 0, hz, depth_add, depth_vertex, ite_eq_right hj]
  simpa using And.intro (min_le_right ε 1) hB

/-- The fixed compact set contains a point of controlled potential in
every translation used by the scale covering. It can come from either
a slice or the average estimate of Lemma 2.6. -/
@[expose] def High (T ε ρ B H : ℝ) (u : LogSpace p q → EReal) : Prop :=
  ∀ (i : Option (Fin p)) y, (∀ j, 0 ≤ depth T y j) → p * (B + 1) + 1 ≤ depth T y i →
    ∃ w ∈ K q ε ρ B i, ((-H : ℝ) : EReal) ≤ u (shift q y + w)

private def BoundOn (q : ℕ) (ε ρ B P H α A : ℝ) (i : Option (Fin p)) : Prop :=
  ∀ T L : ℝ, 1 ≤ L → ∀ u : LogSpace p q → EReal,
    TubePsh T L P u →
    High T ε ρ B H u →
    ∀ y, (∀ j, 0 ≤ depth T y j) → p * (B + 1) + 1 ≤ depth T y i →
    ∀ β ≤ α, ∀ D ≥ A,
      (∫⁻ z in K q ε ρ B i, (u (shift q y + z)).abs) ≤ ENNReal.ofReal D ∧
      (∫⁻ z in K q ε ρ B i, Skoda.exponentialWeight β (u (shift q y + z))) ≤
        ENNReal.ofReal D

private theorem estimate (q : ℕ) {B P H : ℝ} (i : Option (Fin p))
    (hε : 0 < ε) (hρ : ρ < 1) (hB : 1 ≤ B) (hP : 0 ≤ P) (hH : 0 ≤ H) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ BoundOn q ε ρ B P H α A i := by
  let := logSpace_haar p q
  have hk := compact_K q i hε hρ hB
  obtain ⟨α, A, hα, hA, hloc⟩ := local_skoda volume (isOpen_Ω q B i)
    (convex_Ω q B i).isPreconnected hk (sub_Ω q i hε hρ) hP hH
  refine ⟨α, A, hα, hA, ?_⟩
  rintro T L hL u ⟨hn, φ, hφ, hv⟩ hhigh y hy hi β hβ D hD
  have hsub (z : LogSpace p q) (hz : z ∈ Ω q B i) := shift_sub_tube hy hi hz
  have hloc' := hloc (fun z => u (shift q y + z)) (fun z => φ (shift q y + z) / L)
    ((hv.comp_affine (ContinuousLinearMap.id ℂ _) (shift q y)).mono fun z hz => hsub z hz)
    (by
      intro z hz
      refine ⟨hn _ (hsub z hz), ?_⟩
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hL)]
      exact (div_le_self (abs_nonneg _) hL).trans (hφ _ (hsub z hz)))
    (hhigh i y hy hi)
  have hd := ENNReal.ofReal_le_ofReal hD
  refine ⟨hloc'.1.trans hd, le_trans ?_ (hloc'.2.trans hd)⟩
  exact setLIntegral_mono' hk.measurableSet fun z hz =>
    weight_le_of_nonpos hβ (hn _ (hsub z (sub_Ω q i hε hρ hz)))

private theorem estimates (q : ℕ) {B P H : ℝ} (s : Finset (Option (Fin p)))
    (hε : 0 < ε) (hρ : ρ < 1) (hB : 1 ≤ B) (hP : 0 ≤ P) (hH : 0 ≤ H) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ i ∈ s, BoundOn q ε ρ B P H α A i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, zero_lt_one, zero_lt_one, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨α, A, hα, hA, hi⟩ := estimate q i hε hρ hB hP hH
    obtain ⟨γ, C, hγ, hC, hs⟩ := ih
    refine ⟨min α γ, max A C, lt_min hα hγ, hA.trans_le (le_max_left _ _), ?_⟩
    intro j hj T L hL u hu hhigh y hy hj' β hβ D hD
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi T L hL u hu hhigh y hy hj' β (le_min_iff.mp hβ).1 D (max_le_iff.mp hD).1
    · exact hs j hj T L hL u hu hhigh y hy hj' β (le_min_iff.mp hβ).2 D
        (max_le_iff.mp hD).2

private theorem realize_depth (T : ℝ) (b : Option (Fin p) → ℝ) (i : Option (Fin p)) :
    ∃ y : Fin p → ℝ, ∀ j, depth T y j = b j + if j = i then T - ∑ k, b k else 0 := by
  let d := fun j => b j + if j = i then T - ∑ k, b k else 0
  have hs : ∑ j, d j = T := by simp [d, Finset.sum_add_distrib]
  refine ⟨fun j => d (some j), ?_⟩
  rintro (_ | j)
  · change T - (∑ j, d (some j)) = d none
    exact sub_eq_of_eq_add (by simpa only [Fintype.sum_option] using hs.symm)
  · rfl

/-- The coordinate of largest depth is used to keep the translated box
inside the tube, even when the other depths approach the fixed margin. -/
private theorem enclose (q : ℕ) (r : Fin p → ℝ) (hr : ∀ j, 0 ≤ depth T r j)
    (hT : (p + 1 : ℝ) * (p * (2 * W + 2) + 1) ≤ T) (hW : 0 ≤ W) :
    ∃ (i : Option (Fin p)) (y : Fin p → ℝ), (∀ j, 0 ≤ depth T y j) ∧
      p * (2 * W + 1 + 1) + 1 ≤ depth T y i ∧
      marginScale q T ε ρ W r ⊆ (fun z => shift q y + z) '' K q ε ρ (2 * W + 1) i := by
  have hi : ∃ i, p * (2 * W + 1 + 1) + 1 ≤ depth T r i := by
    by_contra! h
    have hlo := depth_ge_of_ne_le (i := none) (T := T) (r := r) (fun k _ => (h k).le)
    linarith [h none]
  obtain ⟨i, hi⟩ := hi
  let b := fun j => max 0 (depth T r j - (W + 1))
  have hb (j) : b j ≤ depth T r j := max_le (hr j) (by linarith)
  have hsum := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => depth T r j - b j) (fun j _ => sub_nonneg.mpr (hb j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, sum_depth] at hsum
  obtain ⟨y, hy⟩ := realize_depth T b i
  have hi' : p * (2 * W + 1 + 1) + 1 ≤ depth T y i := by
    rw [hy, ite_eq_left rfl]
    linarith
  refine ⟨i, y, ?_, hi', ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      exact le_trans (by positivity) hi'
    · rw [hy, ite_eq_right h, add_zero]
      exact le_max_left _ _
  · intro z hz
    refine ⟨z - shift q y, ⟨?_, fun j => by simpa [shift] using hz.2.1 j,
      by simpa [shift] using hz.2.2.trans (le_max_left ρ (1/4))⟩, add_sub_cancel _ _⟩
    intro j hj
    rw [depth_sub T, hy, ite_eq_right hj, add_zero]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hz.1 j).2
    have hsub : depth T r j - (W + 1) ≤ b j := le_max_right _ _
    refine ⟨?_, by linarith⟩
    apply le_sub_iff_add_le.mpr
    rw [show b j = _ from rfl, add_max]
    exact max_le (by linarith [min_le_left ε 1, (hz.1 j).1]) (by linarith [min_le_right ε 1])

end Margin

open Margin in
/-- Li, Lemma 2.6 and Corollary 2.8 before division by the volume of
a scale. This estimate also controls truncated scales of arbitrarily
small volume. The constants are uniform in the logarithmic centre.
The local lower bound is needed only for potentials satisfying the test `N`. -/
theorem Model.uniform_marginScale_of_high {X : Type*} [TopologicalSpace X]
    {M : Model X} {c : Chart X} (hc : c ∈ M.atlas) {N : ℂ → (X → EReal) → Prop}
    (hn : ∀ {t u}, t ≠ 0 → N t u → M.Normalized t u)
    (hs : ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      High (c.length t) ε ρ (2 * W + 1) H (u ∘ c.lift t))
    (hε : 0 < ε) (hρ : ρ < 1) (hW : 0 ≤ W) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      ∀ β ≤ α, ∀ r, (∀ j, 0 ≤ depth (c.length t) r j) →
        (∫⁻ z in marginScale c.q (c.length t) ε ρ W r, (u (c.lift t z)).abs) ≤
          ENNReal.ofReal A ∧
        (∫⁻ z in marginScale c.q (c.length t) ε ρ W r, Skoda.exponentialWeight β
          (u (c.lift t z))) ≤ ENNReal.ofReal A := by
  obtain ⟨H, hH, hs⟩ := hs
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  obtain ⟨α, A, hα, hA, hbox⟩ := estimates c.q (Finset.univ : Finset (Option (Fin c.p)))
    hε hρ (by linarith : 1 ≤ 2 * W + 1) hp hH
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1),
    c.eventually_length ((c.p + 1 : ℝ) * (c.p * (2 * W + 2) + 1)), hs] with t ht hL hT hslice
  intro u hu β hβ r hr
  obtain ⟨i, y, hy, hi, he⟩ := enclose (ε := ε) (ρ := ρ) c.q r hr hT.1 hW
  obtain ⟨h₁, h₂⟩ := hbox i (Finset.mem_univ _) (c.length t) (logLength t) hL (u ∘ c.lift t)
    ((hn ht hu).tubePsh ht hc hP) (hslice u hu) y hy hi β hβ A le_rfl
  let : (volume : Measure (LogSpace c.p c.q)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := volume) (ν := volume)
  refine ⟨(lintegral_mono_set he).trans ?_, (lintegral_mono_set he).trans ?_⟩
  · rw [← (measurePreserving_add_left volume _).setLIntegral_comp_emb
      (measurableEmbedding_addLeft _)]
    exact h₁
  · rw [← (measurePreserving_add_left volume _).setLIntegral_comp_emb
      (measurableEmbedding_addLeft _)]
    exact h₂

open Margin in
/-- Li, Lemma 2.6 and Corollary 2.8 before division by the volume of
a scale. This estimate also controls truncated scales of arbitrarily
small volume. The constants are uniform in the logarithmic centre.
The slice bound is needed only for potentials satisfying the test `N`. -/
theorem Model.uniform_marginScale_of_slices {X : Type*} [TopologicalSpace X]
    {M : Model X} {c : Chart X} (hc : c ∈ M.atlas) {N : ℂ → (X → EReal) → Prop}
    (hn : ∀ {t u}, t ≠ 0 → N t u → M.Normalized t u)
    (hs : ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      ∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-H))
    (hε : 0 < ε) (hρ : ρ < 1) (hW : 0 ≤ W) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      ∀ β ≤ α, ∀ r, (∀ j, 0 ≤ depth (c.length t) r j) →
        (∫⁻ z in marginScale c.q (c.length t) ε ρ W r, (u (c.lift t z)).abs) ≤
          ENNReal.ofReal A ∧
        (∫⁻ z in marginScale c.q (c.length t) ε ρ W r, Skoda.exponentialWeight β
          (u (c.lift t z))) ≤ ENNReal.ofReal A := by
  obtain ⟨H, hH, hs⟩ := hs
  refine M.uniform_marginScale_of_high hc hn ⟨H,hH,?_⟩ hε hρ hW
  filter_upwards [hs] with t ht
  intro u hu i y hy hi
  have hB : 1 ≤ 2 * W + 1 := by linarith
  obtain ⟨z,hz,hzt,hzu⟩ := ht u hu _ (shift_inside hB hy hi)
  obtain ⟨w,hw,hwt,hwθ,hwu⟩ := c.lift_angular t u z
  refine ⟨w - shift c.q y,shift_point hB (hw.trans hz) (hwt.symm ▸ hzt) hwθ,?_⟩
  simp only [Function.comp_apply,add_sub_cancel]
  exact hzu.trans_eq hwu.symm

/-- The margin estimate for all normalized model potentials. -/
theorem Model.uniform_marginScale {X : Type*} [TopologicalSpace X] [T2Space X]
    {M : Model X} {c : Chart X} (hc : c ∈ M.atlas) (hε : 0 < ε) (hρ : ρ < 1) (hW : 0 ≤ W) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α, ∀ r, (∀ j, 0 ≤ depth (c.length t) r j) →
        (∫⁻ z in marginScale c.q (c.length t) ε ρ W r, (u (c.lift t z)).abs) ≤
          ENNReal.ofReal A ∧
        (∫⁻ z in marginScale c.q (c.length t) ε ρ W r, Skoda.exponentialWeight β
          (u (c.lift t z))) ≤ ENNReal.ofReal A :=
  M.uniform_marginScale_of_slices hc (N := M.Normalized) (fun _ hu => hu)
    (M.uniform_slice_point hc) hε hρ hW

end UniformSkoda
