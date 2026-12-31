module

public import UniformSkoda.LocalL1
public import UniformSkoda.Skoda.FiniteCover
public import UniformSkoda.Skoda.LineSlicing
public import UniformSkoda.Skoda.MeasurableWeight

/-!
# Fixed-domain integral estimates for potentials with a bounded correction

For the fixed domains used in Li §2.5 (Corollary 2.8), a bounded-above
plurisubharmonic function with one controlled point on a compact set admits
uniform L¹ and exponential bounds on the whole compact set. This also works
on a translate of a fixed logarithmic box. As in Proposition 2.7 we use
complex lines through good centers, so the norm can be any complex norm and
the volume any fixed additive Haar measure. The constants precede both the
potential and the local correction. The application to a family must still
produce a controlled point in each box.
-/

public section

open Set Metric MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Interior exponential estimate from a uniform true L¹ bound on a
thickening and a pointwise upper bound. The radii and the exponent are
independent of the potential. -/
theorem psh_exp_of_l1_thickening (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω K : Set E} (ho : IsOpen Ω) (hk : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hs : cthickening δ K ⊆ Ω) {P : ℝ} (hP : 0 ≤ P) {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    ∃ (α : ℝ) (B : ℝ≥0∞), 0 < α ∧ B ≠ ⊤ ∧
      ∀ u : E → EReal, PlurisubharmonicOn u Ω →
        (∀ x ∈ Ω, u x ≤ (P : EReal)) →
        (∫⁻ x in cthickening δ K, (u x).abs ∂μ) ≤ L →
        (∫⁻ x in K, Skoda.exponentialWeight α (u x) ∂μ) ≤ B := by
  let r := δ / 32
  have hr : 0 < r := by dsimp [r]; positivity
  let H := (L.toReal + 1) / μ.real (ball (0 : E) r)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨α, A, hα, _, hplanar⟩ := Skoda.planar_psh_exponential_of_center P H hP hH
  obtain ⟨D, _, hD, hcover⟩ := Skoda.exists_compact_ball_lintegral_bound K hk hr
  let C := μ (ball (0 : E) (4 * r)) * ENNReal.ofReal A / volume Skoda.slicingAnnulus
  have hC : C ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top)
      Skoda.volume_slicingAnnulus_pos.ne'
  refine ⟨α, D * C, hα, ENNReal.mul_ne_top hD.ne hC, ?_⟩
  intro u hu hup hnorm
  let f := Ω.indicator (fun x => Skoda.exponentialWeight α (u x))
  have hf : Measurable f := Skoda.measurable_indicator_exponentialWeight_of_psh hu
    ho.measurableSet α
  rw [← Skoda.lintegral_indicator_exponentialWeight_eq hk.measurableSet
    ((self_subset_cthickening K).trans hs) α μ]
  apply hcover μ f C
  intro b hb
  have hsub := closedBall_subset_cthickening hb δ
  have hsmall : ball b r ⊆ cthickening δ K :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by dsimp [r]; linarith)).trans hsub)
  obtain ⟨a, ha, _, _, hlo, _⟩ := Skoda.exists_good_center_on_ball μ b hr hL
    ((lintegral_mono_set hsmall).trans hnorm)
  have hac : ((-H : ℝ) : EReal) ≤ u a := hlo.le
  have hab := mem_ball.mp ha
  have hslice : ∀ v ∈ ball (0 : E) (4 * r),
      (∫⁻ z in ball (0 : ℂ) 1, f (a + z • v)) ≤ ENNReal.ofReal A := by
    intro v hv
    have hline : ∀ z ∈ ball (0 : ℂ) 6, a + z • v ∈ Ω := by
      intro z hz
      apply hs
      apply hsub
      have hv' : ‖v‖ < 4 * r := by simpa using hv
      have hz' : ‖z‖ < 6 := by simpa using hz
      have hnorm' : dist (a + z • v) a = ‖z‖ * ‖v‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hmul := mul_le_mul_of_nonneg_right hz'.le (norm_nonneg v)
      apply mem_closedBall.mpr
      have hδr : δ = 32 * r := by dsimp [r]; ring
      linarith [dist_triangle (a + z • v) a b]
    have hp : PlurisubharmonicOn (fun z : ℂ => u (a + z • v)) (ball 0 6) :=
      (hu.comp_affine (ContinuousLinearMap.toSpanSingleton ℂ v) a).mono (fun z hz => hline z hz)
    exact (lintegral_mono (fun z => indicator_le_self _ _ _)).trans
      (hplanar _ hp (fun z hz => hup _ (hline z hz)) (by simpa using hac))
  have hambient := Skoda.ball_bound_of_complex_slices_div μ
    (hf.comp (continuous_const.add continuous_id).measurable)
    (by positivity : (0 : ℝ) ≤ 4 * r) hslice
  change (∫⁻ x in ball (0 : E) (4 * r / 2), f (a + x) ∂μ) ≤ C at hambient
  rw [PshLines.lintegral_ball_add] at hambient
  refine (lintegral_mono_set ?_).trans hambient
  intro x hx
  have htri := dist_triangle x b a
  rw [dist_comm b a] at htri
  exact mem_ball.mpr (by linarith [mem_ball.mp hx])

/-- Undo a bounded additive correction. The estimate includes
`t = ⊥`, where both exponential weights are infinite. -/
theorem uncorrect_exponentialWeight {α c P : ℝ} (hα : 0 < α)
    (hc : c ≤ P) {t : EReal} (ht : t ≠ ⊤) :
    Skoda.exponentialWeight α t ≤
      ENNReal.ofReal (Real.exp (α * P)) * Skoda.exponentialWeight α (t + (c : EReal)) := by
  induction t with
  | bot =>
    rw [EReal.bot_add, Skoda.exponentialWeight_bot hα,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
  | top => exact (ht rfl).elim
  | coe x =>
    rw [← EReal.coe_add, Skoda.exponentialWeight_coe, Skoda.exponentialWeight_coe,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (by nlinarith)

private theorem uncorrect_abs {c P : ℝ} (hc : |c| ≤ P) {t : EReal} (ht : t ≠ ⊤) :
    t.abs ≤ (t + (c : EReal)).abs + ENNReal.ofReal P := by
  induction t with
  | bot => simp
  | top => exact (ht rfl).elim
  | coe x =>
    rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def,
      ← ENNReal.ofReal_add (abs_nonneg _) ((abs_nonneg _).trans hc)]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (by simpa using abs_sub (x + c) c) (add_le_add_right hc _)

/-- Fixed-domain form of Li §§2.3 and 2.5. A controlled value anywhere in
`K` suffices. No regularity of the correction by itself, nor any choice of a
measurable representative at the poles, is needed. -/
theorem local_skoda (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω K : Set E} (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hk : IsCompact K)
    (hs : K ⊆ Ω) {P H : ℝ} (hP : 0 ≤ P) (_hH : 0 ≤ H) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧
      ∀ (u : E → EReal) (ψ : E → ℝ),
        PlurisubharmonicOn (fun x => u x + (ψ x : EReal)) Ω →
        (∀ x ∈ Ω, u x ≤ 0 ∧ |ψ x| ≤ P) →
        (∃ x ∈ K, ((-H : ℝ) : EReal) ≤ u x) →
        (∫⁻ x in K, (u x).abs ∂μ) ≤ ENNReal.ofReal A ∧
        (∫⁻ x in K, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A := by
  obtain ⟨δ, hδ, hth⟩ := hk.exists_cthickening_subset_open ho hs
  obtain ⟨L, hLf, hL⟩ := psh_uniform_l1 μ ho hc hk hs hk.cthickening hth hP (H + P)
  obtain ⟨α, B, hα, hBf, hB⟩ := psh_exp_of_l1_thickening μ ho hk hδ hth hP hLf
  let C := (L + ENNReal.ofReal P * μ K) + ENNReal.ofReal (Real.exp (α * P)) * B
  have hKf : μ K ≠ ⊤ := hk.measure_lt_top.ne
  have hCf : C ≠ ⊤ := by dsimp [C]; finiteness
  have hreal : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hCf]
    exact le_add_of_nonneg_right bot_le
  refine ⟨α, C.toReal + 1, hα, by positivity, ?_⟩
  intro u ψ hp hu hseed
  let v := fun x => u x + (ψ x : EReal)
  have hup : ∀ x ∈ Ω, v x ≤ (P : EReal) := by
    intro x hx
    have h := hu x hx
    simpa only [zero_add] using add_le_add h.1
      (EReal.coe_le_coe_iff.mpr (abs_le.mp h.2).2)
  have hseed' : ∃ x ∈ K, ((-(H + P) : ℝ) : EReal) ≤ v x := by
    obtain ⟨x, hx, hxu⟩ := hseed
    refine ⟨x, hx, ?_⟩
    rw [neg_add, EReal.coe_add]
    exact add_le_add hxu (EReal.coe_le_coe_iff.mpr (abs_le.mp (hu x (hs hx)).2).1)
  have htop (x : E) (hx : x ∈ K) : u x ≠ ⊤ :=
    ne_of_lt ((hu x (hs hx)).1.trans_lt (by simp))
  have hvi := hL v hp hup hseed'
  constructor
  · refine le_trans ?_ hreal
    calc
      _ ≤ ∫⁻ x in K, ((v x).abs + ENNReal.ofReal P) ∂μ :=
        setLIntegral_mono' hk.measurableSet fun x hx =>
          uncorrect_abs (hu x (hs hx)).2 (htop x hx)
      _ = (∫⁻ x in K, (v x).abs ∂μ) + ENNReal.ofReal P * μ K := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ L + ENNReal.ofReal P * μ K :=
        add_le_add ((lintegral_mono_set (self_subset_cthickening K)).trans hvi) le_rfl
      _ ≤ C := le_add_of_nonneg_right bot_le
  · refine le_trans ?_ hreal
    calc
      _ ≤ ∫⁻ x in K, ENNReal.ofReal (Real.exp (α * P)) *
          Skoda.exponentialWeight α (v x) ∂μ :=
        setLIntegral_mono' hk.measurableSet fun x hx =>
          uncorrect_exponentialWeight hα (abs_le.mp (hu x (hs hx)).2).2 (htop x hx)
      _ = ENNReal.ofReal (Real.exp (α * P)) *
          ∫⁻ x in K, Skoda.exponentialWeight α (v x) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (α * P)) * B :=
        mul_le_mul_right (hB v hp hup hvi) _
      _ ≤ C := le_add_of_nonneg_left bot_le

end UniformSkoda
