module

public import UniformSkoda.Torus.DeficitBox
public import UniformSkoda.Torus.HighPoint

/-!
# Returning from Li's local PSH function to the original potential

In Lemma 2.6 the torus average is taken after adding a local Kähler
potential divided by the base logarithm. For a nonpositive potential
the resulting deficit below a common upper bound dominates its absolute
value, with an error bounded by twice the size of the correction. All
these statements hold pointwise at poles as well.
-/

public section
noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Chart

variable {X : Type*} [TopologicalSpace X] {M : Model X} {c : Chart X}
  {t : ℂ} {u : X → EReal} {P B : ℝ}

/-- Comparison in the full independent domain, prior to any averaging. -/
theorem correction_bound (hc : c ∈ M.atlas) (hL : 1 ≤ logLength t)
    (hu : M.Normalized t u) (hP : ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P)
    {z : LogSpace c.p c.q} (hz : z ∈ independentDomain c.p c.q (t / c.a)) :
    u (c.map (cartesianFibre (t / c.a) z)) ≤ 0 ∧
      |c.pot (cartesianFibre (t / c.a) z) / logLength t| ≤ P := by
  constructor
  · apply hu.nonpos
    rw [M.mem_fibre, M.equation c hc _ hz.2, prod_cartesianFibre _ hz.1, mul_div_cancel₀ _ c.a_ne]
  · rw [abs_div, abs_of_pos (zero_lt_one.trans_le hL)]
    exact (div_le_self (abs_nonneg _) hL).trans (hP _ (ball_subset_closedBall hz.2))

theorem coordinatePotential_le (hc : c ∈ M.atlas) (hL : 1 ≤ logLength t)
    (hu : M.Normalized t u) (hP : ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P) :
    ∀ z ∈ independentDomain c.p c.q (t / c.a), c.coordinatePotential t u z ≤ (P : EReal) := by
  intro z hz
  obtain ⟨hn, h⟩ := correction_bound hc hL hu hP hz
  exact (add_le_add hn (EReal.coe_le_coe_iff.mpr (abs_le.mp h).2)).trans_eq (zero_add _)

private theorem deficit_bounds {a : EReal} (ha : a ≤ 0) {b : ℝ} (hb : |b| ≤ P) :
    a.abs ≤ ((P : EReal) - (a + (b : EReal))).toENNReal ∧
    ((P : EReal) - (a + (b : EReal))).toENNReal ≤ a.abs + ENNReal.ofReal (2 * P) := by
  induction a with
  | bot => simp
  | top => exact False.elim (not_le_of_gt EReal.zero_lt_top ha)
  | coe x =>
    have hx : x ≤ 0 := EReal.coe_le_coe_iff.mp (by simpa using ha)
    have hP := (abs_nonneg b).trans hb
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.abs_def,
      ← ENNReal.ofReal_add (abs_nonneg _) (by positivity), abs_of_nonpos hx]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hb).2]),
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hb).1])⟩

/-- Two-sided comparison on any translated box that stays in the chart. -/
theorem boxDeficit_bounds (hc : c ∈ M.atlas) (ht : t ≠ 0) (hL : 1 ≤ logLength t)
    (hu : M.Normalized t u) (hP : ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P)
    {r : Fin c.p → ℝ} (hr : ∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) :
    (∫⁻ z in logBox c.p c.q, (u (c.lift t (shift c.q r + z))).abs) ≤
      Torus.boxDeficit (c.coordinatePotential t u) P r ∧
    Torus.boxDeficit (c.coordinatePotential t u) P r ≤
      (∫⁻ z in logBox c.p c.q, (u (c.lift t (shift c.q r + z))).abs) +
        ENNReal.ofReal (2 * P) * volume (logBox c.p c.q) := by
  let A z := (u (c.lift t (shift c.q r + z))).abs
  let D z := ((P : EReal) - c.coordinatePotential t u (polarProjection (shift c.q r + z))).toENNReal
  have h (z) (hz : z ∈ logBox c.p c.q) : A z ≤ D z ∧ D z ≤ A z + ENNReal.ofReal (2 * P) := by
    have hi : polarProjection (shift c.q r + z) ∈ independentDomain c.p c.q (t / c.a) := by
      rw [← mem_preimage, polarProjection_preimage_independentDomain _ _ (div_ne_zero ht c.a_ne)]
      exact shift_logBox_mem_tube hr hz
    obtain ⟨hn, hb⟩ := correction_bound hc hL hu hP hi
    simpa only [D, A, coordinatePotential, lift, cartesianFibre_polarProjection] using
      deficit_bounds hn hb
  have hm := (isCompact_logBox c.p c.q).measurableSet
  refine ⟨setLIntegral_mono' hm (fun z hz => (h z hz).1), ?_⟩
  calc
    _ ≤ ∫⁻ z in logBox c.p c.q, A z + ENNReal.ofReal (2 * P) :=
      setLIntegral_mono' hm (fun z hz => (h z hz).2)
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]

/-- On a whole torus the actual average, defined independently of the
upper bound, is finite and bounded in absolute value. -/
theorem average_bound (hc : c ∈ M.atlas) (ht : t ≠ 0) (hL : 1 ≤ logLength t)
    (hu : M.Normalized t u) (hp : 0 ≤ P) (hP : ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P)
    {r : Fin c.p → ℝ} (hr : Inside (c.length t) r) (hB : 0 ≤ B)
    (h : Torus.meanDeficit (c.coordinatePotential t u) P (1/4) (-r) ≤ ENNReal.ofReal B) :
    (Torus.average (c.coordinatePotential t u) (1/4) (-r)).abs ≤ ENNReal.ofReal (P + B) := by
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hB] at h'
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [Torus.average_eq (by norm_num : (0 : ℝ) < 1/4) (fun w hw b =>
    coordinatePotential_le hc hL hu hP _ (Torus.point_inside (div_ne_zero ht c.a_ne) hr hw b)),
    ← EReal.coe_ennreal_toReal hf, ← EReal.coe_sub, EReal.abs_def]
  exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
    (by rw [abs_of_nonneg hp, abs_of_nonneg ENNReal.toReal_nonneg]; gcongr))

/-- From the integral of the uncorrected potential on the central box
to the normalized mean deficit of the corrected potential on *every*
slice. The constants depend on the chart and the given central bound. -/
theorem meanDeficit_of_centre_l1 (c : Chart X) (P A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (M : Model X), c ∈ M.atlas → ∀ t : ℂ, t ≠ 0 → 1 ≤ logLength t →
      (2 * (c.p : ℝ) + 3) * ((c.p : ℝ) + 1) ≤ c.length t →
      ∀ u, M.Normalized t u → (∀ z ∈ closedBall 0 1, |c.pot z| ≤ P) →
      (∫⁻ z in logBox c.p c.q,
        (u (c.lift t (shift c.q (Comparison.centre c.p (c.length t)) + z))).abs) ≤
          ENNReal.ofReal A →
      ∀ r, Inside (c.length t) r →
        Torus.meanDeficit (c.coordinatePotential t u) P (1/4) (-r) ≤ ENNReal.ofReal B := by
  let V := volume (logBox c.p c.q)
  have hV : 0 < V := logBox_volume_pos _ _
  have hV' : V ≠ ∞ := (logBox_volume_lt_top _ _).ne
  let K := ENNReal.ofReal (2 * ((c.p : ℝ) + 2))
  let D := K * (ENNReal.ofReal A + ENNReal.ofReal (2 * P) * V) / V
  have hf : D ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV'⟩)) hV.ne'
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro M hc t ht hL hT u hu hP hA r hr
  have hbox := (boxDeficit_bounds hc ht hL hu hP (Torus.centre_depth hT)).2
  have hpsh := (isPsh_iff_coordinate ht).mp (hu.2.2 c hc)
  have hdef := Torus.meanDeficit_le_centre_box (div_ne_zero ht c.a_ne) hT hpsh
    (coordinatePotential_le hc hL hu hP) hr
  apply le_trans (b := D)
  · exact (ENNReal.le_div_iff_mul_le (.inl hV.ne') (.inl hV')).mpr
      (hdef.trans (mul_le_mul_of_nonneg_left (hbox.trans (add_le_add hA le_rfl)) zero_le))
  · exact (ENNReal.ofReal_toReal hf).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

end UniformSkoda.Chart
