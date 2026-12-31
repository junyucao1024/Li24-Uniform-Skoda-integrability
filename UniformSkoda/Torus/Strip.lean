module

public import UniformSkoda.Strip

/-!
# The strip inequality with infinite endpoint deficits

Li, Lemma 2.2. Averages of singular potentials may equal minus infinity.
Truncate the two endpoint deficits from above before applying the strip
inequality and then let the truncation tend to infinity. The products in
the conclusion are in `ℝ≥0∞`, where zero times infinity is zero.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda.Torus

private theorem neg_le_iff {d : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) :
    -(d : EReal) ≤ ((-a : ℝ) : EReal) ↔ ENNReal.ofReal a ≤ d := by
  rw [EReal.coe_neg, EReal.neg_le_neg_iff, ← EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal, max_eq_left ha]

private theorem truncated_chord {D : ℂ → ℝ≥0∞}
    (hD : PlurisubharmonicOn (fun z => -(D z : EReal)) unitStrip)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : ∀ z : ℂ, z.re = 0 → ENNReal.ofReal a ≤ D z)
    (h1 : ∀ z : ℂ, z.re = 1 → ENNReal.ofReal b ≤ D z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) * ENNReal.ofReal a + ENNReal.ofReal t * ENNReal.ofReal b ≤ D t := by
  have h := psh_strip_chord (M := 0) (A := -a) (B := -b) hD
    (fun z _ => by simpa using EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg (D z)))
    (fun z hz => (neg_le_iff ha).mpr (h0 z hz)) (fun z hz => (neg_le_iff hb).mpr (h1 z hz)) ht
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ha' := mul_nonneg ht' ha
  have hb' := mul_nonneg ht.1 hb
  rw [show (1 - t) * -a + t * -b = -((1 - t) * a + t * b) by ring,
    neg_le_iff (add_nonneg ha' hb'), ENNReal.ofReal_add ha' hb', ENNReal.ofReal_mul ht',
    ENNReal.ofReal_mul ht.1] at h
  exact h

/-- Strip convexity for a nonpositive PSH function written as a negative
deficit. Both endpoint bounds may be infinite. -/
theorem deficit_strip_chord {D : ℂ → ℝ≥0∞}
    (hD : PlurisubharmonicOn (fun z => -(D z : EReal)) unitStrip)
    {a b : ℝ≥0∞} (h0 : ∀ z : ℂ, z.re = 0 → a ≤ D z)
    (h1 : ∀ z : ℂ, z.re = 1 → b ≤ D z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) * a + ENNReal.ofReal t * b ≤ D t := by
  have hmin (x : ℝ≥0∞) : Tendsto (fun n : ℕ => min x n) atTop (𝓝 x) := by
    simpa only [min_top_right] using
      (tendsto_const_nhds (x := x)).min ENNReal.tendsto_nat_nhds_top
  have hlim (s : ℝ) (x : ℝ≥0∞) : Tendsto (fun n : ℕ => ENNReal.ofReal s * min x n)
      atTop (𝓝 (ENNReal.ofReal s * x)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp (hmin x)
  apply le_of_tendsto ((hlim (1 - t) a).add (hlim t b))
  apply Eventually.of_forall
  intro n
  have he (x : ℝ≥0∞) : ENNReal.ofReal (min x n).toReal = min x n :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
  have h := truncated_chord hD (a := (min a n).toReal) (b := (min b n).toReal)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (fun z hz => (he a).le.trans ((min_le_left _ _).trans (h0 z hz)))
    (fun z hz => (he b).le.trans ((min_le_left _ _).trans (h1 z hz))) ht
  rwa [he, he] at h

end UniformSkoda.Torus
