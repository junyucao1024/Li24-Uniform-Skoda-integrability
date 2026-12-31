module

public import UniformSkoda.ScaleAverageAnnulus

/-!
# Li's Lemma 2.6 and Corollary 2.8 in Cartesian coordinates

For a fixed finite collection of adapted charts, choose common constants
before the fibre, potential and scale centre. On each scale the integral
of the absolute value and the exponential integral are both bounded by
the same constant times the logarithmic volume of that scale.

The dependence on the centre of each annulus is removed by the exact
polar formula. The depth margin keeps the dependent coordinate inside
the chart when all the independent radii vary simultaneously. The
proof includes depth zero and potentials with negative-infinite poles.
-/

public section

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {X : Type*} [TopologicalSpace X]

/-- A full closed box around an admissible centre maps into the open
tube, including the face corresponding to the dependent variable. -/
theorem shift_logBox_mem_tube {T : ℝ} {r : Fin p → ℝ}
    (hr : ∀ i, (p : ℝ) + 2 ≤ depth T r i) {ζ : LogSpace p q} (hζ : ζ ∈ logBox p q) :
    shift q r + ζ ∈ tube p q T := by
  refine ⟨fun i => ?_, by simpa [shift] using hζ.2.trans_lt (by norm_num : (1 : ℝ)/4 < 1)⟩
  cases i with
  | some j =>
    have hj : (p : ℝ) + 2 ≤ r j := hr (some j)
    simp only [depth_some, radial, shift, Prod.fst_add, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re]
    linarith [(abs_le.mp (hζ.1 j).1).1, Nat.cast_nonneg (α := ℝ) p]
  | none =>
    have hj : (p : ℝ) + 2 ≤ T - ∑ j, r j := hr none
    have hsum := Finset.sum_le_card_nsmul Finset.univ (fun j => (ζ.1 j).re) 1
      (fun j _ => (abs_le.mp (hζ.1 j).1).2)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    simp only [depth_none, radial, shift, Prod.fst_add, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, Finset.sum_add_distrib]
    linarith

/-- Li's open scale with radii between half and twice the independent
radii of the point `w`. The transverse radius is fixed in the chart. -/
@[expose] def dyadicScale (w : Ambient p q) (ρ : ℝ) : Set (LogSpace p q) :=
  {z | (∀ j, ‖w.1 (some j)‖ / 2 < ‖z.1 j‖ ∧ ‖z.1 j‖ < 2 * ‖w.1 (some j)‖) ∧
    ‖z.2‖ < ρ}

theorem dyadicScale_logParam (s : ℂ) (ζ : LogSpace p q) (ρ : ℝ) :
    dyadicScale (logParam s ζ) ρ = annularScale q (radial ζ) 2 ρ := by
  ext z
  simp [dyadicScale, annularScale, radial, logParam, Complex.norm_exp]

namespace Chart

variable (c : Chart X)

/-- The fibre point at the independent Cartesian coordinates. -/
@[expose] def scalePoint (t : ℂ) (z : LogSpace c.p c.q) : X :=
  c.map (cartesianFibre (t / c.a) z)

theorem scalePoint_polarProjection (t : ℂ) (ζ : LogSpace c.p c.q) :
    c.scalePoint t (polarProjection ζ) = c.lift t ζ := by
  rw [scalePoint, cartesianFibre_polarProjection]
  rfl

/-- The two normalized integral estimates on a scale of positive finite
logarithmic volume. Both integrals are nonnegative extended integrals. -/
@[expose] def AverageBound (t : ℂ) (u : X → EReal) (α C : ℝ)
    (Q : Set (LogSpace c.p c.q)) : Prop :=
  0 < logMeasure c.p c.q Q ∧ logMeasure c.p c.q Q < ⊤ ∧
    (∫⁻ z in Q, (u (c.scalePoint t z)).abs ∂logMeasure c.p c.q) ≤
      ENNReal.ofReal C * logMeasure c.p c.q Q ∧
    (∫⁻ z in Q, Skoda.exponentialWeight α (u (c.scalePoint t z)) ∂logMeasure c.p c.q) ≤
      ENNReal.ofReal C * logMeasure c.p c.q Q

end Chart

namespace Model

variable {M : Model X} {c : Chart X}

/-- All points of a closed scale lie on the prescribed fibre. -/
theorem scalePoint_mem_fibre (hc : c ∈ M.atlas) {t : ℂ} (ht : t ≠ 0)
    {r : Fin c.p → ℝ} (hr : ∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i)
    {z : LogSpace c.p c.q} (hz : z ∈ cartesianScale c.q r) :
    c.scalePoint t z ∈ M.fibre t := by
  rw [← image_logBox_eq_cartesianScale] at hz
  obtain ⟨ζ, hζ, rfl⟩ := hz
  rw [c.scalePoint_polarProjection]
  exact M.lift_mem_fibre hc ht (shift_logBox_mem_tube hr hζ)

variable [T2Space X]

private theorem chart_average (hc : c ∈ M.atlas)
    (Q : (Fin c.p → ℝ) → Set (LogSpace c.p c.q))
    (hsub : ∀ r, Q r ⊆ cartesianScale c.q r) {V : ℝ≥0∞} (hV : 0 < V) (hf : V < ⊤)
    (hmass : ∀ r, logMeasure c.p c.q (Q r) = V) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ u, M.Normalized t u → ∀ β ≤ α, ∀ D ≥ C, ∀ r,
        (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) → c.AverageBound t u β D (Q r) := by
  obtain ⟨α, A, hα, hA, hbox⟩ := M.uniform_boxes hc
  have hv := ENNReal.toReal_pos hV.ne' hf.ne
  refine ⟨α, A / V.toReal, hα, div_pos hA hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hbox] with t ht h
  intro u hu β hβ D hD r hr
  have hD' : 0 < D := (div_pos hA hv).trans_le hD
  have hbound : ENNReal.ofReal A ≤ ENNReal.ofReal D * logMeasure c.p c.q (Q r) := by
    rw [hmass, ← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul hD'.le]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hv).mp hD)
  have hh := h u hu r hr
  refine ⟨by rwa [hmass], by rwa [hmass], ?_, ?_⟩
  · apply (lintegral_mono_set (hsub r)).trans
    rw [lintegral_cartesianScale]
    simp only [Chart.scalePoint_polarProjection]
    exact hh.1.trans hbound
  · apply (lintegral_mono_set (hsub r)).trans
    calc
      _ ≤ ∫⁻ z in cartesianScale c.q r, Skoda.exponentialWeight α
          (u (c.scalePoint t z)) ∂logMeasure c.p c.q := by
        apply setLIntegral_mono' (measurableSet_cartesianScale c.q r)
        intro z hz
        exact EReal.exp_monotone (EReal.mul_le_mul_of_nonpos_right
          (EReal.coe_le_coe_iff.mpr (neg_le_neg hβ))
          (hu.nonpos (scalePoint_mem_fibre hc ht hr hz)))
      _ ≤ _ := by
        rw [lintegral_cartesianScale]
        simp only [Chart.scalePoint_polarProjection]
        exact hh.2.trans hbound

private theorem finite_averages
    (Q : (c : Chart X) → (Fin c.p → ℝ) → Set (LogSpace c.p c.q))
    (hsub : ∀ c r, Q c r ⊆ cartesianScale c.q r)
    (hmass : ∀ c, ∃ V : ℝ≥0∞, 0 < V ∧ V < ⊤ ∧ ∀ r, logMeasure c.p c.q (Q c r) = V)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ c ∈ s,
      ∀ u, M.Normalized t u → ∀ β ≤ α, ∀ D ≥ C, ∀ r,
        (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) → c.AverageBound t u β D (Q c r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun _ _ h => by simp at h⟩
  | @insert c s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨_, hp, hf, he⟩ := hmass c
    obtain ⟨α, A, hα, hA, h⟩ := chart_average hs.1 (Q c) (hsub c) hp hf he
    obtain ⟨γ, B, hγ, hB, h'⟩ := ih hs.2
    refine ⟨min α γ, max A B, lt_min hα hγ, hA.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro d hd u hu β hβ D hD
    rcases Finset.mem_insert.mp hd with rfl | hm
    · exact ht u hu β (le_min_iff.mp hβ).1 D (max_le_iff.mp hD).1
    · exact ht' d hm u hu β (le_min_iff.mp hβ).2 D (max_le_iff.mp hD).2

/-- Both local averages are uniform for any finite collection of charts
and any subscales of fixed positive logarithmic mass in each chart. -/
theorem uniform_averages_of_subset
    (Q : (c : Chart X) → (Fin c.p → ℝ) → Set (LogSpace c.p c.q))
    (hsub : ∀ c r, Q c r ⊆ cartesianScale c.q r)
    (hmass : ∀ c, ∃ V : ℝ≥0∞, 0 < V ∧ V < ⊤ ∧ ∀ r, logMeasure c.p c.q (Q c r) = V)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, M.Normalized t u → ∀ r,
        (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) → c.AverageBound t u α C (Q c r) := by
  obtain ⟨α, C, hα, hC, h⟩ := finite_averages Q hsub hmass s hs
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht' c hc u hu
  exact hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht) c hc u hu α le_rfl C le_rfl

/-- Li, Lemma 2.6 and Corollary 2.8 on the Cartesian images of the
closed boxes used in the covering argument. -/
theorem uniform_scale_average (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, M.Normalized t u → ∀ r,
        (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
          c.AverageBound t u α C (cartesianScale c.q r) :=
  uniform_averages_of_subset (fun c => cartesianScale c.q) (fun _ _ => Subset.rfl)
    (fun c => ⟨_, logBox_volume_pos c.p c.q, logBox_volume_lt_top c.p c.q,
      logMeasure_cartesianScale c.q⟩) s hs

/-- The two estimates on open products, in particular on the annuli
with half and twice the centre radii in Li §2.4. -/
theorem uniform_annular_average {b ρ : ℝ} (hb : 1 < b) (hb' : b ≤ Real.exp 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, M.Normalized t u → ∀ r,
        (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
          c.AverageBound t u α C (annularScale c.q r b ρ) := by
  have hb₀ := zero_lt_one.trans hb
  refine uniform_averages_of_subset (fun c r => annularScale c.q r b ρ)
    (fun c r => annularScale_subset_cartesianScale c.q r hb' hb₀ hρ') ?_ s hs
  intro c
  exact ⟨_, annularLogBox_volume_pos c.p c.q hb hρ,
    (measure_mono (annularLogBox_subset_logBox c.p c.q hb' hb₀ hρ')).trans_lt
      (logBox_volume_lt_top c.p c.q), fun r => logMeasure_annularScale c.q r hb₀ ρ⟩

/-- Li §§2.4–2.5 at all centres in the inner charts on a nearby fibre.
This uses the strict half-radius and double-radius inequalities. -/
theorem uniform_dyadic_average {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, M.Normalized t u → ∀ w ∈ c.coreDomain, c.map w ∈ M.fibre t →
        c.AverageBound t u α C (dyadicScale w ρ) := by
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ :=
    uniform_annular_average (by norm_num : (1 : ℝ) < 2) h₂ hρ hρ' s hs
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht' c hc u hu w hw hf
  have hn := norm_pos_iff.mp ht
  obtain ⟨ζ, he, hθ⟩ := M.exists_lift (hs c hc) hn (c.coreDomain_subset hw) hf
  have hz := c.mem_of_logParam_mem_coreDomain hn (he.symm ▸ hw) hθ
  rw [← he, dyadicScale_logParam]
  exact h t ht ht' c hc u hu (radial ζ) (fun i => (by linarith [hz.1 i]))

end Model
end UniformSkoda
