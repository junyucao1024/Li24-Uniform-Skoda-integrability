module

public import UniformSkoda.Skoda.PlanarPsh
public import UniformSkoda.Skoda.LocalControl
public import UniformSkoda.LocalMove

/-!
# Propagation of a uniform local integral bound

This is the ball-chain step of Li, §§2.3–2.5, on a fixed open connected
domain. We propagate a bound for the extended nonnegative integral for a
whole family of potentials at once. A relatively closed and open locus
replaces the choice of a particular chain. Compactness is used twice, since
the starting point as well as the integration region may vary.

No assumption of a finite potential at all points is made.
-/

public section

open Set Metric MeasureTheory PshLines
open scoped ENNReal Topology

namespace UniformSkoda

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On an interior ball, a uniform upper bound and one lower bound at
the center control the extended integral of the absolute value. -/
theorem psh_integral_abs_of_center (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → EReal} {Ω : Set E} {y : E} {r P H : ℝ}
    (hu : PlurisubharmonicOn u Ω) (hP : 0 ≤ P)
    (hup : ∀ x ∈ Ω, u x ≤ (P : EReal)) (hy : ((-H : ℝ) : EReal) ≤ u y)
    (hsub : ball y r ⊆ Ω) :
    (∫⁻ x in ball y r, (u x).abs ∂μ) ≤
      μ (ball 0 r) * ENNReal.ofReal (P + H) + ENNReal.ofReal P * μ (ball 0 r) := by
  have hdef : ((P : EReal) - u y).toENNReal ≤ ENNReal.ofReal (P + H) := by
    have hs := EReal.sub_le_sub (le_refl (P : EReal)) hy
    rw [← EReal.coe_sub, sub_neg_eq_add] at hs
    exact (EReal.toENNReal_le_toENNReal hs).trans_eq (EReal.real_coe_toENNReal _)
  have hm := hu.discPshOn.ball_deficit_le μ y r P hsub (fun x hx => hup x (hsub hx))
  calc
    _ ≤ ∫⁻ x in ball y r, (((P : EReal) - u x).toENNReal + ENNReal.ofReal P) ∂μ :=
      setLIntegral_mono' measurableSet_ball fun x hx =>
        Skoda.ereal_abs_le_deficit_add hP (hup x (hsub hx))
    _ = (∫⁻ x in ball y r, ((P : EReal) - u x).toENNReal ∂μ) +
          ENNReal.ofReal P * μ (ball 0 r) := by
      rw [lintegral_add_right _ measurable_const, lintegral_const,
        Measure.restrict_apply_univ, Measure.addHaar_ball_center]
    _ ≤ _ := add_le_add (hm.trans (mul_le_mul_right hdef _)) le_rfl

private def uniformL1 (μ : Measure E) (F : Set (E → EReal)) (s : Set E) : Prop :=
  ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ u ∈ F, (∫⁻ x in s, (u x).abs ∂μ) ≤ L

private theorem uniformL1_ball (μ : Measure E) [μ.IsAddHaarMeasure] {F : Set (E → EReal)}
    {Ω : Set E} {P H : ℝ} (hP : 0 ≤ P)
    (hf : ∀ u ∈ F, PlurisubharmonicOn u Ω ∧ ∀ x ∈ Ω, u x ≤ (P : EReal))
    {c : E} {r : ℝ} (hs : ball c (3 * r) ⊆ Ω)
    (hseed : ∀ u ∈ F, ∃ y ∈ ball c r, ((-H : ℝ) : EReal) ≤ u y) :
    uniformL1 μ F (ball c r) := by
  refine ⟨μ (ball 0 (2 * r)) * ENNReal.ofReal (P + H) +
    ENNReal.ofReal P * μ (ball 0 (2 * r)), by finiteness, ?_⟩
  intro u hu
  obtain ⟨y, hy, hyu⟩ := hseed u hu
  have hyd : dist y c < r := hy
  have hsub : ball c r ⊆ ball y (2 * r) := by
    intro z hz
    have hzy := dist_triangle z c y
    rw [dist_comm c y] at hzy
    exact mem_ball.mpr (by linarith [mem_ball.mp hz])
  apply (lintegral_mono_set hsub).trans
  apply psh_integral_abs_of_center μ (hf u hu).1 hP (hf u hu).2 hyu
  intro z hz
  apply hs
  exact mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z y c])

private theorem uniformL1_of_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω K : Set E} (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hk : IsCompact K)
    (hs : K ⊆ Ω) {P : ℝ} (hP : 0 ≤ P) {F : Set (E → EReal)}
    (hf : ∀ u ∈ F, PlurisubharmonicOn u Ω ∧ ∀ x ∈ Ω, u x ≤ (P : EReal))
    {c : E} {r : ℝ} (hco : c ∈ Ω) (hr : 0 < r)
    (hL : uniformL1 μ F (ball c r)) :
    uniformL1 μ F K := by
  let G := {x | ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ uniformL1 μ F V}
  have hgo : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨V, hV, hx, hB⟩
    exact Filter.mem_of_superset (hV.mem_nhds hx) fun y hy => ⟨V, hV, hy, hB⟩
  have hg : Ω ⊆ G := by
    apply hc.subset_of_closure_inter_subset hgo
      ⟨c, hco, ball c r, isOpen_ball, mem_ball_self hr, hL⟩
    rintro x ⟨hx, hxΩ⟩
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp ho x hxΩ
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hx (R / 3) (by positivity)
    obtain ⟨V, hVo, hzV, L, hLf, hLi⟩ := hz
    have hzB : z ∈ ball x (R / 3) := mem_ball.mpr ((dist_comm z x).trans_lt hzx)
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp (hVo.inter isOpen_ball) z ⟨hzV, hzB⟩
    refine ⟨ball x (R / 3), isOpen_ball, mem_ball_self (by positivity),
      uniformL1_ball μ hP hf (H := (L.toReal + 1) / μ.real (ball (0 : E) d)) ?_ ?_⟩
    · convert hball using 2
      ring
    intro u hu
    have hsmall : (∫⁻ y in ball z d, (u y).abs ∂μ) ≤ L :=
      (lintegral_mono_set (hsub.trans inter_subset_left)).trans (hLi u hu)
    obtain ⟨y, hy, _, _, hyu, _⟩ := Skoda.exists_good_center_on_ball μ z hd hLf hsmall
    exact ⟨y, (hsub hy).2, hyu.le⟩
  refine hk.induction_on (p := uniformL1 μ F) ?_ ?_ ?_ ?_
  · exact ⟨0, ENNReal.zero_ne_top, by simp⟩
  · rintro _ _ hst ⟨L, hLf, hLi⟩
    exact ⟨L, hLf, fun u hu => (lintegral_mono_set hst).trans (hLi u hu)⟩
  · rintro s t ⟨L, hLf, hLi⟩ ⟨M, hMf, hMi⟩
    exact ⟨L + M, ENNReal.add_ne_top.mpr ⟨hLf, hMf⟩, fun u hu =>
      (lintegral_union_le _ s t).trans (add_le_add (hLi u hu) (hMi u hu))⟩
  · intro x hx
    obtain ⟨V, hVo, hxV, hB⟩ := hg (hs hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV), hB⟩

/-- Fixed-domain form of Li's Harnack argument (§2.3). The initial
near-maximum may occur anywhere in the compact set `S`. One finite constant
then bounds the true L¹ integral on the compact set `K` for every potential. -/
theorem psh_uniform_l1 (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω S K : Set E} (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hS : IsCompact S)
    (hSΩ : S ⊆ Ω) (hk : IsCompact K) (hs : K ⊆ Ω) {P : ℝ} (hP : 0 ≤ P) (H : ℝ) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ u : E → EReal, PlurisubharmonicOn u Ω →
      (∀ x ∈ Ω, u x ≤ (P : EReal)) → (∃ x ∈ S, ((-H : ℝ) : EReal) ≤ u x) →
        (∫⁻ x in K, (u x).abs ∂μ) ≤ L := by
  let F (s : Set E) := {u : E → EReal | PlurisubharmonicOn u Ω ∧
    (∀ x ∈ Ω, u x ≤ (P : EReal)) ∧ ∃ x ∈ s, ((-H : ℝ) : EReal) ≤ u x}
  suffices h : uniformL1 μ (F S) K by
    obtain ⟨L, hLf, hL⟩ := h
    exact ⟨L, hLf, fun u hu hup hseed => hL u ⟨hu, hup, hseed⟩⟩
  refine hS.induction_on (p := fun s => uniformL1 μ (F s) K) ?_ ?_ ?_ ?_
  · exact ⟨0, ENNReal.zero_ne_top, by simp [F]⟩
  · rintro _ _ hst ⟨L, hLf, hL⟩
    refine ⟨L, hLf, ?_⟩
    rintro u ⟨hu, hup, x, hx, hxu⟩
    exact hL u ⟨hu, hup, x, hst hx, hxu⟩
  · rintro _ _ ⟨L, hLf, hL⟩ ⟨M, hMf, hM⟩
    refine ⟨L + M, ENNReal.add_ne_top.mpr ⟨hLf, hMf⟩, ?_⟩
    rintro u ⟨hu, hup, x, hx | hx, hxu⟩
    · exact (hL u ⟨hu, hup, x, hx, hxu⟩).trans (le_add_of_nonneg_right bot_le)
    · exact (hM u ⟨hu, hup, x, hx, hxu⟩).trans (le_add_of_nonneg_left bot_le)
  · intro x hx
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp ho x (hSΩ hx)
    refine ⟨ball x (R / 3), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
      uniformL1_of_ball μ (F := F (ball x (R / 3))) ho hc hk hs hP (fun _ h => ⟨h.1, h.2.1⟩)
        (hSΩ hx) (r := R / 3) (by positivity) ?_⟩
    refine uniformL1_ball μ (F := F (ball x (R / 3))) hP (fun _ h => ⟨h.1, h.2.1⟩) ?_ (H := H) (fun _ h => h.2.2)
    convert hball using 2
    ring

end UniformSkoda
