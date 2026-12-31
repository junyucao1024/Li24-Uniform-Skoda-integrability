module

public import PshLines.FirstPass.PshDiscLocalGlobal

/-!
# A strip maximum principle for singular potentials

We use the supremum version of the convexity argument of Li, §2.2. A function
on a logarithmic tube need not be rotation invariant. Uniform upper bounds on
two real slices imply an affine bound on the whole intervening tube. This
form will allow us to apply the ball submean inequality *after* taking chords.
-/

public section

open Set Filter Metric InnerProductSpace PshLines
open scoped Topology

namespace UniformSkoda

/-- A subharmonic germ on a compact set that is nonpositive at the boundary
is nonpositive everywhere. The rightmost maximizer works even for a
disconnected set or a function with poles. -/
theorem psh_compact_max {u : ℂ → EReal} {K : Set ℂ} (hK : IsCompact K)
    (hu : PlurisubharmonicOn u K) (hi : ∀ z ∈ K, 0 < u z → K ∈ 𝓝 z) :
    ∀ z ∈ K, u z ≤ 0 := by
  intro z hz
  by_contra! hpos
  obtain ⟨q, hq, hmax⟩ := hu.upperSemicontinuousOn.exists_isMaxOn ⟨z, hz⟩ hK
  have hqpos := hpos.trans_le (hmax hz)
  let F := K ∩ u ⁻¹' Ici (u q)
  have hc : IsCompact F :=
    hu.upperSemicontinuousOn.isCompact_inter_preimage_Ici hK (u q)
  obtain ⟨y, hy, hright⟩ :=
    hc.exists_isMaxOn ⟨q, hq, show u q ≤ u q from le_rfl⟩ Complex.continuous_re.continuousOn
  have heq : u y = u q := le_antisymm (hmax hy.1) hy.2
  have huq := EReal.coe_toReal (hu q hq).ne_top (ne_bot_of_gt hqpos)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (hi y hy.1 (hqpos.trans_le hy.2))
  have hconst := hu.discPshOn.eqOn_ball_of_le_of_eq y hb
    (fun x hx => (hmax (hb hx)).trans_eq huq.symm) (heq.trans huq.symm)
  let w : ℂ := y + ((r / 2 : ℝ) : ℂ)
  have hw : w ∈ ball y r := by
    simp only [w, mem_ball, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
    linarith
  have hle : w.re ≤ y.re := hright (show w ∈ F from
    ⟨hb hw, (huq.symm.trans (hconst hw).symm).le⟩)
  simp only [w, Complex.add_re, Complex.ofReal_re] at hle
  linarith

/-- The closed unit strip, including the two vertical boundary lines. -/
@[expose] def unitStrip : Set ℂ := Complex.re ⁻¹' Icc 0 1

private def barrier (A B ε : ℝ) (z : ℂ) : ℝ :=
  ε * (z.re ^ 2 - z.im ^ 2 - 1) - ((1 - z.re) * A + z.re * B)

private theorem barrier_harmonic (A B ε : ℝ) :
    HarmonicOnNhd (barrier A B ε) univ := by
  let f : ℂ → ℂ := fun z => ε * (z ^ 2 - 1) - ((1 - z) * A + z * B)
  have e : barrier A B ε = fun z => (f z).re := by
    ext z
    simp [barrier, f, pow_two, Complex.mul_re]
  rw [e]
  intro z _
  exact AnalyticAt.harmonicAt_re (by dsimp [f]; fun_prop)

/-- Three-lines inequality for bounded-above subharmonic functions. The
finite upper bound is only used to exclude a maximum at imaginary infinity.
The boundary bounds may have either sign. -/
theorem psh_strip_chord {u : ℂ → EReal} {A B M : ℝ}
    (hu : PlurisubharmonicOn u unitStrip)
    (hm : ∀ z ∈ unitStrip, u z ≤ (M : EReal))
    (ha : ∀ z : ℂ, z.re = 0 → u z ≤ (A : EReal))
    (hb : ∀ z : ℂ, z.re = 1 → u z ≤ (B : EReal))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    u (θ : ℂ) ≤ (((1 - θ) * A + θ * B : ℝ) : EReal) := by
  by_contra! he
  have hθs : (θ : ℂ) ∈ unitStrip := hθ
  set U := (u (θ : ℂ)).toReal
  have hU : (U : EReal) = u (θ : ℂ) :=
    EReal.coe_toReal (hu _ hθs).ne_top (ne_bot_of_gt he)
  rw [← hU, EReal.coe_lt_coe_iff] at he
  let ε := (U - ((1 - θ) * A + θ * B)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨R, hR⟩ := exists_gt (max (1 : ℝ) ((M - min A B) / ε + 1))
  obtain ⟨hr, hR'⟩ := max_lt_iff.mp hR
  have hbig : M - min A B < (R - 1) * ε := (div_lt_iff₀ hε).mp (by linarith)
  let K := closedBall (0 : ℂ) R ∩ unitStrip
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage Complex.continuous_re)
  let v := fun z => u z + (barrier A B ε z : EReal)
  have hv : PlurisubharmonicOn v K :=
    (hu.add_harmonic ((barrier_harmonic A B ε).mono (subset_univ _))).mono
      inter_subset_right
  have hi : ∀ z ∈ K, 0 < v z → K ∈ 𝓝 z := by
    intro z hz hp
    have hz0 : 0 ≤ z.re := hz.2.1
    have hz1 : z.re ≤ 1 := hz.2.2
    have hbound (D : ℝ) (hd : u z ≤ (D : EReal)) : 0 < D + barrier A B ε z := by
      apply EReal.coe_pos.mp
      rw [EReal.coe_add]
      exact hp.trans_le (add_le_add_left hd _)
    have hsq : ε * (z.re ^ 2 - z.im ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε.le (by nlinarith [sq_nonneg z.im])
    have hmid : z.re ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne hz0 ?_
        intro h
        have hh := hbound A (ha z h.symm)
        unfold barrier at hh
        rw [← h] at hh hsq
        linarith
      · refine lt_of_le_of_ne hz1 ?_
        intro h
        have hh := hbound B (hb z h)
        unfold barrier at hh
        rw [h] at hh hsq
        linarith
    have hl : min A B ≤ (1 - z.re) * A + z.re * B := by
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left A B) (sub_nonneg.mpr hz1),
        mul_le_mul_of_nonneg_left (min_le_right A B) hz0]
    have hnorm : ‖z‖ < R := by
      by_contra! hn
      have hh := hbound M (hm z hz.2)
      unfold barrier at hh
      have hrz : R ≤ z.re ^ 2 + z.im ^ 2 := by
        have hn2 : R ≤ ‖z‖ ^ 2 := by nlinarith
        rw [Complex.sq_norm, Complex.normSq_apply] at hn2
        nlinarith
      have hq : z.re ^ 2 - z.im ^ 2 - 1 ≤ 1 - R := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hq hε.le]
    apply inter_mem
    · exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr
        (show dist z 0 < R by simpa))) ball_subset_closedBall
    · exact mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hmid)
        (preimage_mono Ioo_subset_Icc_self)
  have hx := psh_compact_max hK hv hi (θ : ℂ)
    ⟨by simpa [abs_of_nonneg hθ.1] using hθ.2.trans hr.le, hθs⟩
  dsimp only [v] at hx
  rw [← hU, ← EReal.coe_add, EReal.coe_nonpos] at hx
  simp only [barrier, Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hx
  have hε' : U - ((1 - θ) * A + θ * B) = 2 * ε := by dsimp [ε]; ring
  nlinarith [mul_nonneg hε.le (sq_nonneg θ)]

end UniformSkoda
