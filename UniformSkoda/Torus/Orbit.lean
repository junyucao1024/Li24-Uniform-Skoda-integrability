module

public import UniformSkoda.Torus.Angles
public import UniformSkoda.Torus.Integral
public import UniformSkoda.Forms.CoordinatePshPullback
import PshLines.PlurisubharmonicLimits

/-!
# Logarithmic convexity of a phase average

Fix the transverse point. Full phase orbits over the real segment
suffice, since openness of the domain and compactness of the torus give
an open neighbourhood of the entire vertical strip in the complex line.
The common upper bound is needed only on the orbits being averaged.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda.Torus

variable {p q : ℕ}

/-- The negative part measured below a common upper bound and averaged
over all angular variables, at fixed transverse coordinates. -/
@[expose] def phaseDeficit (u : LogSpace p q → EReal) (M : ℝ)
    (x : Fin p → ℝ) (w : Fin q → ℂ) : ℝ≥0∞ :=
  ∫⁻ a, ((M : EReal) - u (point x w a)).toENNReal ∂angular p

variable {u : LogSpace p q → EReal} {U : Set (LogSpace p q)}
    {x y : Fin p → ℝ} {w : Fin q → ℂ} {M t : ℝ}

/-- The phase integral in real coordinates, with the full `2π` period
in each angle and the normalizing factor of Lemma 2.2. -/
theorem phaseDeficit_eq_integral (hu : PlurisubharmonicOn u U)
    (hm : ∀ a, point x w a ∈ U) (M : ℝ) :
    phaseDeficit u M x w = (ENNReal.ofReal (2 * Real.pi) ^ p)⁻¹ *
      ∫⁻ θ in angleBox p, ((M : EReal) -
        u (fun i => Complex.exp ((x i : ℂ) + (θ i : ℂ) * Complex.I), w)).toENNReal := by
  have h : UpperSemicontinuousOn (u ∘ point x w) univ :=
    hu.upperSemicontinuousOn.comp (continuous_point x w).continuousOn (fun a _ => hm a)
  have hf : Measurable (fun a => ((M : EReal) - u (point x w a)).toENNReal) :=
    (continuous_finiteDeficit M).measurable.comp (upperSemicontinuousOn_univ_iff.mp h).measurable
  rw [phaseDeficit, angular_integral hf]
  simp_rw [point_wrap]

theorem phaseDeficit_shift (h : ∀ a, u (point x w a) ≤ (M : EReal))
    {b : ℝ} (hb : 0 ≤ b) :
    phaseDeficit u (M + b) x w = ENNReal.ofReal b + phaseDeficit u M x w := by
  unfold phaseDeficit
  simp_rw [finiteDeficit_add_bound M b hb _ (h _)]
  rw [lintegral_add_left measurable_const]
  simp

/-- A complex shift of the parameter yields the same phase integral
as its real part. No choice of a logarithm branch is involved. -/
theorem integral_line (u : LogSpace p q → EReal) (M : ℝ)
    (x y : Fin p → ℝ) (w : Fin q → ℂ) (z : ℂ) :
    ∫⁻ a, ((M : EReal) - u (line x y w z a)).toENNReal ∂angular p =
      phaseDeficit u M (mix x y z.re) w := by
  simp_rw [line_eq]
  exact angular_translate (fun a =>
    ((M : EReal) - u (point (mix x y z.re) w a)).toENNReal) _

/-- Compactness of a full phase orbit gives simultaneous room to
vary the logarithmic parameter near any point of the strip. -/
theorem isOpen_line_domain (hU : IsOpen U) (x y : Fin p → ℝ) (w : Fin q → ℂ) :
    IsOpen {z : ℂ | ∀ a, line x y w z a ∈ U} := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hs : ({z} : Set ℂ) ×ˢ (univ : Set (Phase p)) ⊆
      Function.uncurry (line x y w) ⁻¹' U := by
    rintro ⟨u, a⟩ ⟨rfl : u = z, _⟩
    exact hz a
  obtain ⟨V, W, ho, _, hv, hw, hsub⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hU.preimage (continuous_line x y w)) hs
  exact mem_of_superset (ho.mem_nhds (hv (mem_singleton z))) fun z' hz' a =>
    hsub (show (z', a) ∈ V ×ˢ W from ⟨hz', hw (mem_univ a)⟩)

private theorem phase_chord_of_uniform_bound (hU : IsOpen U) (hu : PlurisubharmonicOn u U)
    (hm : ∀ z ∈ U, u z ≤ (M : EReal))
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, ∀ a, point (mix x y r) w a ∈ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) * phaseDeficit u M x w + ENNReal.ofReal t * phaseDeficit u M y w ≤
      phaseDeficit u M (mix x y t) w := by
  let V := {z : ℂ | ∀ a, line x y w z a ∈ U}
  have ho : IsOpen V := isOpen_line_domain hU x y w
  have hv : unitStrip ⊆ V := by
    intro z hz a
    rw [line_eq]
    exact hs z.re hz _
  let D := fun z => ∫⁻ a, ((M : EReal) - u (line x y w z a)).toENNReal ∂angular p
  have hd : PlurisubharmonicOn (fun z => -(D z : EReal)) V := by
    apply psh_negative_lintegral (angular p) ho (f := fun z a => u (line x y w z a)) (M := M)
    · intro a
      exact psh_comp_holomorphic hU ho hu (differentiable_line x y w a).differentiableOn
        (fun _ hz => hz a)
    · exact hu.upperSemicontinuousOn.comp (continuous_line x y w).continuousOn
        (fun z hz => hz.1 z.2)
    · exact fun _ hz a => hm _ (hz a)
  have he (z) : D z = phaseDeficit u M (mix x y z.re) w := integral_line u M x y w z
  rw [← Complex.ofReal_re t, ← he]
  exact deficit_strip_chord (D := D) (hd.mono hv)
    (fun z hz => by rw [he, hz, mix_zero]) (fun z hz => by rw [he, hz, mix_one]) ht

/-- The phase deficit is concave along every segment of complete
orbits. The upper bound on that segment need not hold beyond it. -/
theorem phaseDeficit_chord (hU : IsOpen U) (hu : PlurisubharmonicOn u U)
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, ∀ a, point (mix x y r) w a ∈ U)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ a, u (point (mix x y r) w a) ≤ (M : EReal))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) * phaseDeficit u M x w + ENNReal.ofReal t * phaseDeficit u M y w ≤
      phaseDeficit u M (mix x y t) w := by
  let V := U ∩ u ⁻¹' Iio ((M + 1 : ℝ) : EReal)
  have ho : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    exact inter_mem (hU.mem_nhds hz.1) ((hu z hz.1).upperSemicontinuousAt _ hz.2)
  have hs' (r) (hr : r ∈ Icc (0 : ℝ) 1) (a) : point (mix x y r) w a ∈ V :=
    ⟨hs r hr a, (hm r hr a).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
  have h := phase_chord_of_uniform_bound ho (hu.mono inter_subset_left)
    (M := M + 1) (fun _ hz => le_of_lt hz.2) hs' ht
  have h0 : ∀ a, u (point x w a) ≤ (M : EReal) := by
    simpa only [mix_zero] using hm 0 (left_mem_Icc.mpr zero_le_one)
  have h1 : ∀ a, u (point y w a) ≤ (M : EReal) := by
    simpa only [mix_one] using hm 1 (right_mem_Icc.mpr zero_le_one)
  have hsum : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  rw [phaseDeficit_shift h0 zero_le_one, phaseDeficit_shift h1 zero_le_one,
    phaseDeficit_shift (hm t ht) zero_le_one, mul_add, mul_add, add_add_add_comm,
    ← add_mul, hsum, one_mul, ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top] at h
  exact h

end UniformSkoda.Torus
