module

public import UniformSkoda.Forms.Disc
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Affine tangent test for a holomorphic curve

Li §2, Theorem 2.9. To pass from the affine-line definition of PSH to
ordinary holomorphic coordinate changes, we use a local maximum argument
before applying the circle comparison principle. Write a point near the
graph of a curve as `(z, f z + b)`. At a maximum penalized by `M ‖b‖²`,
move along the complex tangent line. The terms linear in the displacement
are harmonic and its squared norm is little-o of the squared parameter
increment. A strictly positive quadratic term in the parameter therefore
excludes a finite interior maximum. This works for singular PSH functions.
-/

public section
noncomputable section

open Set Filter Topology Metric PshLines InnerProductSpace
open scoped InnerProductSpace

namespace UniformSkoda.DiscComparison

private theorem no_strict_max {u : ℂ → EReal} {a : ℂ} {C : ℝ}
    (hu : PlurisubharmonicAt u a) (ha : u a = C)
    (hlt : ∀ᶠ z in 𝓝 a, z ≠ a → u z < C) : False := by
  obtain ⟨V, hV, haV, hd⟩ := hu
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp ((hV.eventually_mem haV).and hlt)
  have hle : ∀ z ∈ ball a r, u z ≤ C := by
    intro z hz
    rcases eq_or_ne z a with rfl | hne
    · exact ha.le
    exact ((hb hz).2 hne).le
  have he := hd.eqOn_ball_of_le_of_eq a (fun _ hz => (hb hz).1) hle ha
  obtain ⟨z, hz, hza⟩ : ∃ z ∈ ball a r, z ≠ a :=
    Filter.nonempty_of_mem (inter_mem_nhdsWithin _ (ball_mem_nhds a hr) :
      {a}ᶜ ∩ ball a r ∈ 𝓝[≠] a) |>.imp (fun _ h => h.symm)
  exact ((hb hz).2 hza).ne (he hz)

private theorem add_coe_lt_of_le {u : EReal} {a b C : ℝ}
    (h : u + b ≤ (C : EReal)) (hab : a < b) : u + a < (C : EReal) := by
  cases u with
  | bot => exact EReal.bot_lt_coe _
  | top => simp at h
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A quadratic penalty transverse to the graph and a strictly
subharmonic quadratic perturbation in the parameter. -/
@[expose] def graphValue (u : E → EReal) (f : ℂ → E) (h : ℂ → ℝ)
    (c : ℂ) (δ M : ℝ) (p : ℂ × E) : EReal :=
  u (f p.1 + p.2) + ((δ * ‖p.1 - c‖ ^ 2 - h p.1 - M * ‖p.2‖ ^ 2 : ℝ) : EReal)

/-- The constant and linear terms in the squared norm of a translated
holomorphic curve are harmonic. -/
private theorem harmonic_norm_linear {f : ℂ → E} {a : ℂ} (hf : AnalyticAt ℂ f a) (b : E) :
    HarmonicAt (fun z => ‖b‖ ^ 2 + 2 * (⟪b, f z⟫_ℂ).re) a := by
  have h : HarmonicAt (fun z => (⟪b, f z⟫_ℂ).re) a :=
    ((innerSL ℂ b).analyticAt (f a) |>.comp hf).harmonicAt_re
  exact (harmonicAt_const _).add (h.const_smul (c := 2))

private theorem small_tangent_error {f : ℂ → E} {L : ℂ →L[ℂ] E} {a : ℂ} {δ M : ℝ}
    (hf : HasFDerivAt f L a) (hδ : 0 < δ) (hM : 0 < M) :
    ∀ᶠ z in 𝓝 a, z ≠ a → M * ‖f a + L (z - a) - f z‖ ^ 2 < δ * ‖z - a‖ ^ 2 := by
  have hp : 0 < δ / (2 * M) := by positivity
  filter_upwards [hf.isLittleO.def (Real.sqrt_pos.mpr hp)] with z hz hza
  rw [show f a + L (z - a) - f z = -(f z - f a - L (z - a)) by abel, norm_neg]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) hM.le) ?_
  rw [mul_pow, Real.sq_sqrt hp.le, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)))
  rw [show M * (δ / (2 * M)) = δ / 2 by field_simp]
  linarith

/-- A PSH function cannot have a finite local maximum after the
penalization above, even when its restriction to the graph has poles. -/
theorem graph_no_local_max {u : E → EReal} {f : ℂ → E} {h : ℂ → ℝ}
    {a c : ℂ} {b : E} {δ M C : ℝ} (hu : PlurisubharmonicAt u (f a + b))
    (hf : AnalyticAt ℂ f a) (hh : HarmonicAt h a) (hδ : 0 < δ) (hM : 0 < M)
    (he : graphValue u f h c δ M (a, b) = C)
    (hmax : ∀ᶠ p in 𝓝 (a, b), graphValue u f h c δ M p ≤ C) : False := by
  let L := fderiv ℂ f a
  let e := fun z => f a + L (z - a) - f z
  let A := fun z => f a + b - L a + L z
  let k := fun z => δ * (‖a - c‖ ^ 2 + 2 * (⟪a - c, z - a⟫_ℂ).re) - h z -
    M * (‖b‖ ^ 2 + 2 * (⟪b, e z⟫_ℂ).re)
  have hae : AnalyticAt ℂ e a := by
    unfold e
    have hL : AnalyticAt ℂ (fun z => L (z - a)) a :=
      (L.analyticAt _).comp (show AnalyticAt ℂ (fun z => z - a) a by fun_prop)
    exact (analyticAt_const.fun_add hL).fun_sub hf
  have hk : HarmonicAt k a := by
    have hlin := harmonic_norm_linear
      (show AnalyticAt ℂ (fun z => z - a) a by fun_prop) (a - c)
    exact ((hlin.const_smul (c := δ)).sub hh).sub
      ((harmonic_norm_linear hae b).const_smul (c := M))
  have hea : e a = 0 := by simp [e]
  have haa : A a = f a + b := sub_add_cancel _ _
  have hp : PlurisubharmonicAt (fun z => u (A z)) a :=
    PlurisubharmonicAt.comp_affine L (f a + b - L a) (by rw [sub_add_cancel]; exact hu)
  apply no_strict_max (hp.add (HarmonicAt.plurisubharmonicAt hk)) (C := C)
  · simpa only [graphValue, haa, k, hea, sub_self, inner_zero_right, Complex.zero_re, mul_zero, add_zero]
      using he
  have hc : ContinuousAt (fun z => (z, b + e z)) a :=
    continuousAt_id.prodMk_nhds (continuousAt_const.add hae.continuousAt)
  have hm : ∀ᶠ z in 𝓝 a, graphValue u f h c δ M (z, b + e z) ≤ C :=
    hc.eventually (by simpa only [hea, add_zero] using hmax)
  filter_upwards [hm, small_tangent_error hf.differentiableAt.hasFDerivAt hδ hM] with z hz hsmall hza
  have hl : M * ‖e z‖ ^ 2 < δ * ‖z - a‖ ^ 2 := hsmall hza
  have heq : f z + (b + e z) = A z := by unfold e A; rw [map_sub]; abel
  dsimp only [graphValue] at hz
  rw [heq] at hz
  apply add_coe_lt_of_le hz
  have hn : ‖z - c‖ ^ 2 = ‖a - c‖ ^ 2 + 2 * (⟪a - c, z - a⟫_ℂ).re + ‖z - a‖ ^ 2 := by
    rw [← show a - c + (z - a) = z - c by ring]
    exact norm_add_sq (𝕜 := ℂ) (a - c) (z - a)
  unfold k
  rw [hn, norm_add_sq (𝕜 := ℂ) b]
  change δ * (‖a - c‖ ^ 2 + 2 * (⟪a - c, z - a⟫_ℂ).re) - h z -
    M * (‖b‖ ^ 2 + 2 * (⟪b, e z⟫_ℂ).re) <
    δ * (‖a - c‖ ^ 2 + 2 * (⟪a - c, z - a⟫_ℂ).re + ‖z - a‖ ^ 2) - h z -
    M * (‖b‖ ^ 2 + 2 * (⟪b, e z⟫_ℂ).re + ‖e z‖ ^ 2)
  linarith

end UniformSkoda.DiscComparison
