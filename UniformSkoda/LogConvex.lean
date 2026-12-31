module

public import UniformSkoda.LogSimplex
public import UniformSkoda.Strip

/-!
# Upper chords and lower bounds on log scales

Li, §§2.2–2.4. We take the supremum over phases instead of integrating over
them. The strip argument requires only bounds on the end slices. For a
background potential bounded by `P` the error in a chord is `2 P / L`.
Keeping the factor `1/L` will be essential for moving between components.
-/

public section

noncomputable section
open Set PshLines

namespace UniformSkoda

variable {p q : ℕ} {T L P H C b : ℝ} {u : LogSpace p q → EReal}

/-- Coordinate version of the local potential condition. The smooth
background potential enters divided by the base logarithm. -/
@[expose] def TubePsh (T L P : ℝ) (u : LogSpace p q → EReal) : Prop :=
  (∀ z ∈ tube p q T, u z ≤ 0) ∧
    ∃ φ : LogSpace p q → ℝ, (∀ z ∈ tube p q T, |φ z| ≤ P) ∧
      PlurisubharmonicOn (fun z => u z + ((φ z / L : ℝ) : EReal)) (tube p q T)

/-- Uniform upper bound on a full angular slice, with a fixed transverse disc. -/
@[expose] def SliceBound (u : LogSpace p q → EReal) (x : Fin p → ℝ) (A : ℝ) : Prop :=
  ∀ z, radial z = x → ‖z.2‖ ≤ 1 / 4 → u z ≤ (A : EReal)

/-- A point on the slice with the indicated lower bound. -/
@[expose] def SlicePoint (u : LogSpace p q → EReal) (x : Fin p → ℝ) (B : ℝ) : Prop :=
  ∃ z, radial z = x ∧ ‖z.2‖ ≤ 1 / 4 ∧ (B : EReal) ≤ u z

theorem SlicePoint.le_bound {x : Fin p → ℝ} {A B : ℝ}
    (h : SlicePoint u x B) (h' : SliceBound u x A) : B ≤ A := by
  obtain ⟨z, hz, hw, he⟩ := h
  exact EReal.coe_le_coe_iff.mp (he.trans (h' z hz hw))

theorem slicePoint_of_not_bound {x : Fin p → ℝ} {A : ℝ}
    (h : ¬ SliceBound u x A) : SlicePoint u x A := by
  unfold SliceBound at h
  push Not at h
  obtain ⟨z, h₁, h₂, h₃⟩ := h
  exact ⟨z, h₁, h₂, h₃.le⟩

theorem Inside.mem_tube {x : Fin p → ℝ} (hx : Inside T x) {z : LogSpace p q}
    (hz : radial z = x) (hw : ‖z.2‖ ≤ 1 / 4) : z ∈ tube p q T := by
  refine ⟨fun i => ?_, by linarith⟩
  rw [hz]
  exact lt_of_lt_of_le zero_lt_one (hx i)

theorem TubePsh.zero_bound (hu : TubePsh T L P u) {x : Fin p → ℝ}
    (hx : Inside T x) : SliceBound u x 0 := by
  intro z hz hw
  simpa using hu.1 z (hx.mem_tube hz hw)

private theorem radial_affine {θ : ℝ} {x y : Fin p → ℝ} {z : LogSpace p q}
    (hz : radial z = mix θ x y) (w : ℂ) :
    radial (z + (w - (θ : ℂ)) • shift q (y - x)) = mix w.re x y := by
  ext j
  have hj : (z.1 j).re = (1 - θ) * x j + θ * y j := congrFun hz j
  simp only [radial, shift, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.sub_apply, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, hj, mix]
  ring

/-- Hadamard's inequality in the logarithmic tube with a bounded correction.
All angles are allowed at the endpoints. The variable at the interior point
may be a pole. -/
theorem TubePsh.chord (hu : TubePsh T L P u) (hL : 0 < L)
    {x y : Fin p → ℝ} (hx : Inside T x) (hy : Inside T y)
    {A B : ℝ} (ha : SliceBound u x A) (hb : SliceBound u y B)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    SliceBound u (mix θ x y) ((1 - θ) * A + θ * B + 2 * P / L) := by
  obtain ⟨hn, φ, hφ, hv⟩ := hu
  intro z hz hw
  let d := shift q (y - x)
  let f := fun w : ℂ => z + (w - (θ : ℂ)) • d
  have hf (w : ℂ) : f w = (z - (θ : ℂ) • d) + w • d := by
    dsimp [f]
    rw [sub_smul]; abel
  have hr (w : ℂ) : radial (f w) = mix w.re x y := radial_affine hz w
  have hw' (w : ℂ) : ‖(f w).2‖ ≤ 1/4 := by simpa [f, d, shift] using hw
  have hfU (w : ℂ) (h : w ∈ unitStrip) : f w ∈ tube p q T :=
    (hx.mix hy h).mem_tube (hr w) (hw' w)
  let v := fun w : ℂ => u (f w) + ((φ (f w) / L : ℝ) : EReal)
  have hp : PlurisubharmonicOn v unitStrip := by
    have hc := hv.comp_affine (ContinuousLinearMap.toSpanSingleton ℂ d) (z - (θ : ℂ) • d)
    have he : f = fun w => (z - (θ : ℂ) • d) + (ContinuousLinearMap.toSpanSingleton ℂ d) w :=
      funext hf
    dsimp only [v]; rw [he]
    apply hc.mono
    intro w h
    change z - (θ : ℂ) • d + w • d ∈ tube p q T
    rw [← hf w]
    exact hfU w h
  have hle (w : ℂ) (h : w ∈ unitStrip) {D : ℝ} (hd : u (f w) ≤ (D : EReal)) :
      v w ≤ ((D + P / L : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add hd (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (le_trans (le_abs_self _) (hφ _ (hfU w h))) hL.le))
  have hch := psh_strip_chord (A := A + P / L) (B := B + P / L) (M := 0 + P / L) hp
    (fun w h => hle w h (by simpa using hn _ (hfU w h)))
    (fun w e => hle w (show w.re ∈ Icc (0 : ℝ) 1 by simp [e])
      (ha _ (by rw [hr, e]; ext; simp [mix]) (hw' w)))
    (fun w e => hle w (show w.re ∈ Icc (0 : ℝ) 1 by simp [e])
      (hb _ (by rw [hr, e]; ext; simp [mix]) (hw' w))) hθ
  have he : f (θ : ℂ) = z := by simp [f]
  dsimp only [v] at hch
  rw [he] at hch
  have hlow := div_le_div_of_nonneg_right
    (abs_le.mp (hφ z ((hx.mix hy hθ).mem_tube hz hw))).1 hL.le
  apply le_trans ((EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).mpr hch)
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  simp only [div_eq_mul_inv] at hlow ⊢
  linarith

/-- A single point with a prescribed lower bound in a chart forces
a comparable lower bound at one of its vertices. This also applies
to the high point supplied by the signed integral argument. -/
theorem TubePsh.vertex_of_lower (hu : TubePsh T L P u) (hP : 0 ≤ P) (hL : 1 ≤ L)
    (hT : (p : ℝ) + 1 ≤ T) {x : Fin p → ℝ} (hx : Inside T x)
    (h : SlicePoint u x (-H)) :
    ∃ i : Option (Fin p), SlicePoint u (vertex T i) (-(2 * (p + 1 : ℝ) * (2 * P + (H + 1)))) := by
  obtain ⟨i, y, hy, he⟩ := exists_vertex_comparison hx hT
  refine ⟨i, slicePoint_of_not_bound fun hn => ?_⟩
  have hd : 0 < 2 * (p + 1 : ℝ) := by positivity
  have hθ : 1 / (2 * (p + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) p])⟩
  have hch := hu.chord (by linarith) hy (vertex_inside hT i) (hu.zero_bound hy) hn hθ
  rw [he] at hch
  have he' := h.le_bound hch
  rw [mul_zero, zero_add, mul_neg, ← mul_assoc, div_mul_cancel₀ _ hd.ne'] at he'
  linarith [div_le_self (by positivity : 0 ≤ 2 * P) hL]

/-- One large value in the tube gives a large value on a vertex. This is
the depth reduction in Lemma 2.3, including the zero-dimensional simplex. -/
theorem TubePsh.vertex_of_point (hu : TubePsh T L P u) (hP : 0 ≤ P) (hL : 1 ≤ L)
    (hT : (p : ℝ) + 1 ≤ T) {x : Fin p → ℝ} (hx : Inside T x)
    (h : SlicePoint u x (-1)) :
    ∃ i : Option (Fin p), SlicePoint u (vertex T i) (-(2 * (p + 1 : ℝ) * (2 * P + 2))) := by
  simpa only [one_add_one_eq_two] using hu.vertex_of_lower hP hL hT hx h

/-- If a vertex has height at most `b ∈ [-H,0]`, then on any fixed collar
of that component the upper bound deteriorates by only `O(1/L)`.
This estimate is needed before applying a ball chain based at that height. -/
theorem TubePsh.collar_bound (hu : TubePsh T L P u)
    (hc : 0 ≤ C) (hL : 2 * (p * C + 1) ≤ L) (hT : L / 2 ≤ T - (p + 1 : ℝ))
    {i : Option (Fin p)} (hB : SliceBound u (vertex T i) b) (hb : -H ≤ b)
    {x : Fin p → ℝ} (hx : Inside T x) (hi : ∀ j, j ≠ i → depth T x j ≤ C) :
    SliceBound u x (b + (2 * (p * C + 1) * H + 2 * P) / L) := by
  have hpos : 0 < 2 * (p * C + 1) := by positivity
  have hL' := hpos.trans_le hL
  obtain ⟨y, hy, he⟩ := collar_comparison hx hc hi hL' hT
  have hθ : 1 - 2 * (p * C + 1) / L ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hL').mpr hL), sub_le_self _ (by positivity)⟩
  have hch := hu.chord hL' hy (vertex_inside (by linarith) i) (hu.zero_bound hy) hB hθ
  rw [he] at hch
  intro z hz hw
  apply le_trans (hch z hz hw)
  rw [EReal.coe_le_coe_iff]
  have hx' := mul_le_mul_of_nonneg_left hb hpos.le
  field_simp
  linarith

/-- From one point within `D/L` of a vertex height at a *fixed interior*
distance from that vertex, obtain a point above a uniform lower bound on
every slice. This gives a direct approach to Lemma 2.6 on the original chart. -/
theorem TubePsh.all_slices_of_collar (hu : TubePsh T L P u)
    (hL : 2 * (p * 8 + 1 : ℝ) ≤ L) (hT : L / 2 ≤ T - (p + 1 : ℝ)) (ht : T ≤ 2 * L)
    {i : Option (Fin p)} (hB : SliceBound u (vertex T i) b) (hb : -H ≤ b)
    {x : Fin p → ℝ} (hx : ∀ j, 2 ≤ depth T x j) (hi : ∀ j, j ≠ i → depth T x j ≤ 4)
    {D : ℝ} (h : SlicePoint u x (b - D / L)) (hH : 0 ≤ H) (hP : 0 ≤ P)
    {r : Fin p → ℝ} (hr : Inside T r) :
    SlicePoint u r (-(H + 2 * (D + (2 * (p * 8 + 1) * H + 2 * P) + 2 * P) + 1)) := by
  have hl : 1 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hpos : 0 < L := by linarith
  obtain ⟨y, hy, hiy, he⟩ := extrapolate_from_collar hx hi hr hl ht
  have hby := hu.collar_bound (by norm_num : (0 : ℝ) ≤ 8) hL hT hB hb hy hiy
  apply slicePoint_of_not_bound
  intro hn
  have hθ : 1 / (2 * L) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr (by linarith)⟩
  have hch := hu.chord hpos hy hr hby hn hθ
  rw [he] at hch
  have hlo := h.le_bound hch
  set J := 2 * (p * 8 + 1 : ℝ) * H + 2 * P
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hdecr : (1 - 1 / (2 * L)) * (b + J / L) ≤
      (1 - 1 / (2 * L)) * b + J / L := by
    rw [mul_add]
    exact add_le_add_right (mul_le_of_le_one_left (by positivity) (sub_le_self _ hθ.1)) _
  have hcontra := hlo.trans (add_le_add_left (add_le_add_left hdecr _) _)
  field_simp at hcontra
  linarith

end UniformSkoda
