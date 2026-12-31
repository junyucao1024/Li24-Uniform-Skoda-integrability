module

public import UniformSkoda.LogDomain
import Mathlib.Tactic

/-!
# Elementary geometry of the logarithmic simplex

The section `depth ≥ 1` of the fibre equation has a vertex for each
component. The estimates below also work in dimension zero. They implement
the short chord argument used for Lemmas 2.3 and 2.6.
-/

public section

noncomputable section
open Set MeasureTheory

namespace UniformSkoda

variable {p q : ℕ} {T L : ℝ}

/-- Haar property of product Lebesgue measure in logarithmic coordinates. -/
theorem logSpace_haar (p q : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (LogSpace p q)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin p → ℂ)) (volume : Measure (Fin q → ℂ))

@[simp] theorem depth_none (r : Fin p → ℝ) :
    depth T r none = T - ∑ j, r j := rfl

@[simp] theorem depth_some (r : Fin p → ℝ) (j : Fin p) :
    depth T r (some j) = r j := rfl

theorem sum_depth (T : ℝ) (r : Fin p → ℝ) : ∑ j, depth T r j = T := by
  simp [Fintype.sum_option]

/-- The truncated simplex retains a margin from all chart faces. -/
@[expose] def Inside (T : ℝ) (r : Fin p → ℝ) : Prop :=
  ∀ i, 1 ≤ depth T r i

/-- Real log-coordinates of the vertex associated to component `i`. -/
@[expose] def vertex (T : ℝ) (i : Option (Fin p)) : Fin p → ℝ :=
  fun j => 1 + if some j = i then T - (p + 1 : ℝ) else 0

theorem depth_vertex (T : ℝ) (i j : Option (Fin p)) :
    depth T (vertex T i) j = 1 + if j = i then T - (p + 1 : ℝ) else 0 := by
  cases j with
  | some k => rfl
  | none =>
    cases i with
    | none => simp [vertex]; ring
    | some k => simp [vertex, Finset.sum_add_distrib]; ring

theorem vertex_inside (hT : (p : ℝ) + 1 ≤ T) (i : Option (Fin p)) :
    Inside T (vertex T i) := by
  intro j
  rw [depth_vertex]
  split <;> linarith

theorem depth_le_total {r : Fin p → ℝ} (h : Inside T r) (i : Option (Fin p)) :
    depth T r i ≤ T := by
  conv_rhs => rw [← sum_depth T r]
  exact Finset.single_le_sum (f := depth T r)
    (fun j _ => le_trans zero_le_one (h j)) (Finset.mem_univ i)

/-- At bounded distance from a vertex, the remaining coordinate accounts for
all but a bounded part of the depth. -/
theorem depth_ge_of_ne_le {r : Fin p → ℝ} {i : Option (Fin p)} {C : ℝ}
    (h : ∀ j, j ≠ i → depth T r j ≤ C) :
    T - p * C ≤ depth T r i := by
  have e := Finset.sum_le_card_nsmul (Finset.univ.erase i) (depth T r) C
    (fun j hj => h j (Finset.mem_erase.mp hj).1)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sum_depth,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at e
  linarith

/-- An affine combination in the independent logarithmic variables. -/
@[expose] def mix (θ : ℝ) (r s : Fin p → ℝ) : Fin p → ℝ :=
  fun j => (1 - θ) * r j + θ * s j

theorem depth_mix (T θ : ℝ) (r s : Fin p → ℝ) (i : Option (Fin p)) :
    depth T (mix θ r s) i = (1 - θ) * depth T r i + θ * depth T s i := by
  cases i with
  | some j => rfl
  | none =>
    simp only [depth_none, mix, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

theorem Inside.mix {r s : Fin p → ℝ} (hr : Inside T r) (hs : Inside T s)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : Inside T (UniformSkoda.mix θ r s) := by
  intro i
  rw [depth_mix]
  nlinarith [mul_le_mul_of_nonneg_left (hr i) (sub_nonneg.mpr hθ.2),
    mul_le_mul_of_nonneg_left (hs i) hθ.1]

/-- For prescribed `x, s, θ`, solve `x = (1-θ)y + θs` on the affine hyperplane. -/
theorem exists_complement (T : ℝ) (x s : Fin p → ℝ) {θ : ℝ} (hθ : θ < 1) :
    ∃ y : Fin p → ℝ, mix θ y s = x ∧
      ∀ j, (1 - θ) * depth T y j = depth T x j - θ * depth T s j := by
  let y : Fin p → ℝ := fun j => (x j - θ * s j) / (1 - θ)
  have h : mix θ y s = x := by
    ext j
    simp only [mix, y, mul_div_cancel₀ _ (sub_pos.mpr hθ).ne', sub_add_cancel]
  refine ⟨y, h, fun j => ?_⟩
  have e := depth_mix T θ y s j
  rw [h] at e
  linarith

/-- A slice may be compared to one vertex with any weight up to its
barycentric coordinate, without using a division by the simplex size. -/
theorem complement_vertex {x : Fin p → ℝ} (hx : Inside T x)
    {i : Option (Fin p)} {θ : ℝ} (hθ : θ < 1)
    (hi : 1 + θ * (T - (p + 1 : ℝ)) ≤ depth T x i) :
    ∃ y : Fin p → ℝ, Inside T y ∧ mix θ y (vertex T i) = x := by
  obtain ⟨y, hy, h⟩ := exists_complement T x (vertex T i) hθ
  refine ⟨y, fun j => ?_, hy⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hθ)
  rw [h, depth_vertex]
  split
  · subst j; linarith
  · linarith [hx j]

/-- A vertex receiving a fixed positive coefficient exists uniformly in T.
We use half the mean coefficient to handle `p = 0` as well. -/
theorem exists_vertex_comparison {x : Fin p → ℝ} (hx : Inside T x)
    (hT : (p : ℝ) + 1 ≤ T) :
    ∃ (i : Option (Fin p)) (y : Fin p → ℝ), Inside T y ∧
      mix (1 / (2 * (p + 1 : ℝ))) y (vertex T i) = x := by
  let d := (p : ℝ) + 1
  have hd : 1 ≤ d := by dsimp [d]; simp
  have h0 : 0 < d := by linarith
  have hsum : (∑ _i : Option (Fin p), (1 + 1 / (2 * d) * (T - d))) ≤
      ∑ i, depth T x i := by
    rw [sum_depth, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    change d * (1 + 1 / (2 * d) * (T - d)) ≤ T
    have he : d * (1 + 1 / (2 * d) * (T - d)) = (T + d) / 2 := by
      field_simp; ring
    rw [he]
    change d ≤ T at hT
    linarith
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨i, complement_vertex hx ((div_lt_one (by positivity : 0 < 2 * d)).mpr
    (by linarith)) hi⟩

/-- Near vertex `i`, a fixed bound on all other depths gives a vertex
coefficient at least `1 - 2(p C + 1)/L`. -/
theorem collar_comparison {x : Fin p → ℝ} (hx : Inside T x)
    {i : Option (Fin p)} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j, j ≠ i → depth T x j ≤ C)
    (hL : 0 < L) (hT : L / 2 ≤ T - (p + 1 : ℝ)) :
    ∃ y : Fin p → ℝ, Inside T y ∧
      mix (1 - 2 * (p * C + 1) / L) y (vertex T i) = x := by
  have hp : 0 < 2 * (p * C + 1) / L := by positivity
  apply complement_vertex hx (sub_lt_self _ hp)
  have hsize := mul_le_mul_of_nonneg_left hT hp.le
  have he : 2 * (p * C + 1) / L * (L / 2) = p * C + 1 := by field_simp
  rw [he] at hsize
  linarith [depth_ge_of_ne_le h, Nat.cast_nonneg (α := ℝ) p]

/-- Extrapolation along a short chord in the proof of Lemma 2.6.
The starting slice has depths at least two and is within bounded distance
of vertex `i`. Its opposite endpoint remains near the same vertex. -/
theorem extrapolate_from_collar {x r : Fin p → ℝ} {i : Option (Fin p)}
    (hx : ∀ j, 2 ≤ depth T x j) (hi : ∀ j, j ≠ i → depth T x j ≤ 4)
    (hr : Inside T r) (hL : 1 ≤ L) (hT : T ≤ 2 * L) :
    ∃ y : Fin p → ℝ, Inside T y ∧ (∀ j, j ≠ i → depth T y j ≤ 8) ∧
      mix (1 / (2 * L)) y r = x := by
  have hpos : 0 < 2 * L := by linarith
  have hθ : 1 / (2 * L) ≤ 1 / 2 := (div_le_iff₀ hpos).mpr (by linarith)
  have hθ' : 0 ≤ 1 / (2 * L) := by positivity
  obtain ⟨y, hy, h⟩ := exists_complement T x r
    (show 1 / (2 * L) < 1 by linarith)
  refine ⟨y, fun j => ?_, fun j hj => ?_, hy⟩
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 - 1 / (2 * L))
    rw [h]
    have hle := mul_le_mul_of_nonneg_left ((depth_le_total hr j).trans hT) hθ'
    rw [div_mul_cancel₀ _ hpos.ne'] at hle
    linarith [hx j]
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 - 1 / (2 * L))
    rw [h]
    linarith [hi j hj, mul_le_mul_of_nonneg_left (hr j) hθ']

end UniformSkoda
