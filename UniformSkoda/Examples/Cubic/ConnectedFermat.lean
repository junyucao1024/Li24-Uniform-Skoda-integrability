module

public import UniformSkoda.Examples.Cubic.ConnectedPoints
public import Mathlib.Topology.Connected.PathConnected

/-!
# Paths on the affine Fermat cubic

On one of two halves of the curve the first cube has nonnegative real
part. We move the second coordinate radially to zero and take the principal
cubic root of the first cube, with a fixed phase correction. The same arcs
connect every pair of axis points on different axes.
-/

public section
noncomputable section

open Set

namespace UniformSkoda.Examples.Cubic

/-- The complex affine Fermat cubic. -/
@[expose] def fermat : Set (ℂ × ℂ) := {p | p.1 ^ 3 + p.2 ^ 3 = 1}

theorem thirdRoot_continuousAt {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt thirdRoot z := by
  apply Complex.continuousAt_cpow_const_of_re_pos (.inl hz)
  norm_num [Complex.inv_re]

private theorem radial_nonneg {y : ℂ} (hy : (y ^ 3).re ≤ 1) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (1 - ((s : ℂ) * y) ^ 3).re := by
  rw [mul_pow, ← Complex.ofReal_pow, Complex.sub_re, Complex.one_re,
    Complex.re_ofReal_mul, sub_nonneg]
  exact (mul_le_of_le_one_right (pow_nonneg hs.1 _) hy).trans (pow_le_one₀ hs.1 hs.2)

/-- An arc starting at a cube root of unity on the first axis. The closed
right half-plane includes zero, so the same formula also reaches the second
axis. -/
theorem fermat_radial {r y : ℂ} (hr : r ^ 3 = 1) (hy : (y ^ 3).re ≤ 1) :
    JoinedIn fermat (r, 0) (r * thirdRoot (1 - y ^ 3), y) := by
  let f : ℝ → ℂ × ℂ := fun s => (r * thirdRoot (1 - ((s : ℂ) * y) ^ 3), s * y)
  refine JoinedIn.ofLine (f := f) ?_ (by simp [f]) (by simp [f]) ?_
  · have h : Continuous (fun s : ℝ => 1 - ((s : ℂ) * y) ^ 3) := by fun_prop
    have hr' : ContinuousOn (fun s : ℝ => thirdRoot (1 - ((s : ℂ) * y) ^ 3)) unitInterval :=
      fun s hs => ((thirdRoot_continuousAt (radial_nonneg hy hs)).comp_of_eq h.continuousAt rfl).continuousWithinAt
    exact (continuousOn_const.mul hr').prodMk (by fun_prop)
  · rintro _ ⟨s, _, rfl⟩
    change (r * thirdRoot (1 - ((s : ℂ) * y) ^ 3)) ^ 3 + ((s : ℂ) * y) ^ 3 = 1
    rw [mul_pow r, hr, one_mul, thirdRoot_cube, sub_add_cancel]

theorem fermat_axes {r t : ℂ} (hr : r ^ 3 = 1) (ht : t ^ 3 = 1) :
    JoinedIn fermat (r, 0) (0, t) := by
  simpa [ht] using fermat_radial (y := t) hr (by simp [ht])

private theorem fermat_to_axis {x y : ℂ} (h : x ^ 3 + y ^ 3 = 1)
    (hx : 0 < (x ^ 3).re) :
    ∃ r : ℂ, r ^ 3 = 1 ∧ JoinedIn fermat (r, 0) (x, y) := by
  have hn : x ^ 3 ≠ 0 := by intro he; simp [he] at hx
  have hy : (y ^ 3).re ≤ 1 := by
    have he := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re] at he
    linarith
  let r := x / thirdRoot (x ^ 3)
  have hr : r ^ 3 = 1 := by simp [r, div_pow, div_self hn]
  refine ⟨r, hr, ?_⟩
  have he : 1 - y ^ 3 = x ^ 3 := (eq_sub_of_add_eq h).symm
  simpa only [he, r, div_mul_cancel₀ _ (thirdRoot_ne_zero hn)] using fermat_radial hr hy

private theorem swap_fermat : Prod.swap '' fermat ⊆ fermat := by
  rintro _ ⟨⟨x, y⟩, h, rfl⟩
  exact (add_comm (y ^ 3) (x ^ 3)).trans h

/-- Any point of the affine cubic can be joined to `(1, 0)` through axis
points using at most three arcs. -/
theorem pathConnected_fermat : IsPathConnected fermat := by
  have hone : (1 : ℂ) ^ 3 = 1 := one_pow _
  refine ⟨(1, 0), by simp [fermat], ?_⟩
  rintro ⟨x, y⟩ (h : x ^ 3 + y ^ 3 = 1)
  have hd : 0 < (x ^ 3).re ∨ 0 < (y ^ 3).re := by
    have he := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re] at he
    by_contra! hn
    linarith
  rcases hd with hx | hy
  · obtain ⟨r, hr, hγ⟩ := fermat_to_axis h hx
    exact (fermat_axes hone hone).trans ((fermat_axes hr hone).symm.trans hγ)
  · obtain ⟨r, hr, hγ⟩ := fermat_to_axis ((add_comm _ _).trans h) hy
    exact (fermat_axes hone hr).trans ((hγ.map continuous_swap.continuousOn).mono swap_fermat)

end UniformSkoda.Examples.Cubic
