module

public import UniformSkoda.Examples.Cubic.FormFormula

/-!
# Generation of two-forms in the three affine presentations

With one of the first two coordinates fixed to one, differentiate
the cubic and wedge it with each of the remaining coordinate
differentials. This avoids dividing by either coordinate. With the
last coordinate fixed to one, the form simplifies to 3 dx ∧ dy.
-/

public section
noncomputable section

open KaehlerDifferential Set

namespace UniformSkoda.Examples.Cubic.Form

variable {A : Type*} [CommRing A] [Algebra ℂ A] {t x y r : A}

/-- On 1 + x³ = t y³, every basic two-form is a multiple of
dt ∧ (y dx − x dy), including on the loci x = 0 and y = 0. -/
theorem cross_identities (h : 1 + x ^ 3 = t * y ^ 3) :
    pair t x = (t * y ^ 2) • cross t x y ∧
    pair t y = x ^ 2 • cross t x y ∧
    (3 : A) • pair x y = y ^ 3 • cross t x y := by
  have hd := differential (x := 1) (by simpa only [one_pow] using h :
    (1 : A) ^ 3 + x ^ 3 = t * y ^ 3)
  rw [pair_one_right, smul_zero, zero_add] at hd
  unfold cross
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := module) h • pair t x - x • hd
  · linear_combination (norm := module) h • pair t y - y • hd
  · have hx := congrArg (fun a => pair a x) h
    have hy := congrArg (fun a => pair a y) h
    simp only [pair_add, pair_one, pair_cube, pair_mul, pair_self,
      pair_flip y x, smul_zero, zero_add] at hx hy
    linear_combination (norm := module) y • hx - x • hy + h • ((3 : A) • pair x y)

theorem generates_cross {ω : Two A} (h : 1 + x ^ 3 = t * y ^ 3)
    (hs : Submodule.span A (D ℂ A '' {t, x, y}) = ⊤)
    (hw : cross t x y ∈ Submodule.span A {ω}) : Submodule.span A {ω} = ⊤ := by
  obtain ⟨hx, hy, he⟩ := cross_identities h
  apply generates_of_three hs
  · rw [hx]
    exact Submodule.smul_mem _ _ hw
  · rw [hy]
    exact Submodule.smul_mem _ _ hw
  · apply (Submodule.smul_mem_iff_of_isUnit _ (three_unit A)).mp
    rw [he]
    exact Submodule.smul_mem _ _ hw

/-- The two mixed wedges with dt are multiples of the wedge of the coordinate
differentials in the chart z = 1. -/
theorem plane_identities (h : x ^ 3 + y ^ 3 = t) :
    pair t x = -((3 : A) • y ^ 2 • pair x y) ∧
    pair t y = (3 : A) • x ^ 2 • pair x y := by
  rw [← h, pair_add, pair_add, pair_cube, pair_cube, pair_cube, pair_cube,
    pair_self, pair_self, pair_flip y x]
  simp

/-- On x³ + y³ = t the expression (x dt ∧ dy − y dt ∧ dx)/t is
exactly three times dx ∧ dy. -/
theorem plane_formula (h : x ^ 3 + y ^ 3 = t) (hr : t * r = 1) :
    r • cross t y x = (3 : A) • pair x y := by
  obtain ⟨hx, hy⟩ := plane_identities h
  rw [cross, hx, hy]
  calc
    _ = (t * r) • (3 : A) • pair x y := by rw [← h]; module
    _ = _ := by rw [hr, one_smul]

theorem generates_plane (h : x ^ 3 + y ^ 3 = t) (hr : t * r = 1)
    (hs : Submodule.span A (D ℂ A '' {t, x, y}) = ⊤) :
    Submodule.span A {r • cross t y x} = ⊤ := by
  rw [plane_formula h hr]
  obtain ⟨hx, hy⟩ := plane_identities h
  have he : pair x y ∈ Submodule.span A {(3 : A) • pair x y} :=
    (Submodule.smul_mem_iff_of_isUnit _ (three_unit A)).mp
      (Submodule.mem_span_singleton_self _)
  apply generates_of_three hs _ _ he
  · rw [hx]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ he))
  · rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ he)

end UniformSkoda.Examples.Cubic.Form
