module

public import UniformSkoda.Toroidal.Projector

/-!
# Local divisor equations and a projective graph

The cutoffs allow a single compact target for local projective maps.
Holomorphic coordinates will always be recovered inside one row, so the
cutoff cancels from every holomorphic coordinate.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open MatrixBox

/-- A finite system of local equations. Outside the support of a row
its contribution to the homogeneous vector is zero. -/
structure Frames (X B : Type*) [TopologicalSpace X] {r : ℕ} (w : Weight r) where
  π : X → ℂ
  continuous : Continuous π
  f : B → X → Tuple r
  ρ : B → X → ℂ
  unit : B → B → X → Tuple r
  cutoff : ∀ b, Continuous (ρ b)
  regular : ∀ b x, ρ b x ≠ 0 → ContinuousAt (f b) x
  equation : ∀ b x, ρ b x ≠ 0 → w.prod (f b x) = π x
  change : ∀ b c x, ρ b x ≠ 0 → ρ c x ≠ 0 → ∀ τ,
    input (f c x) τ = unit b c x * input (f b x) τ
  unit_ne : ∀ b c x, ρ b x ≠ 0 → ρ c x ≠ 0 → ∀ i, unit b c x i ≠ 0
  refl : ∀ b x, ρ b x ≠ 0 → unit b b x = 1
  transition : ∀ b c (a : Word r) x, ρ b x ≠ 0 →
    ContinuousAt (fun y => ρ c y * charVal (unit b c y) a) x

variable {X B : Type*} [TopologicalSpace X] {r M : ℕ} {w : Weight r}

namespace Frames

variable (F : Frames X B w) (D : Cells w M) [Fintype B]

@[expose] def domain : Set X := {x | ∃ b, F.ρ b x ≠ 0}

omit [Fintype B] in
theorem eventually_good {b : B} {x : X} (hx : F.ρ b x ≠ 0) :
    ∀ᶠ y in 𝓝 x, F.ρ b y ≠ 0 := (F.cutoff b).continuousAt.eventually_ne hx

omit [Fintype B] in
theorem open_domain : IsOpen F.domain := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨b,hb⟩
  exact (F.eventually_good hb).mono fun _ h => ⟨b,h⟩

abbrev Index (B : Type*) (D : Cells w M) := B × D.Section
abbrev Target (X B : Type*) (D : Cells w M) := X × ℂ × MatrixBox (Index B D)

@[expose] def homogeneous (x : X) (τ : ℂ) : Index B D → ℂ :=
  fun k => F.ρ k.1 x * charVal (input (F.f k.1 x) τ) (D.word k.2)

@[expose] def embed (x : X) (τ : ℂ) : Target X B D :=
  (x,τ,line (F.homogeneous D x τ))

@[expose] def locus : Set (Target X B D) :=
  {p | p.1 ∈ F.domain ∧ p.2.1 ≠ 0 ∧ F.π p.1 = p.2.1 ^ M ∧
    p = F.embed D p.1 p.2.1}

@[expose] def total : Set (Target X B D) :=
  {p | p.1 ∈ F.domain ∧ p ∈ closure (F.locus D)}

abbrev Space := ↥(F.total D)

variable (b : B) (s : D.tops)

/-- A distinguished homogeneous index for each local affine chart. -/
@[expose] def key : Index B D := (b,⟨s,none⟩)

@[expose] def weight (c : B) (a : Word r) (x : X) : ℂ :=
  F.ρ c x * charVal (F.unit b c x) a

@[expose] def row (x : X) (y : D.Affine s) : Index B D → ℂ :=
  fun k => F.weight b k.1 (D.word k.2) x * D.ratio s y k.2

@[expose] def plot (x : X) (y : D.Affine s) : Target X B D :=
  (x,D.parameter s y,line (F.row D b s x y))

/-- The affine open where the chart coordinates can be read off. -/
@[expose] def patch : Set (Target X B D) :=
  {p | F.ρ b p.1 ≠ 0 ∧ p.2.2 (key D b s) (key D b s) ≠ 0}

@[expose] def readChart (p : Target X B D) : D.Affine s :=
  fun i => read (key D b s) p.2.2 (b,⟨s,some i⟩)

variable {b} {x : X} (hx : F.ρ b x ≠ 0)

omit [Fintype B] in
include hx in
theorem self_weight (a : Word r) : F.weight b b a x = F.ρ b x := by
  simp [weight,F.refl _ _ hx,charVal]

include hx in
omit [Fintype B] in
theorem row_key (y : D.Affine s) : F.row D b s x y (key D b s) = F.ρ b x := by
  simp [row,key,F.self_weight hx]

include hx in
omit [Fintype B] in
theorem row_ne (y : D.Affine s) : F.row D b s x y ≠ 0 :=
  fun h => hx ((F.row_key D s hx y).symm.trans (congrFun h _))

include hx in
theorem plot_mem (y : D.Affine s) : F.plot D b s x y ∈ F.patch D b s :=
  ⟨hx,(diag_iff _ _).mpr ((F.row_key D s hx y).trans_ne hx)⟩

include hx in
theorem read_plot (y : D.Affine s) : readChart D b s (F.plot D b s x y) = y := by
  ext1 i
  have hn := (F.row_key D s hx y).trans_ne hx
  rw [readChart,plot,read_line hn,F.row_key D s hx,row,F.self_weight hx,Cells.ratio_some,
    mul_div_cancel_left₀ _ hx]

include hx in
theorem plot_torus {τ : ℂ} (ht : τ ≠ 0) (he : F.π x = τ ^ M) :
    F.plot D b s x (D.torus s (input (F.f b x) τ)) = F.embed D x τ := by
  have hf := w.ne_of_prod (((F.equation b x hx).trans he).symm ▸
    pow_ne_zero M ht : w.prod (F.f b x) ≠ 0)
  let z := input (F.f b x) τ
  have hz : ∀ i, z i ≠ 0 := input_ne hf ht
  have h : F.homogeneous D x τ =
      charVal z (D.base s) • F.row D b s x (D.torus s z) := by
    ext1 k
    rw [homogeneous,Pi.smul_apply,smul_eq_mul,row,weight,D.ratio_torus s hz]
    by_cases hk : F.ρ k.1 x = 0
    · simp [hk]
    rw [F.change b k.1 x hx hk τ,charVal_mul]
    change _ * (_ * charVal z _) = _
    have hn := charVal_ne hz (D.base s)
    field_simp
  rw [plot,embed,h,scaling _ (charVal_ne hz _),D.parameter_torus s hz]
  exact rfl

end Frames

end UniformSkoda.Toroidal
