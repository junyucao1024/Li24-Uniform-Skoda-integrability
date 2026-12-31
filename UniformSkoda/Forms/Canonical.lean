module

public import UniformSkoda.Forms.Coefficient
public import UniformSkoda.Reduction.Inverse
public import UniformSkoda.WeightedGraphDensity
public import UniformSkoda.TransportFamily

/-!
# Trivializing top forms and their fibre measures

Li, §1, equations (1) and (2). Write the family as a closed subset `S`
of a smooth complex ambient manifold `M`. Over the puncture an intrinsic
top form is given in ambient frames by finite sums of wedges of exact
differentials. A power of the parameter clears denominators in a frame.
The compatibility and nonvanishing conditions are tested on full-rank
holomorphic parametrizations of the original smooth locus.

The unnormalized volume is specified in ordinary coordinates on this
locus. On a graph over the last `d - 1` coordinates its density is the
squared norm of the top coefficient divided by the squared norm of the
first partial derivative of the parameter. This is exactly the local
meaning of `Ω = dt ∧ Ωₜ`, with the common dimension factor of Lebesgue
volume omitted. There is no normal-crossings chart in these definitions.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace UniformSkoda

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d p q : ℕ}

/-- An ambient holomorphic parametrization with injective differential,
expressed by a local holomorphic left inverse. -/
@[expose] def ParametrizesAt (M : AnalyticManifold.{u} ℂ E) {S : Set M}
    (f : Ambient p q → S) (w : Ambient p q) : Prop :=
  ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω (Subtype.val ∘ f) w ∧
    Reduction.HasAnalyticLeftInverseAt (Ambient p q) E (Subtype.val ∘ f) w

/-- A nowhere-vanishing top form on the punctured family of total
dimension `d`. On the neighbourhood of `x` its expression is the finite
sum `patch x` with a power of the parameter in the denominator. -/
structure CanonicalForm (M : AnalyticManifold.{u} ℂ E) (S : Set M) (t : M → ℂ) (d : ℕ) where
  /-- Ambient frame neighbourhood of each point of the closure. -/
  domain : S → Set M
  isOpen : ∀ x, IsOpen (domain x)
  mem : ∀ x, x.val ∈ domain x
  /-- The expression for the form on each frame. -/
  patch : S → FormPatch M d
  analytic_a : ∀ x i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω ((patch x).a i) (domain x)
  analytic_coord : ∀ x i,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin d → ℂ) ω ((patch x).coord i) (domain x)
  compatible : ∀ x y, ∀ {p q : ℕ} (h : p + q + 1 = d) (f : Ambient p q → S) w,
    ParametrizesAt M f w → t (f w) ≠ 0 → (f w).val ∈ domain x → (f w).val ∈ domain y →
    (patch x).coefficient t h (Subtype.val ∘ f) w =
      (patch y).coefficient t h (Subtype.val ∘ f) w
  nowhere_zero : ∀ x, ∀ {p q : ℕ} (h : p + q + 1 = d) (f : Ambient p q → S) w,
    ParametrizesAt M f w → t (f w) ≠ 0 → (f w).val ∈ domain x →
    (patch x).coefficient t h (Subtype.val ∘ f) w ≠ 0

namespace CanonicalForm

variable (Ω : CanonicalForm M S t d)

/-- Intrinsic coefficient in the ordered coordinates of a parametrization. -/
@[expose] def coefficient (h : p + q + 1 = d) (f : Ambient p q → S) (w : Ambient p q) : ℂ :=
  (Ω.patch (f w)).coefficient t h (Subtype.val ∘ f) w

theorem coefficient_eq (h : p + q + 1 = d) (f : Ambient p q → S) {w : Ambient p q}
    (hf : ParametrizesAt M f w) (ht : t (f w) ≠ 0) {x : S} (hx : (f w).val ∈ Ω.domain x) :
    Ω.coefficient h f w = (Ω.patch x).coefficient t h (Subtype.val ∘ f) w :=
  Ω.compatible _ _ h _ _ hf ht (Ω.mem _) hx

theorem coefficient_ne (h : p + q + 1 = d) (f : Ambient p q → S) {w : Ambient p q}
    (hf : ParametrizesAt M f w) (ht : t (f w) ≠ 0) : Ω.coefficient h f w ≠ 0 :=
  Ω.nowhere_zero _ h _ _ hf ht (Ω.mem _)

/-- Local coefficient of the relative measure on the smooth fibre, in
every holomorphic coordinate system on the punctured family. -/
@[expose] def IsVolumeAt [MeasurableSpace S] (s : ℂ) (ν : Measure S) : Prop :=
  ν ((fun y : S => t y) ⁻¹' {s})ᶜ = 0 ∧
  ∀ {p q : ℕ} (h : p + q + 1 = d) (f : Ambient p q → S) (V : Set (Ambient p q)),
    IsOpen V → InjOn f V → (∀ w ∈ V, ParametrizesAt M f w ∧ t (f w) ≠ 0) →
      GraphDensityAt ν (fun y : S => t y) s f V (Ω.coefficient h f)

/-- Unnormalized fibre volumes of the prescribed top form for all
sufficiently small nonzero parameters. -/
@[expose] def IsVolume [MeasurableSpace S] (ν : ℂ → Measure S) : Prop :=
  ∀ᶠ s in 𝓝[≠] (0 : ℂ), Ω.IsVolumeAt s (ν s)

end CanonicalForm

/-- Holomorphic homogeneous coordinates of the fixed polarization in an
ambient neighbourhood of each point. This holds for a closed family in
a product with projective space by choosing any nonzero component. -/
@[expose] def FSFamily.HasFrames (M : AnalyticManifold.{u} ℂ E) {S : Set M}
    (A : FSFamily S) : Prop :=
  ∀ y : S, ∃ U : Set M, IsOpen U ∧ y.val ∈ U ∧ ∃ v : M → Fin A.n → ℂ,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin A.n → ℂ) ω v U ∧
    (∀ z ∈ U, v z ≠ 0) ∧
    (∀ z : S, z.val ∈ U → ∃ h : v z ≠ 0, Projectivization.mk ℂ (v z) h = A.point z)

end UniformSkoda
