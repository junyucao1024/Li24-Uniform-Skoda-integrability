module

public import UniformSkoda.Forms.Canonical
public import UniformSkoda.Forms.Gluing
public import UniformSkoda.WeightedFlatten

/-!
# Graph coordinates for the relative top form

Li §1, (1) and (2). These are the graph tests appearing in
`CanonicalForm.IsVolumeAt`, with the required ambient parametrization.
The coefficient of the total form varies continuously because at each
point a single analytic expression represents it on a neighbourhood.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace UniformSkoda

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d p q n : ℕ} {s : ℂ}

/-- A graph of the smooth fibre over the independent coordinates in
an ambient parametrization. The base derivative is taken in the first
(dependent) coordinate. -/
structure GraphChart (M : AnalyticManifold.{u} ℂ E) (S : Set M) (t : M → ℂ) (n : ℕ) (s : ℂ) where
  /-- Number of independent coordinates in the first block. -/
  p : ℕ
  /-- Number of coordinates in the second block. -/
  q : ℕ
  dim : p + q = n
  /-- Total-space parametrization over the punctured base. -/
  f : Ambient p q → S
  /-- Domain of the parametrization. -/
  V : Set (Ambient p q)
  isOpen_V : IsOpen V
  inj : InjOn f V
  param : ∀ w ∈ V, ParametrizesAt M f w ∧ t (f w) ≠ 0
  analytic : ContDiffOn ℂ ω (fun w => t (f w)) V
  /-- Domain of the graph. -/
  U : Set (LogSpace p q)
  isOpen_U : IsOpen U
  /-- Parametrization of the fibre in the ambient chart. -/
  σ : LogSpace p q → Ambient p q
  diff : DifferentiableOn ℂ σ U
  maps : MapsTo σ U V
  proj : ∀ z ∈ U, independentProjection (σ z) = z
  base : ∀ z ∈ U, t (f (σ z)) = s
  partial_ne : ∀ z ∈ U, basePartial (fun y : S => t y) f (σ z) ≠ 0

/-- Pulling the ambient parameter back by a holomorphic parametrization
gives analytic coordinates for the base map. -/
theorem contDiffOn_parametrized_base (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    {f : Ambient p q → S} {V : Set (Ambient p q)}
    (hf : ∀ w ∈ V, ParametrizesAt M f w ∧ t (f w) ≠ 0) :
    ContDiffOn ℂ ω (fun w => t (f w)) V := by
  intro w hw
  exact (contMDiffAt_iff_contDiffAt.mp ((ht _).comp w (hf w hw).1.1)).contDiffWithinAt

theorem ParametrizesAt.continuousAt {f : Ambient p q → S} {w : Ambient p q}
    (hf : ParametrizesAt M f w) : ContinuousAt f w :=
  IsInducing.subtypeVal.continuousAt_iff.mpr hf.1.continuousAt

/-- Each fixed patch gives an analytic numerator at points of its domain. -/
theorem CanonicalForm.analyticAt_patch_numerator (Ω : CanonicalForm M S t d)
    (h : p + q + 1 = d) {f : Ambient p q → S} {w : Ambient p q} (hf : ParametrizesAt M f w)
    {x : S} (hx : (f w).val ∈ Ω.domain x) :
    AnalyticAt ℂ ((Ω.patch x).numerator h (Subtype.val ∘ f)) w := by
  refine (Ω.patch x).analyticOnNhd_numerator h (Subtype.val ∘ f) (U := {w}) ?_ ?_ w
    (mem_singleton _)
  · rintro i _ (rfl : _ = w)
    have ha := (Ω.analytic_a x i).contMDiffAt ((Ω.isOpen x).mem_nhds hx)
    exact (contMDiffAt_iff_contDiffAt.mp (ha.comp (f := Subtype.val ∘ f) _ hf.1)).analyticAt
  · rintro i _ (rfl : _ = w)
    have hc := (Ω.analytic_coord x i).contMDiffAt ((Ω.isOpen x).mem_nhds hx)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (f := Subtype.val ∘ f) _ hf.1)).analyticAt

/-- Continuity of the coefficient across changes of frame. -/
theorem CanonicalForm.continuousOn_coefficient (Ω : CanonicalForm M S t d)
    (h : p + q + 1 = d) {f : Ambient p q → S} {V : Set (Ambient p q)}
    (hV : IsOpen V) (hf : ∀ w ∈ V, ParametrizesAt M f w ∧ t (f w) ≠ 0)
    (ht : ContinuousOn (fun w => t (f w)) V) : ContinuousOn (Ω.coefficient h f) V := by
  intro w hw
  have ha := Ω.analyticAt_patch_numerator h (hf w hw).1 (Ω.mem (f w))
  have hc : ContinuousAt ((Ω.patch (f w)).coefficient t h (Subtype.val ∘ f)) w :=
    ha.continuousAt.div ((ht.continuousAt (hV.mem_nhds hw)).pow _)
      (pow_ne_zero _ (hf w hw).2)
  apply ContinuousAt.continuousWithinAt
  refine hc.congr ?_
  filter_upwards [hV.eventually_mem hw, (hf w hw).1.1.continuousAt.eventually
    ((Ω.isOpen _).eventually_mem (Ω.mem (f w)))] with z hz hx
  exact (Ω.coefficient_eq h f (hf z hz).1 (hf z hz).2 hx).symm

namespace GraphChart

variable (D : GraphChart M S t n s)

theorem continuousOn_f : ContinuousOn D.f D.V :=
  fun w hw => (D.param w hw).1.continuousAt.continuousWithinAt

theorem injOn_σ : InjOn D.σ D.U :=
  (show LeftInvOn independentProjection D.σ D.U from fun _ => D.proj _).injOn

theorem injOn_graph : InjOn (D.f ∘ D.σ) D.U := D.inj.comp D.injOn_σ D.maps

theorem continuousOn_graph : ContinuousOn (D.f ∘ D.σ) D.U :=
  D.continuousOn_f.comp D.diff.continuousOn D.maps

theorem dim_succ : D.p + D.q + 1 = n + 1 := congrArg (· + 1) D.dim

/-- Coefficient of the relative form on the fibre, in graph coordinates. -/
@[expose] def relative (Ω : CanonicalForm M S t (n + 1)) (z : LogSpace D.p D.q) : ℂ :=
  Ω.coefficient D.dim_succ D.f (D.σ z) /
    basePartial (fun y : S => t y) D.f (D.σ z)

theorem relative_ne (Ω : CanonicalForm M S t (n + 1)) {z} (hz : z ∈ D.U) :
    D.relative Ω z ≠ 0 :=
  div_ne_zero (Ω.coefficient_ne D.dim_succ D.f (D.param _ (D.maps hz)).1 (D.param _ (D.maps hz)).2)
    (D.partial_ne z hz)

end GraphChart
end UniformSkoda
