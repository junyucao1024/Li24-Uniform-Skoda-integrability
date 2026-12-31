module

public import UniformSkoda.Intrinsic.Coefficient

/-!
# Local parametrizations of the punctured family

A chart in projective coordinates gives a chart with values in
the original scheme, and conversely. Only the values on the open
domain matter, including for the injectivity test.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {d a b : ℕ} {π : Z ⟶ (curve p).toScheme} {A : CurveChart s}
    {r : Ambient a b → ℂ} {x : Ambient a b → SchemePoint Z}
    {y : Ambient a b → Point d} {V : Set (Ambient a b)}

/-- A family of complex points over a punctured parameter chart. -/
@[expose] def OverChart (π : Z ⟶ (curve p).toScheme) (A : CurveChart s)
    (r : Ambient a b → ℂ) (x : Ambient a b → SchemePoint Z) (V : Set (Ambient a b)) : Prop :=
  ∀ z ∈ V, r z ∈ A.chart.source ∧ r z ≠ 0 ∧
    (x z).hom ≫ affineBase π = basePoint (A.chart (r z))

/-- Agreement with specified homogeneous coordinates on the open set. -/
@[expose] def InCoordinates (e : Z ⟶ Space ℂ d) (x : Ambient a b → SchemePoint Z)
    (y : Ambient a b → Point d) (V : Set (Ambient a b)) : Prop :=
  ∀ z ∈ V, (x z).hom ≫ e = point (AlgHom.id ℂ ℂ) (y z)

private theorem exists_extension {B C : Type*} {V : Set B} (hv : V.Nonempty)
    {P : B → C → Prop} (h : ∀ w ∈ V, ∃ y, P w y) :
    ∃ y : B → C, ∀ w ∈ V, P w (y w) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hv
  refine ⟨fun w => if hw : w ∈ V then (h w hw).choose else (h w₀ hw₀).choose, ?_⟩
  intro w hw
  simp only [dite_eq_left hw]
  exact (h w hw).choose_spec

theorem OverChart.exists_coordinates (h : OverChart π A r x V)
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π) (hv : V.Nonempty) :
    ∃ y, InCoordinates e x y V := by
  refine exists_extension (P := fun w Y =>
    (x w).hom ≫ e = point (AlgHom.id ℂ ℂ) Y) hv ?_
  intro w hw
  let z : ComplexFibre π (A.chart (r w)) := ⟨x w, (h w hw).2.2⟩
  exact ⟨ComplexFibre.toProjective e he z, (ComplexFibre.point_toProjective e he z).symm⟩

variable {e : Z ⟶ Space ℂ d} (he : e ≫ projection ℂ d = complexBase π)

theorem exists_overChart (hv : V.Nonempty)
    (h : ∀ w ∈ V, (r w, y w) ∈ locus (graph π e he) A) :
    ∃ x, OverChart π A r x V ∧ InCoordinates e x y V := by
  have h' (w) (hw : w ∈ V) : ∃ z : SchemePoint Z,
      z.hom ≫ affineBase π = basePoint (A.chart (r w)) ∧
      z.hom ≫ e = point (AlgHom.id ℂ ℂ) (y w) := by
    have hz : y w ∈ fibre (graph π e he) (A.chart (r w)) := (h w hw).2.2
    rw [fibre_graph] at hz
    obtain ⟨u, h₁, h₂⟩ := hz
    exact ⟨⟨u⟩, h₁, h₂⟩
  obtain ⟨x, hx⟩ := exists_extension hv h'
  exact ⟨x, fun w hw => ⟨(h w hw).1, (h w hw).2.1, (hx w hw).1⟩,
    fun w hw => (hx w hw).2⟩

namespace InCoordinates

theorem mem_locus (h : InCoordinates e x y V) (hb : OverChart π A r x V)
    {w} (hw : w ∈ V) : (r w, y w) ∈ locus (graph π e he) A := by
  refine ⟨(hb w hw).1, (hb w hw).2.1, ?_⟩
  rw [fibre_graph]
  exact ⟨(x w).hom, (hb w hw).2.2, h w hw⟩

theorem corresponds (h : InCoordinates e x y V) (hb : OverChart π A r x V)
    (ho : IsOpen V) {w} (hw : w ∈ V) :
    Corresponds (graph π e he) A (fun z => (r z, y z)) x w := by
  filter_upwards [ho.eventually_mem hw] with z hz
  exact ⟨(hb z hz).1, (hb z hz).2.1,
    (graph_coordinates π e he _ _ (hb z hz).2.2 _).mpr (h z hz)⟩

theorem injOn_iff [IsImmersion e] (h : InCoordinates e x y V) :
    InjOn (fun z => (r z, y z)) V ↔ InjOn (fun z => (r z, x z)) V := by
  constructor
  · intro hi z hz w hw heq
    have hr : r z = r w := congrArg Prod.fst heq
    apply hi hz hw
    refine Prod.ext hr (point_injective (AlgHom.id ℂ ℂ) ?_)
    have hzw : x z = x w := congrArg Prod.snd heq
    rw [← h z hz, ← h w hw, hzw]
  · intro hi z hz w hw heq
    have hr : r z = r w := congrArg Prod.fst heq
    apply hi hz hw
    refine Prod.ext hr (SchemePoint.ext ((cancel_mono e).mp ?_))
    have hzw : y z = y w := congrArg Prod.snd heq
    rw [h z hz, h w hw, hzw]

end InCoordinates
end UniformSkoda.Punctured
