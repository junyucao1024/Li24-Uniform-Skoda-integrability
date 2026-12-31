module

public import UniformSkoda.Intrinsic.Chart
public import UniformSkoda.Intrinsic.ClosedFibre
public import UniformSkoda.Intrinsic.GraphDensity

/-!
# Calabi–Yau volumes without projective coordinates

Li §1, formula (2). Parametrize the original total space by the value
of the base parameter and a complex point varying holomorphically.
The coefficient of the absolute canonical form is evaluated using
local regular functions on the total space. Only after defining this
measure do we compare the graph tests with those in projective space.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open scoped ENNReal

namespace UniformSkoda.Punctured.ComplexFibre
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {n : ℕ} {π : Z ⟶ (curve p).toScheme} (A : CurveChart s)

/-- The unnormalized relative volume on a complex fibre. In the graph
formula the coefficient of the top form is divided by the partial
derivative of the base parameter. Neither the polarization nor a
projective immersion is involved in this test. -/
@[expose] def RawVolume (η : GlobalGenerator (complexBase π) (n + 1)) (t : ℂ)
    (ν : Measure (ComplexFibre π (A.chart t))) : Prop :=
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (r : Ambient a b → ℂ)
    (x : Ambient a b → SchemePoint Z) (V : Set (Ambient a b)) (c : Ambient a b → ℂ),
    IsOpen V → InjOn (fun z => (r z, x z)) V → OverChart π A r x V →
    (∀ w ∈ V, SchemePoint.ParamAt r x w ∧ SchemePoint.Evaluates η x w (ambientBasis h) (c w)) →
    GraphDensityAt (ν.map (inclusion A t)) Prod.fst t (fun z => (r z, x z)) V c

/-- The probability measure of equation (2) on the original fibre.
The family must admit a generator of its absolute canonical sheaf.
Every such generator must yield this same probability. -/
@[expose] def CalabiYau (π : Z ⟶ (curve p).toScheme) (A : CurveChart s)
    (n : ℕ) (t : ℂ) (μ : Measure (ComplexFibre π (A.chart t))) : Prop :=
  IsProbabilityMeasure μ ∧ Nonempty (GlobalGenerator (complexBase π) (n + 1)) ∧
    ∀ η : GlobalGenerator (complexBase π) (n + 1), ∃ ν : Measure (ComplexFibre π (A.chart t)),
      (∀ ν', RawVolume A η t ν' ↔ ν' = ν) ∧
      0 < ν univ ∧ ν univ < ∞ ∧ normalizedMeasure ν = μ

variable {A} {d : ℕ} (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)
    [IsProper π] [IsImmersion e] {t : ℂ}
    (hs : p s = 0) (ht : t ∈ A.chart.source) (hn : t ≠ 0)

include hs ht hn in
theorem density_iff {a b : ℕ} {r : Ambient a b → ℂ} {x : Ambient a b → SchemePoint Z}
    {V : Set (Ambient a b)} {y : Ambient a b → Point d} (ho : IsOpen V)
    (hb : OverChart π A r x V) (hy : InCoordinates e x y V)
    {ν : Measure (ComplexFibre π (A.chart t))} {c : Ambient a b → ℂ} :
    GraphDensityAt (ν.map (inclusion A t)) Prod.fst t (fun z => (r z, x z)) V c ↔
      GraphDensityAt (ν.map (toGraph e he A t)) Prod.fst t (fun z => (r z, y z)) V c := by
  refine GraphDensityAt.map_fibre_iff (measurableEmbedding_inclusion A t)
    (measurableEmbedding_toGraph e he hs ht hn) ho (fun _ _ => rfl) ?_
  intro w hw h
  change r w = t at h
  have hp : (x w).hom ≫ affineBase π = basePoint (A.chart t) := by
    rw [← h]
    exact (hb w hw).2.2
  let u : ComplexFibre π (A.chart t) := ⟨x w, hp⟩
  refine ⟨u, Prod.ext h.symm rfl, Prod.ext h.symm ?_⟩
  exact point_injective (AlgHom.id ℂ ℂ) ((point_toProjective e he u).trans (hy w hw))

include hs ht hn in
/-- Changing the immersion or its target dimension preserves the raw
measure, with no factor depending on the fibre. -/
theorem rawVolume_iff_volume {η : GlobalGenerator (complexBase π) (n + 1)}
    {ν : Measure (ComplexFibre π (A.chart t))} :
    RawVolume A η t ν ↔ Volume e he A η t ν := by
  constructor
  · intro h
    constructor
    · rw [← range_toGraph e he A t, (measurableEmbedding_toGraph e he hs ht hn).map_apply]
      simp
    intro a b hdim g V c ho hi hg
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact GraphDensityAt.of_empty
    obtain ⟨x, hb, hy⟩ := exists_overChart (r := Prod.fst ∘ g) (y := Prod.snd ∘ g) he hne
      (fun w hw => (hg w hw).1)
    refine (density_iff e he hs ht hn ho hb hy).mp
      (h hdim _ x V c ho (hy.injOn_iff.mp hi) hb ?_)
    intro w hw
    have hc := hy.corresponds he hb ho hw
    have hx := hc.param_iff.mpr (hg w hw).2.1
    exact ⟨hx, (hc.graph_coefficient_iff hs hx η hdim _).mp (hg w hw).2.2⟩
  · intro h a b hdim r x V c ho hi hb hx
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact GraphDensityAt.of_empty
    obtain ⟨y, hy⟩ := hb.exists_coordinates e he hne
    refine (density_iff e he hs ht hn ho hb hy).mpr
      (h.2 hdim _ V c ho (hy.injOn_iff.mpr hi) ?_)
    intro w hw
    have hc := hy.corresponds he hb ho hw
    exact ⟨hy.mem_locus he hb hw, hc.param_iff.mp (hx w hw).1,
      (hc.graph_coefficient_iff hs (hx w hw).1 η hdim _).mpr (hx w hw).2⟩

include hs ht hn in
theorem calabiYau_iff_probability {μ : Measure (ComplexFibre π (A.chart t))} :
    CalabiYau π A n t μ ↔ Probability e he A n t μ := by
  simp only [CalabiYau, Probability, rawVolume_iff_volume e he hs ht hn]

end UniformSkoda.Punctured.ComplexFibre
