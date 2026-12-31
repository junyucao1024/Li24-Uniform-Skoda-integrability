module

public import UniformSkoda.Punctured.ComplexFibreImmersion
public import UniformSkoda.Punctured.BaseChange

/-!
# Formula (2) as a measure on the complex points of the given fibre

Use the Borel sets of the topology defined by regular functions. Express
the graph test for the *raw* measure in projective coordinates and prove
that it determines a measure on the original fibre. The normalized
measure is independent of the absolute canonical generator.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open scoped ENNReal

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

instance {Z : Scheme.{0}} : MeasurableSpace (SchemePoint Z) := borel _
instance {Z : Scheme.{0}} : BorelSpace (SchemePoint Z) := ⟨rfl⟩

namespace ComplexFibre

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {s : R} {d n : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π) (A : CurveChart s)

/-- The same form on the very same scheme, using the structure morphism
written as the projection of its graph. -/
@[expose] def graphGenerator (η : GlobalGenerator (complexBase π) (n + 1)) :
    GlobalGenerator (toComplex (graph π e he)) (n + 1) :=
  (congrArg (fun f => GlobalGenerator f (n + 1)) (graph_toComplex π e he).symm).mp η

/-- The image of the point in the ambient space of the graph test. -/
@[expose] def toGraph (t : ℂ) (x : ComplexFibre π (A.chart t)) : ℂ × Point d :=
  (t, toProjective e he x)

theorem range_toGraph (t : ℂ) :
    range (toGraph e he A t) = {t} ×ˢ fibre (graph π e he) (A.chart t) := by
  rw [fibre_graph, ← range_toProjective e he]
  ext ⟨r, P⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(congrArg Prod.fst hx).symm, x, congrArg Prod.snd hx⟩
  · rintro ⟨hr, x, hx⟩
    change r = t at hr
    exact ⟨x, Prod.ext hr.symm hx⟩

/-- The local graph formula for the relative form on the complex
fibre. The independent variables on each graph have Cartesian volume. -/
@[expose] def Volume (η : GlobalGenerator (complexBase π) (n + 1)) (t : ℂ)
    (ν : Measure (ComplexFibre π (A.chart t))) : Prop :=
  VolumeAt (graph π e he) A (graphGenerator e he η) t (ν.map (toGraph e he A t))

/-- Formula (2) for the given fibre. We require a generator to exist,
then check the raw volume and its normalization for every generator. -/
@[expose] def Probability (n : ℕ) (t : ℂ) (μ : Measure (ComplexFibre π (A.chart t))) : Prop :=
  IsProbabilityMeasure μ ∧ Nonempty (GlobalGenerator (complexBase π) (n + 1)) ∧
    ∀ η : GlobalGenerator (complexBase π) (n + 1), ∃ ν : Measure (ComplexFibre π (A.chart t)),
      (∀ ν', Volume e he A η t ν' ↔ ν' = ν) ∧
      0 < ν univ ∧ ν univ < ∞ ∧ normalizedMeasure ν = μ

variable {e he A} {t : ℂ}

theorem Probability.unique {μ μ' : Measure (ComplexFibre π (A.chart t))}
    (hμ : Probability e he A n t μ) (hμ' : Probability e he A n t μ') : μ = μ' := by
  obtain ⟨η⟩ := hμ.2.1
  obtain ⟨ν, h, _, _, hν⟩ := hμ.2.2 η
  obtain ⟨ν', h', _, _, hν'⟩ := hμ'.2.2 η
  exact hν.symm.trans ((congrArg normalizedMeasure ((h' ν).mp ((h ν).mpr rfl))).trans hν')

variable (e he) [IsProper π] [IsImmersion e]

theorem measurableEmbedding_toProjective (hs : p s = 0)
    (ht : t ∈ A.chart.source) (hn : t ≠ 0) :
    MeasurableEmbedding (toProjective (q := A.chart t) e he) := by
  apply (isEmbedding_toProjective e he).measurableEmbedding
  rw [range_toProjective, ← fibre_graph π e he, ← fibre_at hs _ ht hn]
  exact (ProjectiveScheme.isClosed_fibre _ _).measurableSet

theorem measurableEmbedding_toGraph (hs : p s = 0)
    (ht : t ∈ A.chart.source) (hn : t ≠ 0) :
    MeasurableEmbedding (toGraph e he A t) :=
  MeasurableEmbedding.prodMk_left t (measurableEmbedding_toProjective e he hs ht hn)

variable {e he}

theorem exists_probability (hs : p s = 0) (ht : t ∈ A.chart.source) (hn : t ≠ 0)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1)))
    {μ : Measure (Point d)} (hμ : ProbabilityAt (graph π e he) A n t μ) :
    ∃ ρ : Measure (ComplexFibre π (A.chart t)),
      Probability e he A n t ρ ∧ ρ.map (toProjective e he) = μ := by
  let j := toProjective (q := A.chart t) e he
  let k := toGraph e he A t
  have hj : MeasurableEmbedding j := measurableEmbedding_toProjective e he hs ht hn
  have hk : MeasurableEmbedding k := measurableEmbedding_toGraph e he hs ht hn
  have hm : (μ.comap j).map j = μ := by
    rw [hj.map_comap, show range j = fibre (graph π e he) (A.chart t) from
      (range_toProjective e he).trans (fibre_graph π e he _).symm]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ.2.1)
  refine ⟨μ.comap j, ⟨?_, hη, ?_⟩, hm⟩
  · have : IsProbabilityMeasure ((μ.comap j).map j) := hm.symm ▸ hμ.1
    exact Measure.isProbabilityMeasure_of_map hj.measurable.aemeasurable
  intro η
  obtain ⟨ν, hv, h0, hf, hν⟩ := hμ.2.2 (graphGenerator e he η)
  have hraw : (ν.comap k).map k = ν := by
    rw [hk.map_comap, show range k = _ from range_toGraph e he A t]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ((hv ν).mpr rfl).1)
  have hmass : (ν.comap k) univ = ν univ := by
    calc
      _ = ((ν.comap k).map k) univ := by rw [hk.map_apply, preimage_univ]
      _ = _ := by rw [hraw]
  refine ⟨ν.comap k, fun ν' => ?_, hmass.symm ▸ h0, hmass.symm ▸ hf, ?_⟩
  · refine (hv (ν'.map k)).trans ?_
    conv => lhs; rhs; rw [← hraw]
    exact hk.map_injective.eq_iff
  · apply hj.map_injective
    rw [hm, ← hν, Paper.projectVolume]
    conv => rhs; rw [← hraw]
    rw [← normalizedMeasure_map hk.measurable.aemeasurable,
      Measure.map_map measurable_snd hk.measurable]
    rfl

end ComplexFibre
end UniformSkoda.Punctured
