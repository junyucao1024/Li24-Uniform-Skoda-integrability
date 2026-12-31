module

public import UniformSkoda.Paper.Parametrization
public import UniformSkoda.Paper.Evaluation
public import UniformSkoda.Paper.Density
public import UniformSkoda.Fibre

/-!
# The ambient graph formula for the given algebraic family

The volume in (2) can be specified entirely using the complex points
of the punctured family in the parameter line times projective space.
This file relates that description to the closure used in the resolution.
In particular the central equations in a particular presentation of
the closure have no role in the volume specification.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}

/-- Evaluation in the localized base ring extends evaluation at the
parameter `t` of the original affine curve. -/
@[expose] def Above (A : CurveChart s) (t : ℂ) (q : ComplexPoint (Localization.Away s)) : Prop :=
  ∀ r : R, q (algebraMap R (Localization.Away s) r) = A.chart t r

/-- Complex points of the given family over the punctured chart. -/
@[expose] def Punctured (A : CurveChart s) (F : AlgebraicFamily s d k) : Set (ℂ × Point d) :=
  {z | z.1 ∈ A.chart.source ∧ z.1 ≠ 0 ∧ ∃ q, Above A z.1 q ∧ z.2 ∈ F.fibre q}

/-- The unnormalized volume in (2). Its support is the projective
fibre at `t`. On each holomorphic graph its density is the squared
absolute value of the coefficient of the given form divided by the
first partial derivative of the parameter, also in squared norm. -/
@[expose] def VolumeAt (A : CurveChart s) {F : AlgebraicFamily s d k}
    (η : F.Trivialization (n + 1)) (t : ℂ) (q : ComplexPoint (Localization.Away s))
    (ν : Measure (ℂ × Point d)) : Prop :=
  ν ({t} ×ˢ F.fibre q)ᶜ = 0 ∧
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (f : Ambient a b → ℂ × Point d)
    (V : Set (Ambient a b)) (g : Ambient a b → ℂ),
    IsOpen V → InjOn f V → (∀ w ∈ V, f w ∈ Punctured A F ∧
      ProjectiveParam f w ∧ HasCoefficient A η h f w (g w)) →
    GraphDensityAt ν Prod.fst t f V g

variable (A : CurveChart s) (F : AlgebraicFamily s d k) {t : ℂ}

/-- The closed family over the open base chart in ambient coordinates. -/
@[expose] def embed (y : (F.equations A).zeroLocus) : ℂ × Point d := y.val.val

theorem measurableEmbedding_embed : MeasurableEmbedding (embed A F) := by
  have h : MeasurableEmbedding (fun y : bundle A.U d => y.val) :=
    (show IsOpenEmbedding (fun y : bundle A.U d => y.val)
      from (Projective.over A.U d).isOpen.isOpenEmbedding_subtypeVal).measurableEmbedding
  exact h.comp (F.equations A).isClosed_zeroLocus.isClosedEmbedding_subtypeVal.measurableEmbedding

theorem above_iff (ht : t ∈ A.U) (hn : t ≠ 0) (q : ComplexPoint (Localization.Away s)) :
    Above A t q ↔ q = A.away t := by
  have h := A.restrict_away t ht hn
  constructor
  · intro hq
    have he : ComplexPoint.restrict R q = A.chart t := AlgHom.ext fun r => hq r
    exact ComplexPoint.restrict_away_injective s (he.trans h.symm)
  · rintro rfl r
    exact DFunLike.congr_fun h r

theorem mem_punctured {y : (F.equations A).zeroLocus} (hy : parameter y.val ≠ 0) :
    embed A F y ∈ Punctured A F := by
  have h := parameter_mem y.val
  exact ⟨h, hy, A.away _, (above_iff A h hy _).mpr rfl,
    (F.mem_fibre_iff A h hy _).mpr y.property⟩

theorem punctured_subset : Punctured A F ⊆ range (embed A F) := by
  rintro ⟨t, x⟩ ⟨ht, hn, q, hq, hx⟩
  obtain rfl := (above_iff A ht hn q).mp hq
  exact ⟨⟨⟨(t, x), ht⟩, (F.mem_fibre_iff A ht hn x).mp hx⟩, rfl⟩

theorem fibre_subset (ht : t ∈ A.U) (hn : t ≠ 0) :
    {t} ×ˢ F.fibre (A.away t) ⊆ range (embed A F) := by
  rintro ⟨u, x⟩ ⟨hu, hx⟩
  change u = t at hu
  subst u
  exact ⟨⟨⟨(t, x), ht⟩, (F.mem_fibre_iff A ht hn x).mp hx⟩, rfl⟩

theorem preimage_fibre (hn : t ≠ 0) :
    embed A F ⁻¹' ({t} ×ˢ F.fibre (A.away t)) =
      ((fun y : (F.equations A).zeroLocus => parameter y.val) ⁻¹' {t}) := by
  ext y
  refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
  change parameter y.val = t at hy
  subst t
  exact (F.mem_fibre_iff A (parameter_mem _) hn _).mpr y.property

variable {F} (η : F.Trivialization (n + 1))

/-- Having the graph volume in ambient coordinates is equivalent to
the original analytic definition on the closed family. -/
theorem volumeAt_map_iff (hn : t ≠ 0) (μ : Measure (F.equations A).zeroLocus) :
    VolumeAt A η t (A.away t) (μ.map (embed A F)) ↔ (η.analyticForm A).IsVolumeAt t μ := by
  have he := measurableEmbedding_embed A F
  rw [VolumeAt, he.map_apply, preimage_compl, preimage_fibre A F hn, CanonicalForm.IsVolumeAt]
  apply and_congr_right
  intro _
  constructor
  · intro h a b hd f V ho hinj hp
    apply (GraphDensityAt.map_iff (t := Prod.fst) he).mp
    apply h hd _ _ _ ho (he.injective.injOn.comp hinj (mapsTo_univ _ _))
    intro w hw
    obtain ⟨hf, ht⟩ := hp w hw
    exact ⟨mem_punctured A F ht, (projectiveParam_iff f w).mpr hf,
      (hasCoefficient_iff A η hd f hf ht).mpr rfl⟩
  · intro h a b hd f V g ho hinj hp
    rcases V.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact GraphDensityAt.of_empty
    obtain ⟨y, _⟩ := punctured_subset A F (hp w₀ hw₀).1
    let : Nonempty (F.equations A).zeroLocus := ⟨y⟩
    let f' := Function.invFun (embed A F) ∘ f
    have heq : EqOn (embed A F ∘ f') f V :=
      fun w hw => Function.invFun_eq (punctured_subset A F (hp w hw).1)
    have ha (w) (hw : w ∈ V) : (embed A F ∘ f') =ᶠ[𝓝 w] f :=
      eventuallyEq_of_mem (ho.mem_nhds hw) (fun _ hx => heq hx)
    have hi : InjOn f' V := by
      intro u hu v hv huv
      exact hinj hu hv ((heq hu).symm.trans ((congrArg _ huv).trans (heq hv)))
    have hf : ∀ w ∈ V, ParametrizesAt (bundle A.U d) f' w ∧ parameter (f' w).val ≠ 0 := by
      intro w hw
      refine ⟨(projectiveParam_iff f' w).mp ((hp w hw).2.1.congr (ha w hw).symm), ?_⟩
      exact (congrArg Prod.fst (heq hw)).trans_ne (hp w hw).1.2.1
    have hdens := (GraphDensityAt.map_iff (t := Prod.fst) he).mpr (h hd f' V ho hi hf)
    refine hdens.congr ho heq ?_
    intro w hw
    exact (hasCoefficient_iff A η hd f' (hf w hw).1 (hf w hw).2).mp
      ((hp w hw).2.2.congr (ha w hw).symm)

end UniformSkoda.Paper
