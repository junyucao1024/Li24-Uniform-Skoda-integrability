module

public import UniformSkoda.Descent.Cover
public import UniformSkoda.WeightedCanonical
public import UniformSkoda.TransportMultiplicity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Volume on one sheet of the base change

At a fixed nonzero parameter the open graph on the model projects
injectively. The base derivative is a scalar, common to every patch.
The integral identity includes the boundary of the independent box.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric Reduction
open scoped Topology ENNReal Manifold ContDiff

universe u v

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d N : ℕ} {S : Snc.Family E X I d}
    {G : Type v} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {M : AnalyticManifold.{u} ℂ G} {U : Set M} {t : M → ℂ}
    {F : X → U} {Ω : CanonicalForm M U t d}

namespace Cover

variable (h : Cover S M t N F) (P : S.Polydisc)
include h

theorem derivative {τ : ℂ} (hτ : τ ≠ 0) (z : LogSpace P.p P.q)
    (hz : z ∈ independentDomain P.p P.q (τ/P.a)) :
    let w := cartesianFibre (τ/P.a) z
    basePartial (fun y : U => t y) (F ∘ P.map) w =
      (N : ℂ) * τ ^ (N-1) * verticalDerivative P.a w := by
  have hw := mapsTo_cartesianFibre (div_ne_zero hτ P.a_ne) hz
  have he : P.a * ∏ i, (cartesianFibre (τ/P.a) z).1 i = τ := by
    rw [prod_cartesianFibre _ hz.1,mul_div_cancel₀ _ P.a_ne]
  dsimp only
  rw [basePartial_eq (t := fun y : U => t y) (f := F ∘ P.map) (a := P.a ^ N) (m := fun _ => N) isOpen_ball hw.1 (h.equation P)]
  apply mul_right_cancel₀ (hw.2 none)
  rw [weightedVerticalDerivative_mul _ h.pos,Finset.prod_pow,← mul_pow,he,
    mul_assoc _ (verticalDerivative _ _),verticalDerivative_mul,he,mul_assoc,
    ← pow_succ,Nat.sub_add_cancel h.pos]

omit h in
private theorem base_nonzero {τ : ℂ} (hN : 0 < N) (hτ : τ ≠ 0) :
    (N : ℂ) * τ ^ (N-1) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hτ)

variable [MeasurableSpace U] [BorelSpace U] {ν : Measure U}

theorem volume {τ : ℂ} (hτ : τ ≠ 0) (hv : Ω.IsVolumeAt (τ ^ N) ν)
    (f : U → ℝ≥0∞) (hf : Measurable f) :
    let σ := cartesianFibre (p := P.p) (q := P.q) (τ/P.a)
    let g := Ω.coefficient P.dim (F ∘ P.map)
    let R := (N : ℂ) * τ ^ (N-1)
    let K := independentBox P.p P.q (logLength (τ/P.a))
    (∫⁻ y in (F ∘ P.map ∘ σ) '' K, f y ∂ν) =
      ∫⁻ z in K, ENNReal.ofReal (‖g (σ z) / (R * verticalDerivative P.a (σ z))‖ ^ 2) *
        f (F (P.map (σ z))) := by
  let σ := cartesianFibre (p := P.p) (q := P.q) (τ/P.a)
  let W := independentDomain P.p P.q (τ/P.a)
  have ho := isOpen_independentDomain P.p P.q (τ/P.a)
  obtain ⟨V,hV,hs,hi,hm⟩ := h.sheet P hτ
  have hd := hv.2 P.dim (F ∘ P.map) V hV hi (fun w hw => h.parameter P _ (hs hw))
  have hπ (z) (hz : z ∈ W) : t (F (P.map (σ z))) = τ ^ N := by
    rw [h.comm,P.equation _ (ball_subset_closedBall hz.2)]
    rw [prod_cartesianFibre _ hz.1,mul_div_cancel₀ _ P.a_ne]
  have hn (z) (hz : z ∈ W) : basePartial (fun y : U => t y) (F ∘ P.map) (σ z) ≠ 0 := by
    rw [h.derivative P hτ z hz]
    exact mul_ne_zero (base_nonzero h.pos hτ) (verticalDerivative_ne_zero P.a_ne _ hz.1)
  have hσ := differentiableOn_cartesianFibre P.p P.q (τ/P.a)
  have He := hd W ho σ hσ hm (fun _ _ => rfl) hπ hn
  have hemb : MeasurableEmbedding (W.domRestrict (F ∘ P.map ∘ σ)) := by
    let := ho.polishSpace
    have hc := continuousOn_iff_continuous_domRestrict.mp
      (h.continuous.comp_continuousOn
        (P.map.continuousOn.comp hσ.continuousOn
          (fun _ hz => P.source (ball_subset_closedBall hz.2))))
    apply hc.measurableEmbedding
    apply injOn_iff_injective.mp
    intro x hx y hy hxy
    exact congrArg independentProjection (hi (hm hx) (hm hy) hxy)
  have hb := independentBox_subset_independentDomain P.p P.q (div_ne_zero hτ P.a_ne)
  dsimp only
  rw [lintegral_image_injective_patch ho.measurableSet hemb He
    (measurableSet_independentBox _ _ _) hb f hf]
  refine setLIntegral_congr_fun (measurableSet_independentBox _ _ _) ?_
  intro z hz
  dsimp only [σ]
  rw [h.derivative P hτ z (hb hz)]
  rfl

theorem identity {τ : ℂ} (hτ : τ ≠ 0) (hv : Ω.IsVolumeAt (τ ^ N) ν)
    (V : Snc.Frame X) (hm : MapsTo P.map (closedBall 0 1) V.domain)
    {L : Model X} (hc : P.toChart V hm ∈ L.atlas) (f : U → ℝ≥0∞) (hf : Measurable f) :
    (P.toChart V hm).fibreIntegral (Ω.coefficient P.dim (F ∘ P.map)) τ (f ∘ F) =
      ENNReal.ofReal (‖(N : ℂ) * τ ^ (N-1)‖ ^ 2) *
        ∫⁻ y in F '' (L.fibre τ ∩ (P.toChart V hm).core), f y ∂ν := by
  let σ := cartesianFibre (p := P.p) (q := P.q) (τ/P.a)
  let K := independentBox P.p P.q (logLength (τ/P.a))
  let g := Ω.coefficient P.dim (F ∘ P.map)
  let R := (N : ℂ) * τ ^ (N-1)
  rw [L.core_eq_cartesian_image hc hτ,← image_comp]
  change (∫⁻ z in K, ENNReal.ofReal (‖fibreCoefficient P.a g τ z‖ ^ 2) *
      f (F (P.map (σ z)))) = ENNReal.ofReal (‖R‖ ^ 2) *
    ∫⁻ y in (F ∘ P.map ∘ σ) '' K, f y ∂ν
  rw [h.volume P hτ hv f hf,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (measurableSet_independentBox _ _ _) ?_
  intro z hz
  have hr : R ≠ 0 := base_nonzero h.pos hτ
  have he : fibreCoefficient P.a g τ z =
      R * (g (σ z) / (R * verticalDerivative P.a (σ z))) := by
    rw [mul_div_assoc',mul_div_mul_left _ _ hr]
    rfl
  dsimp only
  rw [he,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]

end Cover

end UniformSkoda.Descent
