module

public import UniformSkoda.Intrinsic.ParamData
public import UniformSkoda.Punctured.ComplexFibreImmersion
public import UniformSkoda.Paper.Parametrization

/-!
# Extending regular values to analytic functions in a projective chart

A preimmersion is surjective on local rings. A germ on the original
scheme is therefore represented on the ambient chart by a fraction of
polynomials with nonvanishing denominator. This gives an analytic
function of the ambient coordinates even before we test whether the
parametrization is analytic. The parameter space may also be the
original fibre itself, to compare two different projective embeddings.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Paper

namespace UniformSkoda.Punctured.SchemePoint

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X Y : Scheme.{0}} {d : ℕ} {D : Type*} [TopologicalSpace D]
    {x : D → SchemePoint X} {w : D}

/-- The value of a regular function, locally along a continuous family,
is the pullback of the value of an ambient regular function. -/
theorem exists_ambient_value (e : X ⟶ Y) [IsPreimmersion e] (hc : ContinuousAt x w)
    {U : X.Opens} (s : Γ(X, U)) (hs : (x w).base ∈ U) :
    ∃ (V : Y.Opens) (t : Γ(Y, V)), (map e (x w)).base ∈ V ∧
      ∀ᶠ z in 𝓝 w, value t (map e (x z)) = value s (x z) := by
  obtain ⟨u, hu⟩ := e.stalkMap_surjective (x w).base (X.presheaf.germ U _ hs s)
  obtain ⟨V, hv, t, ht⟩ := Y.presheaf.exists_germ_eq u
  rw [← ht, Scheme.Hom.germ_stalkMap_apply] at hu
  obtain ⟨W, hw, j, k, he⟩ :=
    X.presheaf.germ_eq (x w).base (show (x w).base ∈ e ⁻¹ᵁ V from hv) hs _ _ hu
  refine ⟨V, t, hv, ?_⟩
  filter_upwards [hc.eventually ((isOpen_locus W).eventually_mem hw)] with z hz
  rw [value_map, ← value_restrict j _ hz, ← value_restrict k _ hz]
  exact congrArg (fun v : Γ(X, W) => value v (x z)) he

/-- A polynomial on a standard patch is analytic in the direct affine
coordinates. The normalized entry there is recovered by replacing the
base coordinate by one. -/
private theorem polynomial_extension (i : Fin d) (s : Γ(Space ℂ d, standard ℂ i))
    (v : Vec d) :
    ∃ F : Vec d → ℂ, AnalyticAt ℂ F v ∧
      ∀ (r : ℂ) (P : Point d), P ∈ patch i →
        F (directAffine i (r, P)) = value s (ofProjective P) := by
  obtain ⟨p, rfl⟩ := sectionMap_surjective ℂ i s
  let A : Vec d → ComplexPoint ℂ := fun _ => AlgHom.id ℂ ℂ
  let L : Vec d → Vec d := fun z => Function.update z i 1
  have ha : ComplexPoint.HolomorphicAt A v := fun _ => analyticAt_const
  have hl (j : Fin d) : AnalyticAt ℂ (fun z => L z j) v := by
    by_cases hj : j = i
    · simp only [L, hj, Function.update_self]
      exact analyticAt_const
    · simp only [L, Function.update_of_ne hj]
      exact ComplexPoint.analyticAt_proj j v
  refine ⟨_, ha.polynomialPoint (v := L) hl p, ?_⟩
  intro r P hp
  have he : L (directAffine i (r, P)) = lift i P := by
    simp only [L, directAffine, Function.update_idem]
    exact Function.update_eq_self_iff.mpr (lift_self hp).symm
  change ComplexPoint.polynomialPoint (AlgHom.id ℂ ℂ) (L (directAffine i (r, P))) p = _
  rw [he]
  exact (value_ofProjective hp p).symm

variable {y : D → Point d} {i : Fin d}
    (e : X ⟶ Space ℂ d) [IsPreimmersion e]
    (hxy : ∀ᶠ z in 𝓝 w, map e (x z) = ofProjective (y z))

include hxy in
/-- Continuity on complex points can be checked in the projective image. -/
theorem continuousAt_iff_projective : ContinuousAt x w ↔ ContinuousAt y w := by
  rw [(isEmbedding_map e).isInducing.continuousAt_iff,
    isEmbedding_ofProjective.isInducing.continuousAt_iff]
  have h : map e ∘ x =ᶠ[𝓝 w] ofProjective ∘ y := hxy
  exact ⟨fun hx => hx.congr h, fun hy => hy.congr h.symm⟩

include hxy in
/-- The given regular function extends analytically to the ambient
direct affine chart, as a germ along the parametrization. -/
theorem exists_analytic_value (r : D → ℂ) (hc : ContinuousAt x w)
    (hi : y w ∈ patch i) {U : X.Opens} (s : Γ(X, U)) (hs : (x w).base ∈ U) :
    ∃ F : Vec d → ℂ, AnalyticAt ℂ F (directAffine i (r w, y w)) ∧
      ∀ᶠ z in 𝓝 w, F (directAffine i (r z, y z)) = value s (x z) := by
  obtain ⟨V, t, hv, ht⟩ := exists_ambient_value e hc s hs
  rw [hxy.self_of_nhds] at hv
  obtain ⟨b, hb, hbw⟩ := (affine_standard ℂ i).exists_basicOpen_le
    (V := V) ⟨_, hv⟩ ((ofProjective_mem _ _).mpr hi)
  obtain ⟨n, a, he⟩ := value_fraction (affine_standard ℂ i) b hb t
  obtain ⟨f, hf, hfa⟩ := polynomial_extension i a (directAffine i (r w, y w))
  obtain ⟨g, hg, hgb⟩ := polynomial_extension i b (directAffine i (r w, y w))
  have hne : g (directAffine i (r w, y w)) ≠ 0 := by
    rw [hgb _ _ hi]
    exact (value_ne_zero_iff _ _).mpr hbw
  refine ⟨_, hf.fun_div (hg.fun_pow n) (pow_ne_zero n hne), ?_⟩
  have hy := (continuousAt_iff_projective e hxy).mp hc
  have hb' : ∀ᶠ z in 𝓝 w, (ofProjective (y z)).base ∈ (Space ℂ d).basicOpen b :=
    (continuous_ofProjective.continuousAt.comp hy).eventually
      ((isOpen_locus ((Space ℂ d).basicOpen b)).eventually_mem hbw)
  filter_upwards [hy.eventually ((open_patch i).eventually_mem hi), hb', ht, hxy]
    with z hz hzb hzt hze
  rw [hfa _ _ hz, hgb _ _ hz, ← he _ hzb, ← hze, hzt]

end UniformSkoda.Punctured.SchemePoint
