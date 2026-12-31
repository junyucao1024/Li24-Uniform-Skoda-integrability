module

public import UniformSkoda.Intrinsic.ParamValue

/-!
# Intrinsic and projective parametrizations agree

For Li §1, formula (2), an analytic parametrization of the original
scheme can be tested in any projective preimmersion. The base variable
is kept throughout the comparison. Both tests require a genuine local
analytic left inverse.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Paper

namespace UniformSkoda.Punctured.SchemePoint

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} {a b d : ℕ}
    {r : Ambient a b → ℂ} {x : Ambient a b → SchemePoint X} {w : Ambient a b}
    {y : Ambient a b → Point d} {i : Fin d}
    (e : X ⟶ Space ℂ d)
    (hxy : ∀ᶠ z in 𝓝 w, map e (x z) = ofProjective (y z))

private def coordinates (i : Fin d) (j : Fin d) : Γ(X, e ⁻¹ᵁ standard ℂ i) :=
  (e.app (standard ℂ i)).hom (sectionMap ℂ i (MvPolynomial.X j))

private def pack (i : Fin d) (p : ℂ × Vec d) : Vec d :=
  Function.update p.2 i p.1

private theorem analyticAt_pack (i : Fin d) (v : ℂ × Vec d) :
    AnalyticAt ℂ (pack i) v := by
  apply AnalyticAt.pi (f := fun j p => pack i p j)
  intro j
  by_cases hj : j = i
  · simp only [pack, hj, Function.update_self]
    exact analyticAt_fst
  · simp only [pack, Function.update_of_ne hj]
    exact (ComplexPoint.analyticAt_proj j v.2).comp_of_eq analyticAt_snd rfl

include hxy

private theorem mem_chart (hi : y w ∈ patch i) :
    (x w).base ∈ e ⁻¹ᵁ standard ℂ i := by
  change (map e (x w)).base ∈ standard ℂ i
  rw [hxy.self_of_nhds]
  exact (ofProjective_mem _ _).mpr hi

private theorem pack_eq (r : Ambient a b → ℂ) (hy : ContinuousAt y w) (hi : y w ∈ patch i) :
    ∀ᶠ z in 𝓝 w, pack i (r z, fun j => value (coordinates e i j) (x z)) =
      directAffine i (r z, y z) := by
  filter_upwards [hxy, hy.eventually ((open_patch i).eventually_mem hi)] with z hz hp
  have he : (fun j => value (coordinates e i j) (x z)) = lift i (y z) := by
    funext j
    rw [coordinates, ← value_map, hz]
    exact value_coordinate hp j
  rw [he]
  rfl

variable [IsPreimmersion e]

/-- The finitely many functions giving an intrinsic left inverse have
simultaneous analytic extensions to the direct affine chart. -/
private theorem extend_coordinates (r : Ambient a b → ℂ) (hc : ContinuousAt x w)
    (hi : y w ∈ patch i) {U : X.Opens} (hu : (x w).base ∈ U)
    {k : ℕ} (s : Fin k → Γ(X, U)) :
    ∃ F : Vec d → ℂ × (Fin k → ℂ), AnalyticAt ℂ F (directAffine i (r w, y w)) ∧
      ∀ᶠ z in 𝓝 w, F (directAffine i (r z, y z)) = (r z, fun j => value (s j) (x z)) := by
  choose f hf he using fun j => exists_analytic_value e hxy r hc hi (s j) hu
  refine ⟨fun v => (v i, fun j => f j v),
    (ComplexPoint.analyticAt_proj i _).prod (AnalyticAt.pi hf), ?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  exact Prod.ext (Function.update_self ..) (funext hz)

/-- Every intrinsic parametrization has a local analytic left inverse
in the standard projective coordinates. -/
theorem ParamAt.projective (h : ParamAt r x w) :
    ProjectiveParam (fun z => (r z, y z)) w := by
  have hy := (continuousAt_iff_projective e hxy).mp h.continuousAt
  obtain ⟨i, hi⟩ := Projective.cover (y w)
  obtain ⟨U, hu, k, s, g, hg, hgi⟩ := h.leftInverse
  obtain ⟨F, hF, hFe⟩ := extend_coordinates e hxy r h.continuousAt hi hu s
  refine ⟨h.analyticAt.continuousAt.prodMk hy, i, hi, ?_,
    g ∘ F, hg.comp_of_eq hF hFe.self_of_nhds, ?_⟩
  · have hc := mem_chart e hxy hi
    have ha := h.analyticAt.prod
      (AnalyticAt.pi (fun j => h.analyticAt_value (coordinates e i j) hc))
    exact ((analyticAt_pack i _).comp ha).congr (pack_eq e hxy r hy hi)
  · filter_upwards [hFe, hgi] with z hz hz'
    exact (congrArg g hz).trans hz'

/-- Pull the standard regular coordinates back to the original scheme
and use them with the base variable to recover the parameter. -/
theorem ParamAt.of_projective (h : ProjectiveParam (fun z => (r z, y z)) w) :
    ParamAt r x w := by
  obtain ⟨hc, i, hi, ha, g, hg, hgi⟩ := h
  have hx := (continuousAt_iff_projective e hxy).mpr hc.snd
  have he := pack_eq e hxy r hc.snd hi
  refine ⟨hx, ?_, ?_, e ⁻¹ᵁ standard ℂ i, mem_chart e hxy hi,
    d, coordinates e i, g ∘ pack i, hg.comp_of_eq (analyticAt_pack i _) he.self_of_nhds, ?_⟩
  · apply ((ComplexPoint.analyticAt_proj i _).comp ha).congr
    exact Eventually.of_forall fun _ => Function.update_self ..
  · intro U s hs
    obtain ⟨F, hF, hFe⟩ := exists_analytic_value e hxy r hx hi s hs
    exact (hF.comp_of_eq ha rfl).congr hFe
  · filter_upwards [he, hgi] with z hz hz'
    exact (congrArg g hz).trans hz'

/-- Li §1, formula (2). The local analytic parametrizations of the
original complex scheme coincide with the projective tests, under
eventual agreement of the corresponding complex points. -/
theorem paramAt_iff_projective :
    ParamAt r x w ↔ ProjectiveParam (fun z => (r z, y z)) w :=
  ⟨ParamAt.projective e hxy, ParamAt.of_projective e hxy⟩

/-- Changing the projective preimmersion and the dimension of the target
leaves the analytic parametrization condition unchanged. -/
theorem projectiveParam_iff_of_same_points {d' : ℕ} {y' : Ambient a b → Point d'}
    (e' : X ⟶ Space ℂ d') [IsPreimmersion e']
    (hxy' : ∀ᶠ z in 𝓝 w, map e' (x z) = ofProjective (y' z)) :
    ProjectiveParam (fun z => (r z, y z)) w ↔ ProjectiveParam (fun z => (r z, y' z)) w :=
  (paramAt_iff_projective e hxy).symm.trans (paramAt_iff_projective e' hxy')

end UniformSkoda.Punctured.SchemePoint
