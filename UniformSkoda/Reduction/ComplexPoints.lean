module

public import UniformSkoda.Reduction.Analytic
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Complex points of affine charts for §3.2

The complex points of a complex algebra carry the topology of pointwise
convergence on its regular functions. The algebra need not be finitely
presented for this definition. For finite type algebras it agrees with the
usual topology from specifying finitely many coordinates.

The local calculation below is for a standard étale extension. The defining
polynomial has simple roots on the open locus where its denominator is a
unit. We solve the polynomial there by the holomorphic implicit function
theorem. The lift into the coordinate ring's complex points is continuous
and holomorphic on every regular function.
-/

public section

open Filter Polynomial
open scoped Topology

namespace UniformSkoda.Reduction

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

/-- Complex points of an affine complex algebra. -/
abbrev ComplexPoint (R : Type*) [CommRing R] [Algebra ℂ R] := R →ₐ[ℂ] ℂ

/-- The topology of pointwise convergence on regular functions. -/
noncomputable scoped instance complexPointTopology : TopologicalSpace (ComplexPoint R) :=
  TopologicalSpace.induced (fun p : ComplexPoint R => (p : R → ℂ)) inferInstance

namespace ComplexPoint

theorem tendsto_iff {X : Type*} {l : Filter X} {f : X → ComplexPoint R}
    {p : ComplexPoint R} :
    Tendsto f l (𝓝 p) ↔ ∀ r : R, Tendsto (fun x => f x r) l (𝓝 (p r)) := by
  have hi : Topology.IsInducing (fun q : ComplexPoint R => (q : R → ℂ)) := ⟨rfl⟩
  exact hi.tendsto_nhds_iff.trans tendsto_pi_nhds

theorem continuous_eval (r : R) : Continuous (fun p : ComplexPoint R => p r) :=
  continuous_iff_continuousAt.mpr fun p =>
    (tendsto_iff.mp ((tendsto_id : Tendsto id (𝓝 p) (𝓝 p)))) r

/-- A germ of a parametrization is holomorphic if every regular function is. -/
@[expose] def HolomorphicAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E → ComplexPoint R) (x : E) : Prop :=
  ∀ r, AnalyticAt ℂ (fun z => a z r) x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E → ComplexPoint R} {x : E}

theorem HolomorphicAt.continuousAt (ha : HolomorphicAt a x) : ContinuousAt a x :=
  tendsto_iff.mpr fun r => (ha r).continuousAt

/-- Evaluation is analytic when both the coefficients and the root vary. -/
theorem HolomorphicAt.eval₂ (ha : HolomorphicAt a x) {g : E → ℂ} (hg : AnalyticAt ℂ g x)
    (f : R[X]) : AnalyticAt ℂ (fun z => f.eval₂ (a z).toRingHom (g z)) x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    exact hp.fun_add hq
  | monomial n r =>
    simp only [Polynomial.eval₂_monomial]
    exact (ha r).fun_mul (hg.fun_pow n)

theorem HolomorphicAt.eval₂_pair (ha : HolomorphicAt a x) (f : R[X]) (y : ℂ) :
    AnalyticAt ℂ (fun z : E × ℂ => f.eval₂ (a z.1).toRingHom z.2) (x, y) := by
  have ha' : HolomorphicAt (fun z : E × ℂ => a z.1) (x, y) := fun r =>
    (ha r).comp_of_eq (analyticAt_fst (p := (x, y))) rfl
  exact ha'.eval₂ analyticAt_snd f

variable [Algebra R S] [IsScalarTower ℂ R S]

/-- The map on complex points induced by the structure morphism. -/
@[expose] def restrict (R : Type*) [CommRing R] [Algebra ℂ R] [Algebra R S] [IsScalarTower ℂ R S]
    (p : ComplexPoint S) : ComplexPoint R := p.comp (IsScalarTower.toAlgHom ℂ R S)

@[simp]
theorem restrict_apply (p : ComplexPoint S) (r : R) :
    restrict R p r = p (algebraMap R S r) := rfl

theorem continuous_restrict : Continuous (restrict R : ComplexPoint S → ComplexPoint R) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_iff.mpr fun r => (continuous_eval (algebraMap R S r)).continuousAt

theorem HolomorphicAt.restrict {b : E → ComplexPoint S} (hb : HolomorphicAt b x) :
    HolomorphicAt (fun z => ComplexPoint.restrict R (b z)) x := fun r =>
  hb (algebraMap R S r)

theorem eval₂_restrict (p : ComplexPoint S) (f : R[X]) (s : S) :
    f.eval₂ (restrict R p).toRingHom (p s) = p (aeval s f) := by
  rw [aeval_def]
  exact (f.hom_eval₂ (algebraMap R S) p.toRingHom s).symm

/-- A ring-valued lift of a complex point automatically respects complex scalars. -/
theorem exists_point_of_lift (φ : ComplexPoint R) (f : S →+* ℂ)
    (hf : ∀ r, f (algebraMap R S r) = φ r) :
    ∃ p : ComplexPoint S, restrict R p = φ ∧ ∀ s, p s = f s := by
  have hc : ∀ c : ℂ, f (algebraMap ℂ S c) = algebraMap ℂ ℂ c := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ R S, hf, φ.commutes]
  let p := AlgHom.mk' (R := ℂ) f fun c s => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc]
  exact ⟨p, AlgHom.ext hf, fun _ => rfl⟩

section StandardEtale

variable (P : StandardEtalePresentation R S)

theorem eval₂_f_eq_zero (p : ComplexPoint S) :
    P.f.eval₂ (restrict R p).toRingHom (p P.x) = 0 := by
  rw [eval₂_restrict, P.hasMap.1, map_zero]

theorem eval₂_g_ne_zero (p : ComplexPoint S) :
    P.g.eval₂ (restrict R p).toRingHom (p P.x) ≠ 0 := by
  rw [eval₂_restrict]
  exact (P.hasMap.2.map p).ne_zero

theorem eval₂_derivative_ne_zero (p : ComplexPoint S) :
    P.f.derivative.eval₂ (restrict R p).toRingHom (p P.x) ≠ 0 := by
  rw [eval₂_restrict]
  exact (P.hasMap.isUnit_derivative_f.map p).ne_zero

/-- A simple root avoiding the denominator gives a complex point of the
étale algebra above the prescribed complex point of the base. -/
theorem exists_point_of_root (φ : ComplexPoint R) (y : ℂ)
    (hf : P.f.eval₂ φ.toRingHom y = 0) (hg : P.g.eval₂ φ.toRingHom y ≠ 0) :
    ∃ p : ComplexPoint S, restrict R p = φ ∧ p P.x = y := by
  let _ : Algebra R ℂ := φ.toRingHom.toAlgebra
  have h : P.P.HasMap y := ⟨hf, isUnit_iff_ne_zero.mpr hg⟩
  let f : S →ₐ[R] ℂ := (P.P.lift y h).comp P.equivRing.toAlgHom
  obtain ⟨p, hφ, hp⟩ := exists_point_of_lift φ f.toRingHom (fun c => f.commutes c)
  refine ⟨p, hφ, ?_⟩
  rw [hp]
  change P.P.lift y h (P.equivRing P.x) = y
  rw [P.equivRing_x, StandardEtalePair.lift_X]

/-- Over a fixed base point, the value of the étale generator determines
the whole complex point. -/
theorem ext_of_root {p q : ComplexPoint S} (he : restrict R p = restrict R q)
    (hy : p P.x = q P.x) : p = q := by
  apply AlgHom.ext
  intro s
  obtain ⟨f, n, h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  have eqn (r : ComplexPoint S) :
      r s * P.g.eval₂ (restrict R r).toRingHom (r P.x) ^ n =
        f.eval₂ (restrict R r).toRingHom (r P.x) := by
    rw [eval₂_restrict, eval₂_restrict, ← map_pow, ← map_mul, h]
  have hp := eqn p
  rw [he, hy] at hp
  exact mul_right_cancel₀ (pow_ne_zero n (eval₂_g_ne_zero P q)) (hp.trans (eqn q).symm)

/-- Holomorphy of all regular functions follows from the base functions
and the value of the generator. -/
theorem holomorphicAt_of_root {b : E → ComplexPoint S} (ha : HolomorphicAt a x)
    {g : E → ℂ} (hg : AnalyticAt ℂ g x)
    (hb : ∀ᶠ z in 𝓝 x, restrict R (b z) = a z ∧ b z P.x = g z) :
    HolomorphicAt b x := by
  intro s
  obtain ⟨f, n, h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  have hne : P.g.eval₂ (a x).toRingHom (g x) ≠ 0 := by
    obtain ⟨hr, he⟩ := hb.self_of_nhds
    rw [← hr, ← he]
    exact eval₂_g_ne_zero P _
  refine ((ha.eval₂ hg f).div ((ha.eval₂ hg P.g).fun_pow n) (pow_ne_zero n hne)).congr ?_
  filter_upwards [hb] with z hbo
  rw [Pi.div_apply, ← hbo.1, ← hbo.2, div_eq_iff (pow_ne_zero n (eval₂_g_ne_zero P _)),
    eval₂_restrict, eval₂_restrict, ← map_pow, ← map_mul, h]

include P in
/-- Local lifting along a standard étale morphism. The output is
holomorphic on a whole neighbourhood and is unique in a neighbourhood
of the prescribed point over the base. -/
theorem exists_standardEtale_lift [CompleteSpace E] (p : ComplexPoint S)
    (ha : ∀ᶠ z in 𝓝 x, HolomorphicAt a z) (hx : a x = restrict R p) :
    ∃ b : E → ComplexPoint S, b x = p ∧
      (∀ᶠ z in 𝓝 x, HolomorphicAt b z ∧ restrict R (b z) = a z) ∧
      ∀ᶠ w in 𝓝 (x, p), restrict R w.2 = a w.1 → b w.1 = w.2 := by
  classical
  let F : E × ℂ → ℂ := fun z => P.f.eval₂ (a z.1).toRingHom z.2
  have hF : AnalyticAt ℂ F (x, p P.x) := ha.self_of_nhds.eval₂_pair _ _
  have he : F (x, p P.x) = 0 := by
    simp only [F, hx, eval₂_f_eq_zero]
  have hd : HasDerivAt (fun y => F (x, y))
      (P.f.derivative.eval₂ (restrict R p).toRingHom (p P.x)) (p P.x) := by
    simp only [F, hx, ← Polynomial.eval_map, ← Polynomial.derivative_map]
    exact Polynomial.hasDerivAt _ _
  obtain ⟨g, hg, hg0, hroot, huniq⟩ :=
    holomorphic_implicit hF he hd (eval₂_derivative_ne_zero P p)
  have hG := ha.self_of_nhds.eval₂ hg P.g
  have hne : P.g.eval₂ (a x).toRingHom (g x) ≠ 0 := by
    rw [hg0, hx]
    exact eval₂_g_ne_zero P p
  let H (z : E) (q : ComplexPoint S) : Prop := restrict R q = a z ∧ q P.x = g z
  let b : E → ComplexPoint S := fun z =>
    if h : ∃ q, H z q then Classical.choose h else p
  have hb : ∀ᶠ z in 𝓝 x, restrict R (b z) = a z ∧ b z P.x = g z := by
    filter_upwards [hroot, hG.continuousAt.eventually_ne hne] with z hz hz'
    have h : ∃ q, H z q := exists_point_of_root P _ _ hz hz'
    exact (show H z (b z) from by
      dsimp only [b]
      rw [dite_eq_left h]
      exact Classical.choose_spec h)
  have hb0 := hb.self_of_nhds
  refine ⟨b, ext_of_root P (hb0.1.trans hx) (hb0.2.trans hg0), ?_, ?_⟩
  · filter_upwards [ha, hg.eventually_analyticAt, eventually_eventually_nhds.mpr hb] with
      z haz hgz hbz
    exact ⟨holomorphicAt_of_root P haz hgz hbz, hbz.self_of_nhds.1⟩
  · have ht : Tendsto (fun w : E × ComplexPoint S => (w.1, w.2 P.x)) (𝓝 (x, p))
        (𝓝 (x, p P.x)) :=
      (continuous_fst.prodMk ((continuous_eval P.x).comp continuous_snd)).continuousAt
    filter_upwards [ht.eventually huniq, (continuousAt_fst.tendsto (x := (x, p))).eventually hb]
      with w hw hbw hrestr
    refine ext_of_root P (hbw.1.trans hrestr.symm) (hbw.2.trans (hw.mp ?_))
    simp only [F, ← hrestr, eval₂_f_eq_zero]

end StandardEtale

end ComplexPoint

end UniformSkoda.Reduction
