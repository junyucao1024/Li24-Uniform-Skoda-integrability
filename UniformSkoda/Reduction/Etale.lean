module

public import UniformSkoda.Reduction.ComplexPoints
public import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Holomorphic lifts through étale maps

Mathlib's algebraic local structure theorem gives a standard étale presentation
after one principal localization of the source. Here the principal localization
is proved to be the corresponding open set on complex points. We combine the
two results to lift holomorphic parametrizations through any finitely presented
morphism étale at the chosen point. This is the local step needed to turn
a standard semistable algebraic chart into an analytic one in §3.2.
-/

public section

open Filter Set
open scoped Topology

namespace UniformSkoda.Reduction.ComplexPoint

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Localization

variable (f : S)

theorem restrict_away_ne_zero (q : ComplexPoint (Localization.Away f)) :
    restrict S q f ≠ 0 :=
  ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map q).ne_zero

theorem restrict_away_injective :
    Function.Injective (restrict S : ComplexPoint (Localization.Away f) → ComplexPoint S) := by
  intro p q hp
  have he : p.toRingHom = q.toRingHom :=
    IsLocalization.ringHom_ext (.powers f) (RingHom.ext fun r => DFunLike.congr_fun hp r)
  exact AlgHom.ext fun r => DFunLike.congr_fun he r

theorem exists_point_away (p : ComplexPoint S) (hp : p f ≠ 0) :
    ∃ q : ComplexPoint (Localization.Away f), restrict S q = p := by
  have hu : IsUnit (p.toRingHom f) := isUnit_iff_ne_zero.mpr hp
  obtain ⟨q, hq, -⟩ :=
    exists_point_of_lift p (IsLocalization.Away.lift (S := Localization.Away f) f hu)
      (IsLocalization.Away.lift_eq f hu)
  exact ⟨q, hq⟩

theorem away_eval (q : ComplexPoint (Localization.Away f)) (s : Localization.Away f)
    (r : S) (n : ℕ)
    (h : s * algebraMap S (Localization.Away f) f ^ n = algebraMap S (Localization.Away f) r) :
    q s = restrict S q r / (restrict S q f) ^ n := by
  rw [eq_div_iff (pow_ne_zero n (restrict_away_ne_zero f q)), restrict_apply,
    restrict_apply, ← map_pow, ← map_mul, h]

/-- The complex points of a principal localization are exactly a basic
open set in the complex topology. The chosen point supplies a value for
the inverse function outside this open set. -/
theorem exists_away_chart (p : ComplexPoint S) (hp : p f ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ComplexPoint S) (ComplexPoint (Localization.Away f)),
      e.source = {q | q f ≠ 0} ∧ e.target = univ ∧
      (e.symm : ComplexPoint (Localization.Away f) → ComplexPoint S) = restrict S := by
  classical
  obtain ⟨p₀, -⟩ := exists_point_away f p hp
  let b : ComplexPoint S → ComplexPoint (Localization.Away f) := fun q =>
    if h : q f ≠ 0 then Classical.choose (exists_point_away f q h) else p₀
  have hb (q : ComplexPoint S) (hq : q f ≠ 0) : restrict S (b q) = q := by
    dsimp only [b]
    rw [dite_eq_left hq]
    exact Classical.choose_spec (exists_point_away f q hq)
  have hc (q : ComplexPoint S) (hq : q f ≠ 0) : ContinuousAt b q := by
    refine tendsto_iff.mpr fun s => ?_
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f s
    have ht : Tendsto (fun u : ComplexPoint S => u r / (u f) ^ n) (𝓝 q)
        (𝓝 (q r / (q f) ^ n)) :=
      ((continuous_eval r).continuousAt.div ((continuous_eval f).continuousAt.pow n)
        (pow_ne_zero n hq))
    rw [away_eval f (b q) s r n hr, hb q hq]
    apply ht.congr'
    filter_upwards [(continuous_eval f).continuousAt.eventually_ne hq] with u hu
    rw [away_eval f (b u) s r n hr, hb u hu]
  let e : OpenPartialHomeomorph (ComplexPoint S) (ComplexPoint (Localization.Away f)) :=
    { toFun := b
      invFun := restrict S
      source := {q | q f ≠ 0}
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun q _ => restrict_away_ne_zero f q
      left_inv' := hb
      right_inv' := fun q _ => restrict_away_injective f (hb _ (restrict_away_ne_zero f q))
      continuousOn_toFun := fun q hq => (hc q hq).continuousWithinAt
      continuousOn_invFun := continuous_restrict.continuousOn
      open_source := isOpen_ne_fun (continuous_eval f) continuous_const
      open_target := isOpen_univ }
  exact ⟨e, rfl, rfl, rfl⟩

/-- A parametrization of the open set lifts holomorphically through the
localization. This also proves that localized regular functions are
holomorphic on their domains of definition. -/
theorem holomorphicAt_away {a : E → ComplexPoint S} {x : E}
    (ha : HolomorphicAt a x) {b : E → ComplexPoint (Localization.Away f)}
    (hb : ∀ᶠ z in 𝓝 x, restrict S (b z) = a z) : HolomorphicAt b x := by
  intro s
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f s
  have hne : a x f ≠ 0 := by
    rw [← hb.self_of_nhds]
    exact restrict_away_ne_zero _ _
  refine ((ha r).div ((ha f).fun_pow n) (pow_ne_zero n hne)).congr ?_
  filter_upwards [hb] with z hz
  rw [Pi.div_apply, away_eval f (b z) s r n hr, hz]

end Localization

variable [Algebra R S] [IsScalarTower ℂ R S]

theorem restrict_restrict {T : Type*} [CommRing T] [Algebra ℂ T]
    [Algebra R T] [Algebra S T] [IsScalarTower ℂ R T] [IsScalarTower ℂ S T]
    [IsScalarTower R S T] (p : ComplexPoint T) :
    restrict R (restrict S p) = restrict R p := by
  apply AlgHom.ext
  intro r
  rw [restrict_apply, restrict_apply, restrict_apply, ← IsScalarTower.algebraMap_apply]

/-- The vanishing ideal of a complex point is prime. -/
scoped instance pointKernelPrime (p : ComplexPoint S) : (RingHom.ker p.toRingHom).IsPrime :=
  RingHom.ker_isPrime _

/-- Holomorphic local lifting for an étale morphism at a complex point.
The open localization is produced by `Algebra.IsEtaleAt.exists_isStandardEtale`.
The base parametrization need only be holomorphic near the chosen point. -/
theorem exists_etale_lift [CompleteSpace E] [Algebra.FinitePresentation R S]
    (p : ComplexPoint S) [Algebra.IsEtaleAt R (RingHom.ker p.toRingHom)]
    {a : E → ComplexPoint R} {x : E} (ha : ∀ᶠ z in 𝓝 x, HolomorphicAt a z)
    (hx : a x = restrict R p) :
    ∃ b : E → ComplexPoint S, b x = p ∧
      (∀ᶠ z in 𝓝 x, HolomorphicAt b z ∧ restrict R (b z) = a z) ∧
      ∀ᶠ w in 𝓝 (x, p), restrict R w.2 = a w.1 → b w.1 = w.2 := by
  obtain ⟨f, hf, hP⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R)
    (RingHom.ker p.toRingHom)
  obtain ⟨P⟩ := hP.nonempty_standardEtalePresentation
  obtain ⟨e, hs, _, hinv⟩ := exists_away_chart f p hf
  have hp : p ∈ e.source := by rw [hs]; exact hf
  have eleft {q : ComplexPoint S} (hq : q ∈ e.source) : restrict S (e q) = q :=
    hinv ▸ e.left_inv hq
  have hxe : a x = restrict R (e p) := by
    rw [← restrict_restrict (S := S), eleft hp, hx]
  obtain ⟨b, hb, hhol, huniq⟩ := exists_standardEtale_lift P (e p) ha hxe
  refine ⟨fun z => restrict S (b z), ?_, ?_, ?_⟩
  · exact (congrArg (restrict S) hb).trans (eleft hp)
  · filter_upwards [hhol] with z hz
    exact ⟨hz.1.restrict, (restrict_restrict _).trans hz.2⟩
  · have ht : Tendsto (fun w : E × ComplexPoint S => (w.1, e w.2)) (𝓝 (x, p))
        (𝓝 (x, e p)) :=
      (continuousAt_fst.prodMk ((e.continuousAt hp).comp continuousAt_snd)).tendsto
    filter_upwards [ht.eventually huniq,
      (continuousAt_snd.tendsto (x := (x, p))).eventually (e.open_source.eventually_mem hp)]
      with w hw hw' hrestr
    have he : restrict R (e w.2) = a w.1 := by
      rw [← restrict_restrict (S := S), eleft hw', hrestr]
    exact (congrArg (restrict S) (hw he)).trans (eleft hw')

end UniformSkoda.Reduction.ComplexPoint
