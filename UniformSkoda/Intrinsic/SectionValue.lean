module

public import UniformSkoda.Intrinsic.Evaluation
public import UniformSkoda.Punctured.Absolute
public import UniformSkoda.Punctured.ComplexFibreProjective

/-!
# Affine section values on the original family

Restriction to a standard affine chart over the principal open of the
base leaves the evaluation unchanged. Consequently the normalized
polynomial functions used to test a graph coefficient can be evaluated
using only the original complex points.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra affineSectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {d : ℕ} {P : Point d} {i : Fin d} {x : SchemePoint Z}

theorem basePoint_basicOpen (hq : q s ≠ 0) :
    basePoint q default ∈ (PrimeSpectrum.basicOpen s : (Spec (.of R)).Opens) := by
  rw [basePoint, Spec.map_apply]
  let u : PrimeSpectrum ℂ := (default : ground)
  change q s ∉ u.asIdeal
  rw [Ideal.eq_bot_of_prime u.asIdeal]
  exact hq

theorem basePoint_complex (q : ComplexPoint R) :
    basePoint q ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = 𝟙 _ := by
  have h : CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom q.toRingHom = 𝟙 _ := by
    ext c
    exact q.commutes c
  rw [basePoint, ← Spec.map_comp, h, Spec.map_id]

theorem SchemePoint.value_appLE {Y : Scheme.{0}} (f : Z ⟶ Y) {U : Y.Opens} {V : Z.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (a : Γ(Y, U)) (hx : x.base ∈ V) :
    value ((f.appLE U V h).hom a) x = value a (map f x) := by
  rw [value_map, Scheme.Hom.appLE]
  exact value_restrict (homOfLE h) _ hx

theorem SchemePoint.value_point (q : ComplexPoint R) (hi : P ∈ patch i)
    (F : MvPolynomial (Fin d) R) :
    value (sectionMap R i F) ⟨point q P⟩ = ComplexPoint.polynomialPoint q (lift i P) F := by
  let y : SchemePoint (Space R d) := ⟨point q P⟩
  have hy : y.base ∈ standard R i := (point_mem_standard q default P i).mpr hi
  have he : CommRingCat.ofHom (y.evalAt hy) = atSection q hi :=
    affine_point_injective (affine_standard R i)
      ((y.spec_evalAt hy (affine_standard R i)).trans (point_fromSpec q hi))
  rw [value_of_mem hy, ← CommRingCat.hom_ofHom (y.evalAt hy), he, atSection_eval]

variable {f : Z ⟶ (ambient p d).toScheme}

theorem SchemePoint.mem_domain (hx : x.hom ≫ embedding f = point q P)
    (hq : q s ≠ 0) (hi : P ∈ patch i) : x.base ∈ domain f s i := by
  have hb : x.hom ≫ toBase f = basePoint q := by
    rw [toBase, structureMap, ← Category.assoc, hx, point_projection]
  constructor
  · change (x.hom ≫ toBase f) default ∈
      (PrimeSpectrum.basicOpen s : (Spec (.of R)).Opens)
    rw [hb]
    exact basePoint_basicOpen hq
  · change (x.hom ≫ embedding f) default ∈ standard R i
    rw [hx]
    exact (point_mem_standard q default P i).mpr hi

theorem SchemePoint.value_sectionValue (hx : x.hom ≫ embedding f = point q P)
    (hi : P ∈ patch i) {U : Z.affineOpens} (hU : U.val ≤ chart (embedding f) i)
    (hw : x.base ∈ U.val) (F : MvPolynomial (Fin d) R) :
    value (sectionValue f i U hU F) x = ComplexPoint.polynomialPoint q (lift i P) F := by
  have he : map (embedding f) x = ⟨point q P⟩ := SchemePoint.ext hx
  rw [sectionValue, value_appLE (embedding f) hU _ hw, he]
  exact value_point q hi F

variable {a b : ℕ} {A : CurveChart s}
    {g : Ambient a b → ℂ × Point d} {y : Ambient a b → SchemePoint Z} {w : Ambient a b}

/-- The graph lies over its first coordinate and has the prescribed
projective coordinates throughout a neighbourhood of the parameter. -/
@[expose] def Corresponds (f : Z ⟶ (ambient p d).toScheme) (A : CurveChart s)
    (g : Ambient a b → ℂ × Point d) (y : Ambient a b → SchemePoint Z) (w : Ambient a b) :
    Prop := ∀ᶠ z in 𝓝 w, (g z).1 ∈ A.chart.source ∧ (g z).1 ≠ 0 ∧
      (y z).hom ≫ embedding f = point (A.chart (g z).1) (g z).2

theorem Corresponds.ne_zero (h : Corresponds f A g y w) : A.chart (g w).1 s ≠ 0 := by
  rw [A.parameter _ h.self_of_nhds.1]
  exact h.self_of_nhds.2.1

theorem Corresponds.over_complex (h : Corresponds f A g y w) :
    ∀ᶠ z in 𝓝 w, (y z).hom ≫ toComplex f = 𝟙 _ := by
  filter_upwards [h] with z hz
  rw [toComplex, toBase, structureMap, ← Category.assoc, ← Category.assoc, hz.2.2,
    point_projection, basePoint_complex]

theorem Corresponds.mem_domain (h : Corresponds f A g y w) (hi : (g w).2 ∈ patch i) :
    (y w).base ∈ domain f s i :=
  SchemePoint.mem_domain h.self_of_nhds.2.2 h.ne_zero hi

theorem Corresponds.value_eq (h : Corresponds f A g y w)
    (hy : ContinuousAt y w) (hg : ContinuousAt g w) (hi : (g w).2 ∈ patch i)
    {U : Z.affineOpens} (hU : U.val = domain f s i) (F : MvPolynomial (Fin d) R) :
    (fun z => SchemePoint.value (sectionValue f i U (hU.le.trans inf_le_right) F) (y z))
      =ᶠ[𝓝 w] Paper.regularValue A i F ∘ g := by
  have hu : y w ∈ SchemePoint.locus U.val := hU.ge (h.mem_domain hi)
  filter_upwards [h, hy.eventually ((SchemePoint.isOpen_locus U.val).eventually_mem hu),
    hg.snd.eventually ((open_patch i).eventually_mem hi)] with z hz hu hi
  exact SchemePoint.value_sectionValue hz.2.2 hi _ hu F

end UniformSkoda.Punctured
