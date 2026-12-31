module

public import UniformSkoda.Reduction.SmoothJacobian
public import UniformSkoda.Reduction.Connected

/-!
# A proper analytic monomial model from a smooth algebraic family

The projective family is given by homogeneous equations on a punctured
affine base. The hypotheses on its affine patches are algebraic smoothness
and relative dimension. The fibres of the proper analytic modification
over every nonzero value in the coordinate chart are identified with the
original projective fibres.

The local normal form allows positive multiplicities. In particular this
construction alone does not assert reducedness of the central fibre.
-/

public section
noncomputable section

open Set Filter Metric MvPolynomial KaehlerDifferential
open scoped Manifold Topology ContDiff

namespace UniformSkoda.Reduction.Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}
    (F : AlgebraicFamily s d k) (A : CurveChart s)

/-- A nonempty fibre gives the expected bound on the relative dimension.
The relation `Xᵢ - 1` on the normalized patch has nonzero gradient. -/
theorem add_one_le_ambient_of_nonempty
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    {q : ComplexPoint (Localization.Away s)} (h : (F.fibre q).Nonempty) : n + 1 ≤ d := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨i, hi⟩ := Projective.cover P
  let p := q.polynomialPoint (lift i P)
  have hp : patchIdeal F.polynomial i ≤ RingHom.ker p.toRingHom := by
    apply Ideal.span_le.mpr
    intro g hg
    change q.polynomialPoint (lift i P) g = 0
    rcases hg with ⟨j, rfl⟩ | rfl
    · let u := (P.rep i)⁻¹
      have h' := (F.homogeneous j).eval₂_smul q.toRingHom
        (algebraMap ℂ (Localization.Away s) u) P.rep
      rw [map_pow, show q.toRingHom (algebraMap ℂ (Localization.Away s) u) = u from
        q.commutes u, ← ComplexPoint.polynomialPoint_eval, ← ComplexPoint.polynomialPoint_eval,
        hP j, mul_zero] at h'
      exact h'
    · rw [map_sub, ComplexPoint.polynomialPoint_X, lift_self hi, map_one, sub_self]
  let q' : ComplexPoint (patchRing F.polynomial i) :=
    Ideal.Quotient.liftₐ _ p (fun _ hx => hp hx)
  have hq : q'.comp (patchMap F.polynomial i) = p := Ideal.Quotient.liftₐ_comp _ p (fun _ hx => hp hx)
  have := hs i
  have hdim := PolynomialGradient.finrank_grad_span (patchIdeal F.polynomial i) q'
  rw [hr i q', show q'.comp (Ideal.Quotient.mkₐ ℂ _) = p from hq] at hdim
  apply le_trans _ hdim.le
  apply Nat.add_le_add_left
  apply Submodule.one_le_finrank_iff.mpr
  intro hz
  have hg := Submodule.subset_span (R := ℂ)
    (show PolynomialGradient.grad p (X i - 1) ∈ PolynomialGradient.grad p ''
      (patchIdeal F.polynomial i : Set _) from ⟨_, Ideal.subset_span (Or.inr rfl), rfl⟩)
  rw [hz, SetLike.mem_coe, Submodule.mem_bot] at hg
  simpa [PolynomialGradient.grad] using congrFun hg i

include A in
theorem add_one_le_ambient
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hconn : ∀ q, IsConnected (F.fibre q)) : n + 1 ≤ d :=
  F.add_one_le_ambient_of_nonempty hs hr (hconn (A.away 1)).nonempty

/-- A compact modification bijective off zero identifies every nonzero
fibre with the original complex projective zero set. -/
theorem exists_model_fibre_homeomorph {X : Type*} [TopologicalSpace X]
    {f : X → bundle A.U d} (hf : Continuous f)
    (hb : BijOn f {x | parameter (f x) ≠ 0} (F.punctured A))
    (t : ℂ) (ht : t ∈ A.U) (hn : t ≠ 0)
    (hK : IsCompact ((parameter ∘ f) ⁻¹' {t})) :
    ∃ e : ((parameter ∘ f) ⁻¹' {t}) ≃ₜ F.fibre (A.away t),
      ∀ x, (e x).val = point (f x.val) := by
  let K := (parameter ∘ f) ⁻¹' {t}
  let g : K → F.fibre (A.away t) := fun x =>
    ⟨point (f x.val), by
      have hx : parameter (f x.val) = t := x.property
      have h := (hb.mapsTo (show parameter (f x.val) ≠ 0 from hx.symm ▸ hn)).2
      rw [hx] at h
      exact h⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact (continuous_point A.U d).comp (hf.comp continuous_subtypeVal)
  have hbij : Function.Bijective g := by
    constructor
    · intro x y he
      have hx : parameter (f x.val) = t := x.property
      have hy : parameter (f y.val) = t := y.property
      apply Subtype.ext
      exact hb.injOn (show parameter (f x.val) ≠ 0 from hx.symm ▸ hn)
        (show parameter (f y.val) ≠ 0 from hy.symm ▸ hn)
        (Subtype.ext (Prod.ext (hx.trans hy.symm) (congrArg Subtype.val he)))
    · intro P
      let y : bundle A.U d := ⟨(t, P.val), ht⟩
      have hy : y ∈ F.punctured A := ⟨hn, P.property⟩
      obtain ⟨x, _, hx⟩ := hb.surjOn hy
      exact ⟨⟨x, congrArg parameter hx⟩, Subtype.ext (congrArg point hx)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e := Equiv.ofBijective g hbij
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hg, fun _ => rfl⟩

/-- A proper smooth analytic model with monomial parameter, constructed
from the given homogeneous equations. All nonzero fibres are preserved,
with analytic local inverses in the original projective ambient space. -/
theorem exists_monomial_model
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hconn : ∀ q, IsConnected (F.fibre q)) :
    ∃ (X : AnalyticManifold.{0} ℂ (Vec (n + 1))) (f : X → bundle A.U d),
      ContMDiff 𝓘(ℂ, Vec (n + 1)) 𝓘(ℂ, Vec d) ω f ∧ IsProperMap f ∧
      range f = closure (F.punctured A) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ A.U → IsCompact ((parameter ∘ f) ⁻¹' K)) ∧
      BijOn f {y | parameter (f y) ≠ 0} (F.punctured A) ∧
      (∀ t ∈ A.U, t ≠ 0 → ∃ e : ((parameter ∘ f) ⁻¹' {t}) ≃ₜ F.fibre (A.away t),
        ∀ x, (e x).val = point (f x.val)) ∧
      (∀ y, parameter (f y) ≠ 0 → ∃ g : bundle A.U d → X,
        ContMDiffAt 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec (n + 1)) ω g (f y) ∧
        ∀ᶠ z in 𝓝 (f y), ∀ w, f w = z → g z = w) ∧
      ∀ x, parameter (f x) = 0 → ∃ p q : ℕ, p + q = n ∧
        ∃ e : OpenPartialHomeomorph X (Ambient p q), x ∈ e.source ∧ e x = 0 ∧
          e.target = ball 0 1 ∧
          ContMDiffOn 𝓘(ℂ, Vec (n + 1)) 𝓘(ℂ, Ambient p q) ω e e.source ∧
          ContMDiffOn 𝓘(ℂ, Ambient p q) 𝓘(ℂ, Vec (n + 1)) ω e.symm e.target ∧
          ∃ (a : ℂ) (b : Option (Fin p) → ℕ), a ≠ 0 ∧ (∀ i, 0 < b i) ∧
            ∀ z ∈ ball (0 : Ambient p q) 1,
              parameter (f (e.symm z)) = a * ∏ i, z.1 i ^ b i := by
  have hd := F.add_one_le_ambient A hs hr hconn
  have hj := F.jacobianCondition_of_smooth A (Nat.add_sub_of_le hd) hs hr
  have h := (F.equations A).exists_projective_model hj
  rw [F.punctured_eq, Nat.sub_sub_self hd] at h
  obtain ⟨X, f, hf, hp, him, hK, hb, hi, hc⟩ := h
  refine ⟨X, f, hf, hp, him, hK, hb, ?_, hi, ?_⟩
  · intro t ht hn
    exact F.exists_model_fibre_homeomorph A hf.continuous hb t ht hn
      (hK _ isCompact_singleton (singleton_subset_iff.mpr ht))
  · intro x hx
    obtain ⟨p, q, he, hchart⟩ := hc x hx
    exact ⟨p, q, Nat.add_right_cancel he, hchart⟩

end UniformSkoda.Reduction.Projective.AlgebraicFamily
