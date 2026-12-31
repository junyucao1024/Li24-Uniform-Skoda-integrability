module

public import UniformSkoda.MongeAmpere.Relative
public import UniformSkoda.MongeAmpere.Uniform
public import UniformSkoda.Kolodziej.Background
public import UniformSkoda.Intrinsic.Measure

/-!
# One Ricci-flat metric for all polarizing embeddings

Fix the fibre and the normalized volume once. The starting solution
in one representative gives a solution in every representative. For
the comparison of potentials, normalization costs at most another
copy of the uniform bound for the relative potential.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre
open Stacks.Ample

namespace UniformSkoda.Polarization.Sheaf.Embedding

open MongeAmpere

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
  {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {L : Z.Modules} [IsInvertibleModule Z L]
  {m k n : ℕ} (e : Embedding L (complexBase π) m) (f : Embedding L (complexBase π) k)
  {t : ℂ}

local notation "E" => toProjective (q := q) e.map e.projection_eq
local notation "F" => toProjective (q := q) f.map f.projection_eq

variable {μ : Measure (ComplexFibre π q)} {C : ℝ}

/-- A single complex structure and a single Ricci-flat Kähler form
work simultaneously for all immersions defined by positive powers of L. -/
@[expose] def CommonMetric (π : Z ⟶ (curve p).toScheme) (L : Z.Modules) [IsInvertibleModule Z L]
    (n : ℕ) (t : ℂ) (μ : Measure (ComplexFibre π q)) : Prop :=
  ∃ _h : T2Space (ComplexFibre π q), ∃ _k : CompactSpace (ComplexFibre π q),
  ∃ _c : ChartedSpace (MongeAmpere.Space n) (ComplexFibre π q),
  ∃ _i : IsManifold 𝓘(ℂ, MongeAmpere.Space n) ω (ComplexFibre π q),
  ∃ Θ : KahlerForm n (ComplexFibre π q), Θ.IsRicciFlat ∧
    ∀ k : ℕ, 0 < k → ∀ f : Embedding L (complexBase π) k,
      MongeAmpere.Compatible n (toProjective (q := q) f.map f.projection_eq) ∧
      ∃ Ω : KahlerForm n (ComplexFibre π q), IsFS (toProjective f.map f.projection_eq) k t Ω ∧
        (∃! ψ, Equation n (toProjective f.map f.projection_eq) k t μ ψ) ∧
        ∀ ψ, Equation n (toProjective f.map f.projection_eq) k t μ ψ ↔
          Kolodziej.Normalized ψ ∧ ∃ hψ : Ω.IsPotential ψ, Ω.perturb ψ hψ = Θ

variable [ConnectedSpace (ComplexFibre π q)]

theorem commonMetric (hm : 0 < m) (ht : 0 < logLength t) (hb : CalabiYauBound n E m t μ C) :
    CommonMetric π L n t μ := by
  obtain ⟨-, hT, hK, hc, hi, he, -, Ω, hΩ, ⟨φ, hφ, -⟩, hric⟩ := hb
  refine ⟨hT, hK, hc, hi, Ω.perturb φ hφ.isPotential, (hric φ hφ).1, ?_⟩
  intro k hk f
  have hf := e.compatible f he
  obtain ⟨Ω', hΩ'⟩ := hf.exists_form hk ht
  obtain ⟨hr, heq⟩ := f.change_background e hk hm hf hΩ' hΩ
  obtain ⟨_, hs, -⟩ := hφ.recenter hr heq
  have hv : Ω'.volume univ = Ω.volume univ := by
    rw [← heq]
    exact (Kolodziej.volume_invariant hr).symm
  refine ⟨hf, Ω', hΩ', unique_solution hf hΩ' ⟨_, hs, fun _ h => h.unique hs⟩, ?_⟩
  intro ψ
  rw [equation_iff hf hΩ']
  constructor
  · intro h
    exact ⟨h.1, h.isPotential, (h.same_metric hφ hr heq).1⟩
  · rintro ⟨hz, hp, he⟩
    exact ⟨hz, hp, by rw [he, hφ.volume_eq, hv]⟩

/-- The normalization constant and the pointwise change are controlled
on the original fibre, for arbitrary solutions in arbitrary charts. -/
theorem compare_potentials (hm : 0 < m) (hk : 0 < k) (ht : 0 < logLength t)
    (hb : CalabiYauBound n E m t μ C)
    {K : ℝ} (hK : ∀ x : ComplexFibre π q, |e.offset f t x| ≤ K)
    {φ ψ : ComplexFibre π q → ℝ} (hφ : Equation n E m t μ φ) (hψ : Equation n F k t μ ψ) :
    ∃ c : ℝ, |c| ≤ K ∧ (∀ x, φ x = e.offset f t x + ψ x + c) ∧
      ∀ x, |φ x - ψ x| ≤ 2 * K := by
  obtain ⟨-, hT, hC, hc, hi, he, -, Ω, hΩ, -⟩ := hb
  have hf := e.compatible f he
  obtain ⟨Ω', hΩ'⟩ := hf.exists_form hk ht
  obtain ⟨hr, heq⟩ := e.change_background f hm hk he hΩ hΩ'
  have hs := hφ.solves he hΩ
  have hs' := hψ.solves hf hΩ'
  obtain ⟨c, hc⟩ := (hs.same_metric hs' hr heq).2
  obtain ⟨hb', hd⟩ := hs.1.shift hs'.1 hK hc
  exact ⟨c, hb', hc, hd⟩

end UniformSkoda.Polarization.Sheaf.Embedding
