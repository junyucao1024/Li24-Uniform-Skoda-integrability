module

public import UniformSkoda.Reduction.SmoothCurve
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.Topology.Connected.Clopen
public import UniformSkoda.Connected.Affine
import Mathlib.Tactic

/-!
# Clopen sets on the complex points of a reducible affine scheme

Use connectedness for affine domains. Around a prime `z`, remove the
finitely many components missing `z`. All remaining components contain a
common complex point, obtained from a complex point of the quotient by
`z`. On this neighbourhood a clopen set of complex points has constant
membership. The neighbourhood is open for the Zariski topology.
-/

public section
noncomputable section

open Set UniformSkoda.Reduction

namespace UniformSkoda.Connected

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A complex point that kills an ideal descends to the quotient. -/
theorem lift_quotient_point (p : Ideal A) (x : ComplexPoint A)
    (h : p ≤ x.prime.asIdeal) :
    ∃ y : ComplexPoint (A ⧸ p), ComplexPoint.restrict A y = x := by
  refine ⟨Ideal.Quotient.liftₐ p x (fun _ ha => h ha), ?_⟩
  ext a
  rfl

omit [Algebra ℂ A] in
/-- Each point of the prime spectrum has an open neighbourhood in which
every irreducible component that occurs also passes through the point. -/
theorem neighbourhood_components [IsNoetherianRing A] (z : PrimeSpectrum A) :
    ∃ W : Set (PrimeSpectrum A), IsOpen W ∧ z ∈ W ∧
      ∀ x ∈ W, ∃ p : Ideal A, p.IsPrime ∧ p ≤ x.asIdeal ∧ p ≤ z.asIdeal := by
  let F := {p ∈ (⊥ : Ideal A).minimalPrimes | ¬ p ≤ z.asIdeal}
  have hF : F.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A ⊥).subset fun _ h => h.1
  let D := ⋃ p ∈ F, PrimeSpectrum.zeroLocus (p : Set A)
  have hD : IsClosed D := hF.isClosed_biUnion fun _ _ => PrimeSpectrum.isClosed_zeroLocus _
  refine ⟨Dᶜ, hD.isOpen_compl, ?_, ?_⟩
  · intro hz
    obtain ⟨p, hp, he⟩ := mem_iUnion₂.mp hz
    exact hp.2 he
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
    exact ⟨p, hp.1.1, hpx, by
      by_contra hn
      exact hx (mem_iUnion₂.mpr ⟨p, ⟨hp, hn⟩, hpx⟩)⟩

variable [Algebra.FiniteType ℂ A]

/-- Nonemptiness for the quotient by a prime produces a complex point
specializing the prime. -/
theorem affine_specialization (z : PrimeSpectrum A) :
    ∃ y : ComplexPoint A, z.asIdeal ≤ y.prime.asIdeal := by
  have := affine (A ⧸ z.asIdeal)
  obtain ⟨x⟩ := (inferInstance : Nonempty (ComplexPoint (A ⧸ z.asIdeal)))
  refine ⟨ComplexPoint.restrict A x, fun r hr => ?_⟩
  change x (Ideal.Quotient.mk z.asIdeal r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- Clopen membership is constant for two complex points lying above
a common prime. -/
theorem clopen_on_component {s : Set (ComplexPoint A)} (hs : IsClopen s)
    {x y : ComplexPoint A} (p : Ideal A) [p.IsPrime] (hx : p ≤ x.prime.asIdeal)
    (hy : p ≤ y.prime.asIdeal) : x ∈ s ↔ y ∈ s := by
  have := affine (A ⧸ p)
  obtain ⟨u, rfl⟩ := lift_quotient_point p x hx
  obtain ⟨v, rfl⟩ := lift_quotient_point p y hy
  let f : ComplexPoint (A ⧸ p) → ComplexPoint A := ComplexPoint.restrict A
  have hc : Continuous f := ComplexPoint.continuous_restrict
  change u ∈ f ⁻¹' s ↔ v ∈ f ⁻¹' s
  rcases preconnectedSpace_iff_clopen.mp (inferInstance : PreconnectedSpace (ComplexPoint (A ⧸ p)))
      _ (hs.preimage hc) with h | h <;> simp [h]

/-- On an affine finite type scheme every clopen set of complex points
is constant on complex points above a Zariski neighbourhood of each
scheme point. -/
theorem affine_clopen_neighbourhood {s : Set (ComplexPoint A)} (hs : IsClopen s)
    (z : PrimeSpectrum A) :
    ∃ W : Set (PrimeSpectrum A), IsOpen W ∧ z ∈ W ∧ ∃ y : ComplexPoint A,
      ∀ x : ComplexPoint A, x.prime ∈ W → (x ∈ s ↔ y ∈ s) := by
  have := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨W, ho, hz, hW⟩ := neighbourhood_components z
  obtain ⟨y, hy⟩ := affine_specialization z
  refine ⟨W, ho, hz, y, ?_⟩
  intro x hx
  obtain ⟨p, hp, hpx, hpz⟩ := hW _ hx
  exact clopen_on_component hs p hpx (hpz.trans hy)

end UniformSkoda.Connected
