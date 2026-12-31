module

public import UniformSkoda.MongeAmpere.Equations
public import UniformSkoda.Punctured.Estimate

/-!
# Regularity for the given projective family

Pass from compatible patch ideals to homogeneous equations, then back
to the immersion over the punctured curve. The replacements of the
canonical coefficient and measure use exactly the equivalences from
the proof of Theorem 1.3.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology MeasureTheory KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda

variable {R : Type} [CommRing R] [Algebra ℂ R] {s : R} {d n : ℕ}

namespace Embedded

theorem eventually_regular [Algebra.Smooth ℂ R]
    (A : CurveChart s) (J : Patches (Localization.Away s) d) (hJ : Compatible J)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (Ring J i))
    (hr : ∀ i (q : ComplexPoint (Ring J i)),
      Module.rankAtStalk Ω[Ring J i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (fibre J q)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ (η : Generator J (n + 1)) (ν : Measure (ℂ × Point d)),
      VolumeAt A η t (A.away t) ν → 0 < ν univ → ν univ < ∞ →
      MongeAmpere.Regular n (fibre J (A.away t)) (Paper.projectVolume ν) := by
  obtain ⟨k, F, rfl⟩ := exists_family hJ
  rw [fibre_patchIdeal F] at hc
  filter_upwards [Paper.eventually_regular A F hs hr hc] with t h η ν hv hp hf
  rw [fibre_patchIdeal F]
  exact h _ _ ((volumeAt_patchIdeal_iff A F η t _ ν).mp hv) hp hf

end Embedded

namespace ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

theorem eventually_regular {Z : Scheme.{0}} (f : Z ⟶ Space (Localization.Away s) d)
    [IsClosedImmersion f] [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (structureMap f)]
    (A : CurveChart s) (hc : ∀ q, IsConnected (fibre f q)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ (η : Generator f (n + 1)) (ν : Measure (ℂ × Point d)),
      VolumeAt f A η t (A.away t) ν → 0 < ν univ → ν univ < ∞ →
      MongeAmpere.Regular n (fibre f (A.away t)) (Paper.projectVolume ν) := by
  have hc' (q) : IsConnected (Embedded.fibre (ideals f) q) := by
    rw [← fibre_eq]
    exact hc q
  filter_upwards [Embedded.eventually_regular A (ideals f) (compatible f)
    (fun i => (smooth_chart f (n := n) i).1)
    (fun i q => (smooth_chart f (n := n) i).2 q.prime) hc'] with t h η ν hv hp hf
  rw [fibre_eq]
  exact h _ _ ((volumeAt_iff f A η t _ ν).mp hv) hp hf

end ProjectiveScheme

namespace Punctured

attribute [local instance] MvPolynomial.gradedAlgebra

theorem eventually_regular {Z : Scheme.{0}} {p : ComplexPoint R}
    (f : Z ⟶ (ambient p d).toScheme)
    [IsClosedImmersion f] [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (hc : ∀ q, q ≠ p → IsConnected (fibre f q)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsCompact (fibre f (A.chart t)) ∧
      ∀ (η : ProjectiveScheme.GlobalGenerator (toComplex f) (n + 1))
        (ν : Measure (ℂ × Point d)), VolumeAt f A η t ν → 0 < ν univ → ν univ < ∞ →
        MongeAmpere.Regular n (fibre f (A.chart t)) (Paper.projectVolume ν) := by
  have hs : p s = 0 := by rw [← hA]; exact A.parameter _ A.zero
  have : SmoothOfRelativeDimension n (ProjectiveScheme.structureMap (embedPart f hs)) :=
    embedPart_smooth f hs
  have hconn (q) : IsConnected (ProjectiveScheme.fibre (embedPart f hs) q) := by
    rw [embedPart, fibre_intoAmbient]
    exact hc _ (away_ne_marked q hs)
  filter_upwards [ProjectiveScheme.eventually_regular (n := n) (embedPart f hs) A hconn,
    mem_nhdsWithin_of_mem_nhds (A.chart.open_source.mem_nhds A.zero), self_mem_nhdsWithin]
    with t h ht hn
  have he : ProjectiveScheme.fibre (embedPart f hs) (A.away t) = fibre f (A.chart t) :=
    fibre_at hs f ht hn
  rw [← he]
  refine ⟨ProjectiveScheme.isCompact_fibre _ _, ?_⟩
  intro η ν hv hp hf
  exact h _ _ ((volumeAt_iff f A η hs ht hn ν).mp hv) hp hf

end Punctured
end UniformSkoda
