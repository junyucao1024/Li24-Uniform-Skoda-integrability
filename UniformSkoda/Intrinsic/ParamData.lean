module

public import UniformSkoda.Punctured.ComplexFibreTopology
public import UniformSkoda.LogDomain

/-!
# Analytic parametrizations of the original scheme

For Li §1, formula (2), a local parametrization records the base
coordinate and the complex points of the total space. Finitely many
regular functions on a neighbourhood of the point, together with the
base coordinate, must locally recover the parameter by an analytic map.
This condition does not refer to a projective embedding.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace UniformSkoda.Punctured.SchemePoint

variable {X : Scheme.{0}} {a b : ℕ}

/-- An intrinsic analytic parametrization at a point of the parameter
domain. The last condition expresses the existence of a local analytic
left inverse in finitely many regular coordinates and the base variable. -/
structure ParamAt (r : Ambient a b → ℂ) (x : Ambient a b → SchemePoint X)
    (w : Ambient a b) : Prop where
  continuousAt : ContinuousAt x w
  analyticAt : AnalyticAt ℂ r w
  analyticAt_value {U : X.Opens} (s : Γ(X, U)) (hs : (x w).base ∈ U) :
    AnalyticAt ℂ (fun z => value s (x z)) w
  leftInverse : ∃ (U : X.Opens), (x w).base ∈ U ∧
    ∃ (k : ℕ) (s : Fin k → Γ(X, U)) (g : ℂ × (Fin k → ℂ) → Ambient a b),
      AnalyticAt ℂ g (r w, fun j => value (s j) (x w)) ∧
        ∀ᶠ z in 𝓝 w, g (r z, fun j => value (s j) (x z)) = z

/-- Off the neighbourhood on which a parametrization is tested, the
choice of extension of either component has no effect. -/
theorem ParamAt.congr {r r' : Ambient a b → ℂ}
    {x x' : Ambient a b → SchemePoint X} {w : Ambient a b} (h : ParamAt r x w)
    (hr : r =ᶠ[𝓝 w] r') (hx : x =ᶠ[𝓝 w] x') : ParamAt r' x' w := by
  refine ⟨h.continuousAt.congr hx, h.analyticAt.congr hr, ?_, ?_⟩
  · intro U s hs
    exact (h.analyticAt_value s (hx.self_of_nhds.symm ▸ hs)).congr (hx.fun_comp (value s))
  · obtain ⟨U, hs, k, s, g, hg, hi⟩ := h.leftInverse
    refine ⟨U, hx.self_of_nhds ▸ hs, k, s, g, ?_, ?_⟩
    · rwa [← hx.self_of_nhds, ← hr.self_of_nhds]
    · filter_upwards [hi, hr, hx] with z hz hzr hzx
      rwa [← hzr, ← hzx]

end UniformSkoda.Punctured.SchemePoint
