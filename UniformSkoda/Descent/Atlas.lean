module

public import UniformSkoda.Descent.Cover
public import UniformSkoda.WeightedHolomorphic

/-!
# Adapted charts and the orders of the original form

Choose the charts after fixing the original frame domains. On each
of them the original power of the parameter clears every pole of the
pulled-back coefficient. Derive the orders by holomorphic division.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric Reduction
open scoped Topology ENNReal Manifold ContDiff

universe u v

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d N : ℕ} {S : Snc.Family E X I d}
    {G : Type v} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {M : AnalyticManifold.{u} ℂ G} {U : Set M} {t : M → ℂ}
    {F : X → U} {Ω : CanonicalForm M U t d}

namespace Cover

variable (h : Cover S M t N F) (P : S.Polydisc)

variable (Ω)

/-- The subatlas used to compute the orders of the volume form. -/
@[expose] def model : Model X where
  π := S.π
  continuous := S.continuous
  proper := S.proper
  connected := S.connected
  crossings := S.crossings
  atlas := {c | ∃ (P : S.Polydisc) (V : Snc.Frame X), V ∈ S.frames ∧
    ∃ hm : MapsTo P.map (closedBall 0 1) V.domain, c = P.toChart V hm ∧
      ∃ y, MapsTo (Subtype.val ∘ F ∘ P.map) (ball 0 1) (Ω.domain y)}
  centred x hx := by
    obtain ⟨V,hV,hxV⟩ := S.covered x hx
    have hc := (Ω.isOpen (F x)).preimage h.hol.continuous
    obtain ⟨P,hP,hM⟩ := S.exists_polydisc hx
      ((V.isOpen.inter hc).mem_nhds ⟨hxV,Ω.mem _⟩)
    have hm : MapsTo P.map (closedBall 0 1) V.domain := fun _ hz => (hM hz).1
    exact ⟨P.toChart V hm,⟨P,V,hV,hm,rfl,F x,fun _ hz =>
      (hM (ball_subset_closedBall hz)).2⟩,hP⟩
  equation := by
    rintro _ ⟨P,V,_,hm,rfl,_⟩ z hz
    exact P.equation _ (ball_subset_closedBall hz)
  crossing := by
    rintro _ ⟨P,V,_,hm,rfl,_⟩ z hz
    exact P.crossing (ball_subset_closedBall hz)

theorem subset : (h.model Ω).atlas ⊆ S.model.atlas := by
  rintro _ ⟨P,V,hV,hm,rfl,_⟩
  exact P.mem_atlas hV hm

variable {Ω}
include h

theorem orders {x : U}
    (hx : MapsTo (Subtype.val ∘ F ∘ P.map) (ball 0 1) (Ω.domain x)) :
    ∃ (l : Option (Fin P.p) → ℤ) (φ : Ambient P.p P.q → ℂ),
      ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧
      HasOrders (Ω.coefficient P.dim (F ∘ P.map)) φ l := by
  let f := F ∘ P.map
  have hf : ContMDiffOn 𝓘(ℂ,Ambient P.p P.q) 𝓘(ℂ,G) ω (Subtype.val ∘ f) (ball 0 1) :=
    fun w hw => ((h.hol _).comp w (P.analytic _ (ball_subset_closedBall hw))).contMDiffWithinAt
  have hG : DifferentiableOn ℂ ((Ω.patch x).numerator P.dim (Subtype.val ∘ f)) (ball 0 1) := by
    refine (Ω.patch x).differentiableOn_numerator _ _ isOpen_ball ?_ ?_
    · intro i
      exact (contMDiffOn_iff_contDiffOn.mp
        ((Ω.analytic_a x i).comp hf hx)).differentiableOn (by simp)
    · intro i
      exact contMDiffOn_iff_contDiffOn.mp ((Ω.analytic_coord x i).comp hf hx)
  refine exists_hasOrders_of_cleared (pow_ne_zero N P.a_ne) (fun _ => N) (Ω.patch x).k
    hG ?_ ?_
  · intro w hw hn
    obtain ⟨hp,ht⟩ := h.parameter P w ⟨hw,hn⟩
    exact Ω.coefficient_ne P.dim f hp ht
  · intro w hw hn
    obtain ⟨hp,ht⟩ := h.parameter P w ⟨hw,hn⟩
    rw [Ω.coefficient_eq P.dim _ hp ht (hx hw),FormPatch.coefficient,
      ← h.equation P w hw,zpow_natCast]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ ht)).symm

end Cover

end UniformSkoda.Descent
