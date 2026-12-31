module

public import UniformSkoda.Descent.Singular
public import UniformSkoda.Descent.Resolution
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# The integration-by-parts estimate for the original projective equations

Resolve the equations, carrying the Kähler metric through both successions.
Normalize and subdivide the base change of this labelled model. The
resulting family is the one to which the SNC estimate is applied.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open Manifold IsManifold TopologicalSpace Reduction Reduction.Projective
open Toroidal hiding Vec
open UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {U : Opens ℂ} {d k n c m : ℕ} {i j : Fin d} {x : bundle U d}

open MeasureTheory Metric Principal

variable (D : Equations U d k)

theorem initial_pullback (hm : 0 < m)
    (B : Modification (bundle U d) D.zeroLocus parameter (n+1))
    {K : Background (Disc (n+1)) B.X}
    (h : Dominates (ambient U d hm) K (Subtype.val ∘ B.f)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ u, (D.fsFamily m hm).Normalized s u →
      K.Normalized (B.π ⁻¹' {s}) s (u ∘ B.f) := by
  filter_upwards [self_mem_nhdsWithin,positive_length] with s hs hlen
  intro u hu
  have hi : (Subtype.val ∘ B.f) '' (B.π ⁻¹' {s}) = Subtype.val '' (D.fsFamily m hm).fibre s := by
    rw [image_comp,(B.fibre_bij hs).image_eq]
    rfl
  have hv := ambient_normalized hu
  have he : Function.extend Subtype.val u 0 ∘ (Subtype.val ∘ B.f) = u ∘ B.f :=
    funext fun x => Subtype.val_injective.extend_apply u 0 (B.f x)
  rw [← he]
  exact h.pullback B.analytic.continuous hi (M := 1) one_pos hlen (by rwa [pow_one])

variable [MeasurableSpace D.zeroLocus] [BorelSpace D.zeroLocus]

theorem on_model (hm : 0 < m)
    (Ω : CanonicalForm (bundle U d) D.zeroLocus parameter (n+1))
    (B : Modification (bundle U d) D.zeroLocus parameter (n+1))
    (h : Blowup.Labelled B)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact
      ((fun y : D.zeroLocus => parameter y.val) ⁻¹' closedBall 0 ρ))
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected ((D.fsFamily m hm).fibre s)) :
    Ω.Estimate (D.fsFamily m hm) := by
  let := ChartedSpace.locallyCompactSpace (Disc (n+1)) B.X
  let := TopologicalSpace.metrizableSpaceMetric B.X
  have ht := contMDiff_parameter U d
  have hπ := B.continuous_π ht.continuous
  have hp' := B.proper_at_zero hp
  have hk : IsCompact (B.π ⁻¹' {0}) := by
    obtain ⟨r,hr,hk⟩ := hp'
    exact hk.of_isClosed_subset (isClosed_singleton.preimage hπ) fun x hx =>
      show B.π x ∈ closedBall 0 r by
        rw [show B.π x = 0 from hx]
        exact mem_closedBall_self hr.le
  obtain ⟨K,hK,hdom⟩ := h.metric (ambient U d hm) _ hk (fun _ _ => ambient_covers hm _)
  obtain ⟨I,C,a,hc'⟩ := h.labels
  let := (finite_labels hc' hk).fintype
  let S : Ground (Disc (n+1)) B.X (used B.π C) (n+1) :=
    ⟨B.π,hπ,hp',B.connected ht.continuous (hc.mono fun _ hs => hs.isPreconnected),
      fun i => C i.val,fun i => a i.val,used_pos hc',K,fun _ hx => hK hx⟩
  have hn : S.Normal := by
    intro x hx
    obtain ⟨φ,e,he,hs,J,l,u,_,hu,hu',hg⟩ := (hc' x hx).restrict hx
    let f := e.trans φ.toHomeomorph.toOpenPartialHomeomorph
    refine S.piece_of_germ hx f ⟨hs,trivial⟩ ?_ ?_ J l u hu hu' hg
    · intro z hz
      exact φ.contDiff.contDiffAt.contMDiffAt.comp z
        (show ContMDiffAt 𝓘(ℂ,Disc (n+1)) 𝓘(ℂ,Disc (n+1)) ω e z from
          contMDiffAt_of_mem_maximalAtlas he hz.1)
    intro z hz
    exact (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hz.1)).comp_of_eq
      φ.symm.contDiff.contDiffAt.contMDiffAt (φ.symm_apply_apply _)
  have hres : Resolution S (bundle U d) parameter B.f :=
    ⟨B.analytic,fun _ => rfl,B.inverse,fun _ hs => B.fibre_bij hs⟩
  exact hres.estimate B _ Ω ht rfl hp (hc.mono fun _ hs => hs.nonempty) hn
    (initial_pullback D hm B hdom)

/-- No geometric input beyond the original projective equations and
the smoothness and connectedness of their punctured fibres. -/
theorem projective (hm : 0 < m)
    (Ω : CanonicalForm (bundle U d) D.zeroLocus parameter (n+1))
    (h0 : (0 : ℂ) ∈ U) (hd : d - c = n+1) (h : D.JacobianCondition c)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected ((D.fsFamily m hm).fibre s)) :
    Ω.Estimate (D.fsFamily m hm) := by
  obtain ⟨J,hJ,hr,ha⟩ := D.exists_ideal h
  have hp := D.fsFamily_proper m hm h0
  obtain ⟨B,hB⟩ := Blowup.of_equations (ContinuousLinearEquiv.refl ℂ (Vec d))
    (contMDiff_parameter U d) hp hd J hJ hr ha
  exact on_model D hm Ω B hB hp hc

end UniformSkoda.Descent
