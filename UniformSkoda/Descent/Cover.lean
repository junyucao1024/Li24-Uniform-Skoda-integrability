module

public import UniformSkoda.Forms.Canonical
public import UniformSkoda.Snc.Atlas
public import UniformSkoda.Reduction.RamifiedFamilyBranch

/-!
# The map from a smooth model after a power base change

Work with actual analytic left inverses in the original ambient space.
Different roots over the same parameter need not have disjoint images.
A local inverse branch of the power isolates a single sheet.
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

/-- Geometric conditions on the projection, prior to choosing a volume. -/
structure Cover (S : Snc.Family E X I d) (M : AnalyticManifold.{u} ℂ G) {U : Set M}
    (t : M → ℂ) (N : ℕ) (F : X → U) : Prop where
  pos : 0 < N
  hol : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G) ω (Subtype.val ∘ F)
  comm : ∀ x, t (F x) = S.π x ^ N
  inverse : ∀ x, S.π x ≠ 0 → HasAnalyticLeftInverseAt E G (Subtype.val ∘ F) x
  inj : ∀ s, s ≠ 0 → InjOn F (S.fibre s)
  onto : ∀ᶠ s in 𝓝[≠] (0 : ℂ), SurjOn F (S.fibre s) ((fun y : U => t y) ⁻¹' {s ^ N})

namespace Cover

variable (h : Cover S M t N F) (P : S.Polydisc)
include h

theorem continuous : Continuous F :=
  Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr h.hol.continuous

theorem bij : ∀ᶠ s in 𝓝[≠] (0 : ℂ), BijOn F (S.fibre s) ((fun y : U => t y) ⁻¹' {s ^ N}) := by
  filter_upwards [self_mem_nhdsWithin,h.onto] with s hs hu
  refine ⟨fun x hx => ?_,h.inj s hs,hu⟩
  exact (h.comm x).trans (congrArg (· ^ N) (show S.π x = s from hx))

theorem equation (w) (hw : w ∈ ball (0 : Ambient P.p P.q) 1) :
    t (F (P.map w)) = P.a ^ N * ∏ i, w.1 i ^ N := by
  rw [h.comm,P.equation _ (ball_subset_closedBall hw),mul_pow,Finset.prod_pow]

theorem parameter (w) (hw : w ∈ Branches.punctured P.p P.q) :
    ParametrizesAt M (F ∘ P.map) w ∧ t (F (P.map w)) ≠ 0 := by
  have hp := P.analytic w (ball_subset_closedBall hw.1)
  have hn : S.π (P.map w) ≠ 0 := by
    rw [P.equation w (ball_subset_closedBall hw.1)]
    exact mul_ne_zero P.a_ne (Finset.prod_ne_zero_iff.mpr fun i _ => hw.2 i)
  refine ⟨⟨(h.hol _).comp w hp, (h.inverse _ hn).comp ?_ hp.continuousAt⟩, ?_⟩
  · refine ⟨P.map.symm,P.inverse _ (ball_subset_closedBall hw.1),?_⟩
    filter_upwards [P.map.open_source.mem_nhds (P.source (ball_subset_closedBall hw.1))]
      with z hz using P.map.left_inv hz
  · rw [h.comm]
    exact pow_ne_zero _ hn

/-- The whole independent graph over this one value of the parameter
lies in an open set on which the map is one-to-one. -/
theorem sheet {τ : ℂ} (hτ : τ ≠ 0) :
    ∃ V, IsOpen V ∧ V ⊆ Branches.punctured P.p P.q ∧ InjOn (F ∘ P.map) V ∧
      MapsTo (cartesianFibre (τ / P.a)) (independentDomain P.p P.q (τ / P.a)) V := by
  obtain ⟨e,he,heq,_⟩ := exists_power_branch h.pos hτ
  let b (w : Ambient P.p P.q) := P.a * ∏ i, w.1 i
  have hb : Continuous b := by unfold b; fun_prop
  let V := Branches.punctured P.p P.q ∩ b ⁻¹' e.source
  refine ⟨V,(Branches.isOpen_punctured _ _).inter (e.open_source.preimage hb),
    inter_subset_left,?_,?_⟩
  · intro x hx y hy hh
    have hxy : S.π (P.map x) = S.π (P.map y) := by
      have hbx : S.π (P.map x) = b x := P.equation x (ball_subset_closedBall hx.1.1)
      have hby : S.π (P.map y) = b y := P.equation y (ball_subset_closedBall hy.1.1)
      rw [hbx,hby]
      apply e.injOn hx.2 hy.2
      rw [heq,← hbx,← hby]
      simpa only [Function.comp_apply,h.comm] using congrArg (fun z : U => t z) hh
    have hn : S.π (P.map x) ≠ 0 := fun hz =>
      (h.parameter P x hx.1).2 (by rw [h.comm,hz,zero_pow h.pos.ne'])
    exact P.map.injOn (P.source (ball_subset_closedBall hx.1.1))
      (P.source (ball_subset_closedBall hy.1.1)) (h.inj _ hn rfl hxy.symm hh)
  · intro z hz
    refine ⟨mapsTo_cartesianFibre (div_ne_zero hτ P.a_ne) hz,?_⟩
    change P.a * ∏ i, (cartesianFibre (τ / P.a) z).1 i ∈ e.source
    rwa [prod_cartesianFibre _ hz.1,mul_div_cancel₀ _ P.a_ne]

end Cover

end UniformSkoda.Descent
