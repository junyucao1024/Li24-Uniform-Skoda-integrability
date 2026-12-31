module

public import UniformSkoda.Reduction.RamifiedFamilyAtlas

/-!
# Holomorphic projections of the reduced product charts

On the entire unit polydisc, the projection to the modification and
hence to the original family is holomorphic. Off the central fibre,
each coordinate power has a local holomorphic inverse. Composing these
inverses with the ambient inverse of the smooth modification gives
full-rank parametrizations in the original projective coordinates.
-/

public section
noncomputable section

open Set Filter Topology Metric IsManifold KaehlerDifferential
open scoped Manifold ContDiff
open UniformSkoda.Paper

namespace UniformSkoda.Reduction

open Projective

variable {n d k p q : ℕ}

theorem analyticAt_powerCoordinates (e : Option (Fin p) → ℕ) (z : Ambient p q) :
    AnalyticAt ℂ (powerCoordinates e) z := by
  refine AnalyticAt.prod (AnalyticAt.pi
    (f := fun i (w : Ambient p q) => w.1 i ^ e i) ?_) analyticAt_snd
  exact fun i => ((ComplexPoint.analyticAt_proj i z.1).comp_of_eq
    (analyticAt_fst (p := z)) rfl).fun_pow _

/-- All the coordinate powers can be inverted simultaneously over
the punctured base. -/
theorem hasAnalyticLeftInverseAt_powerCoordinates {e : Option (Fin p) → ℕ}
    (he : ∀ i, 0 < e i) {z : Ambient p q} (hn : ∀ i, z.1 i ≠ 0) :
    HasAnalyticLeftInverseAt (Ambient p q) (Ambient p q) (powerCoordinates e) z := by
  choose E hsrc heq hi using fun i => exists_power_branch (he i) (hn i)
  let g : Ambient p q → Ambient p q := fun w => (fun i => (E i).symm (w.1 i), w.2)
  have hg : AnalyticAt ℂ g (powerCoordinates e z) := by
    refine AnalyticAt.prod (AnalyticAt.pi
      (f := fun i (w : Ambient p q) => (E i).symm (w.1 i)) ?_) analyticAt_snd
    exact fun i => (hi i).comp_of_eq ((ComplexPoint.analyticAt_proj i _).comp_of_eq
      (analyticAt_fst (p := powerCoordinates e z)) rfl) rfl
  refine ⟨g, hg.contDiffAt.contMDiffAt, ?_⟩
  have hs : ∀ᶠ w in 𝓝 z, ∀ i, w.1 i ∈ (E i).source := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp continuous_fst).continuousAt.eventually
      ((E i).open_source.eventually_mem (hsrc i))
  filter_upwards [hs] with w hw
  exact Prod.ext (funext fun i => (congrArg (E i).symm (congrFun (heq i) (w.1 i)).symm).trans
    ((E i).left_inv (hw i))) rfl

namespace Modification.Uniformization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold ℂ E} {S : Set M} {t : M → ℂ}
    {B : Modification M S t n} (L : B.Uniformization)

/-- Holomorphicity of the projection in each Kummer parametrization,
including the coordinate hyperplanes. -/
theorem contMDiffAt_down_chart (c : Chart L.R.Space) (hc : c ∈ L.model.atlas)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    ContMDiffAt 𝓘(ℂ, Ambient c.p c.q) 𝓘(ℂ, Vec n) ω (L.R.down ∘ c.map) z := by
  rw [L.atlas_eq] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  change Ambient a.d.c.p a.d.c.q at z
  have hp := mapsTo_powerCoordinates_ball (q := a.d.c.q) a.e_pos hz
  have hd := (L.analytic _ ha).2.1.contMDiffAt (isOpen_ball.mem_nhds hp)
  apply (hd.comp z (analyticAt_powerCoordinates a.e z).contDiffAt.contMDiffAt).congr_of_eventuallyEq
  exact eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun _ hw => L.R.down_chart a ha hw

/-- The projection to the smooth modification has a holomorphic left
inverse at every point of a product chart off the central fibre. -/
theorem hasAnalyticLeftInverseAt_down_chart (c : Chart L.R.Space) (hc : c ∈ L.model.atlas)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) (hn : L.model.π (c.map z) ≠ 0) :
    HasAnalyticLeftInverseAt (Ambient c.p c.q) (Vec n) (L.R.down ∘ c.map) z := by
  rw [L.model.equation c hc z hz] at hn
  have hcoord : ∀ i, z.1 i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i (Finset.mem_univ i)
  rw [L.atlas_eq] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  change Ambient a.d.c.p a.d.c.q at z
  have hp := mapsTo_powerCoordinates_ball (q := a.d.c.q) a.e_pos hz
  have hi := hasAnalyticLeftInverseAt_powerCoordinates (z := z) a.e_pos hcoord
  obtain ⟨g, hg, hleft⟩ := ((L.analytic _ ha).2.2 _ hp).comp hi
    (continuous_powerCoordinates a.e).continuousAt
  refine ⟨g, ?_, ?_⟩
  · change ContMDiffAt 𝓘(ℂ, Vec n) 𝓘(ℂ, Ambient a.d.c.p a.d.c.q) ω g
      (L.R.down ((L.R.chart a ha).map z))
    rw [L.R.down_chart a ha hz]
    exact hg
  · filter_upwards [hleft, isOpen_ball.eventually_mem hz] with w hw hw'
    exact (congrArg g (L.R.down_chart a ha hw')).trans hw

/-- The new base coordinate is analytic even on the crossing locus. -/
theorem analyticAt_base_chart (c : Chart L.R.Space) (hc : c ∈ L.model.atlas)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    AnalyticAt ℂ (L.model.π ∘ c.map) z := by
  have h : ContDiff ℂ ω (fun w : Ambient c.p c.q => c.a * ∏ i, w.1 i) := by fun_prop
  apply h.contDiffAt.analyticAt.congr
  exact eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun _ hw =>
    (L.model.equation c hc _ hw).symm

end Modification.Uniformization

namespace Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    (F : AlgebraicFamily s d k) (A : CurveChart s)
    {B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1)}
    (L : B.Uniformization)

/-- In any projective patch through the image, both projections are
analytic on the entire product chart, including points over zero. -/
theorem analyticAt_model_chart (c : Chart L.R.Space) (hc : c ∈ L.model.atlas)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) {i : Fin d}
    (hi : point (L.map (c.map z)).val ∈ patch i) :
    AnalyticAt ℂ (fun w => directAffine i (L.map (c.map w)).val.val) z ∧
    AnalyticAt ℂ (fun w => directAffine i (L.model.π (c.map w), point (L.map (c.map w)).val)) z := by
  let f : Ambient c.p c.q → bundle A.U d := fun w => (L.map (c.map w)).val
  let hne : Nonempty (Projective.over A.U d) := ⟨f z⟩
  let a := (affine i).subtypeRestr hne
  have ha : a ∈ maximalAtlas 𝓘(ℂ, Vec d) ω (bundle A.U d) :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas
      (show affine i ∈ atlas (Vec d) (Total d) from ⟨i, rfl⟩) hne
  have hz' : f z ∈ a.source := ⟨trivial, hi⟩
  have hf : ContMDiffAt 𝓘(ℂ, Ambient c.p c.q) 𝓘(ℂ, Vec d) ω f z :=
    (B.analytic _).comp _ (L.contMDiffAt_down_chart c hc hz)
  have h : AnalyticAt ℂ (fun w => directAffine i (L.map (c.map w)).val.val) z :=
    ((contMDiffAt_of_mem_maximalAtlas ha hz').comp _ hf).contDiffAt.analyticAt
  refine ⟨h, AnalyticAt.pi (f := fun j w =>
    directAffine i (L.model.π (c.map w), point (L.map (c.map w)).val) j) ?_⟩
  intro j
  by_cases hj : j = i
  · simp only [directAffine, hj, Function.update_self]
    exact L.analyticAt_base_chart c hc hz
  · have hj' := (ComplexPoint.analyticAt_proj j _).comp_of_eq h rfl
    simpa only [Function.comp_def, directAffine, point, Function.update_of_ne hj] using hj'

/-- Both projections in every reduced product chart are full-rank
analytic parametrizations away from zero. -/
theorem projectiveParam_model_chart (c : Chart L.R.Space) (hc : c ∈ L.model.atlas)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) (hn : L.model.π (c.map z) ≠ 0) :
    ProjectiveParam (fun w => (L.map (c.map w)).val.val) z ∧
    ProjectiveParam (fun w => (L.model.π (c.map w), point (L.map (c.map w)).val)) z :=
  F.projectiveParam_of_down A L c.map z (L.model.continuous.continuousAt.comp
    (c.continuous.continuousAt (isOpen_ball.mem_nhds hz))) hn
    (L.contMDiffAt_down_chart c hc hz) (L.hasAnalyticLeftInverseAt_down_chart c hc hz hn)

/-- Analytic reduction from the smooth projective presentation. We
record the topology of the entire punctured family, its charts and the
analytic parametrizations before and after the power base change. -/
theorem exists_holomorphic_ramified_model
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hconn : ∀ q, IsConnected (F.fibre q)) :
    ∃ B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1),
      ∃ L : B.Uniformization, ∃ H : L.Punctured ≃ₜ F.puncturedBaseChange A L.R.N,
        (∀ x, (H x).val = (L.model.π x.val, point (L.map x.val).val)) ∧
        (∀ K : Set ℂ, IsCompact K → MapsTo (fun τ : ℂ => τ ^ L.R.N) K A.U →
          IsCompact (L.model.π ⁻¹' K)) ∧
        ∀ x : L.Punctured, ∃ e : OpenPartialHomeomorph L.Punctured (Ambient 0 n),
          x ∈ e.source ∧ L.IsPuncturedChart e ∧ ∀ z ∈ e.target,
            ProjectiveParam (fun w => (L.map (e.symm w).val).val.val) z ∧
            ProjectiveParam (fun w => (H (e.symm w)).val) z := by
  obtain ⟨B, L, _, _, hp, _⟩ := F.exists_ramified_model A hs hr hconn
  exact ⟨B, L, F.puncturedHomeomorph A L, F.puncturedHomeomorph_apply A L, hp,
    F.exists_holomorphic_punctured_chart A L⟩

end Projective.AlgebraicFamily

end UniformSkoda.Reduction
