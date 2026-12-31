module

public import UniformSkoda.TestFunction.VolumeGraph
public import PshLines.PshRegularDistribution
public import PshLines.GermPshLeviPositivity

/-!
# Local integrability in the volume charts

Li §2.3, Proposition 2.4. We transport the disc tests for the corrected
potential to the ordered coordinates of the graph. The closure of the
nonpolar points in a fibre pulls back exactly to the PSH integrability
locus. This makes that closure relatively open as well as closed. The
normalization and connectedness then give local integrability and
almost-everywhere finiteness on every framed graph, uniformly in the
choice of potential. No quantitative lower bound is used here.
-/

public section
noncomputable section

open Set Filter MeasureTheory PshLines
open Metric (ball closedBall isOpen_ball ball_subset_closedBall mem_ball_self)
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {t : ℂ} {u : X → EReal}

namespace Polydisc

variable (P : S.Polydisc) {V : Frame X} {z : Fin (d - 1) → ℂ}

/-- Local potential for the background form on the graph. -/
@[expose] def graphCorrection (V : Frame X) (t : ℂ) (z : Fin (d - 1) → ℂ) : ℝ :=
  V.pot (P.graphParam t z) / logLength t

/-- The corrected singular potential on the ordered graph variables. -/
@[expose] def graphPotential (V : Frame X) (t : ℂ) (u : X → EReal)
    (z : Fin (d - 1) → ℂ) : EReal :=
  u (P.graphParam t z) + (P.graphCorrection V t z : EReal)

theorem continuousOn_graphCorrection (hm : MapsTo P.map (closedBall 0 1) V.domain) (t : ℂ) :
    ContinuousOn (P.graphCorrection V t) (P.graphDomain t) :=
  (V.continuous.comp (P.continuousOn_graphParam t)
    (fun _ hz => hm (ball_subset_closedBall (P.graph_mem hz)))).div_const _

/-- Disc tests are stable under the fixed reordering of coordinates. -/
theorem graph_psh (hV : V ∈ S.frames) (hm : MapsTo P.map (closedBall 0 1) V.domain)
    (hu : S.Normalized t u) :
    PlurisubharmonicOn (P.graphPotential V t u) (P.graphDomain t) := by
  have hmap : MapsTo (flatten P.graphDim).symm (P.graphDomain t)
      (independentDomain P.p P.q (t / P.a)) := fun _ hz => hz
  exact (HolomorphicDiscPshOn.comp (P.coordinatePsh hV hm hu)
    (flatten P.graphDim).symm.differentiable.differentiableOn hmap).psh (P.isOpen_graphDomain t)

theorem graphPotential_eq_bot_iff :
    P.graphPotential V t u z = ⊥ ↔ u (P.graphParam t z) = ⊥ := by
  simp only [graphPotential, EReal.add_eq_bot_iff, EReal.coe_ne_bot, or_false]

theorem graphPotential_finite_iff :
    (P.graphPotential V t u z ≠ ⊤ ∧ P.graphPotential V t u z ≠ ⊥) ↔
      (u (P.graphParam t z) ≠ ⊤ ∧ u (P.graphParam t z) ≠ ⊥) := by
  simp only [ne_eq, graphPotential,
    EReal.add_eq_top_iff, EReal.add_eq_bot_iff, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, and_true, and_false, or_false]

/-- Pulling a closure point back by the relatively open chart gives
a limit of nonpolar points. Local PSH integrability is closed under
such limits inside the domain. -/
theorem graph_mem_locus_of_closure (hV : V ∈ S.frames)
    (hm : MapsTo P.map (closedBall 0 1) V.domain) (hu : S.Normalized t u)
    (ht : t ≠ 0) (hz : z ∈ P.graphDomain t)
    (hx : P.graphParam t z ∈ closure (S.fibre t ∩ {x | u x ≠ ⊥})) :
    z ∈ pshIntegrabilityLocus (P.graphPotential V t u) volume := by
  have hp := P.graph_psh hV hm hu
  refine (hp z hz).mem_pshIntegrabilityLocus_of_mem_closure volume ?_
  rw [mem_closure_iff]
  intro W hW hw
  obtain ⟨U, hU, he⟩ := P.graph_image_open ht _
    (hW.inter (P.isOpen_graphDomain t)) inter_subset_right
  have hxU : P.graphParam t z ∈ S.fibre t ∩ U := he ▸ mem_image_of_mem _ ⟨hw, hz⟩
  obtain ⟨x, hx', hxt, hxf⟩ := mem_closure_iff.mp hx U hU hxU.2
  obtain ⟨y, ⟨hy, hyd⟩, rfl⟩ :
      x ∈ P.graphParam t '' (W ∩ P.graphDomain t) := he.symm ▸ ⟨hxt, hx'⟩
  exact ⟨y, hy, (hp y hyd).mem_pshIntegrabilityLocus volume
    (fun h => hxf (P.graphPotential_eq_bot_iff.mp h))⟩

/-- Conversely, a neighbourhood of almost-everywhere finite values
contains a nonpolar point in every smaller open neighbourhood. -/
theorem graph_mem_closure_of_locus (V : Frame X) (hz : z ∈ P.graphDomain t)
    (hl : z ∈ pshIntegrabilityLocus (P.graphPotential V t u) volume) :
    P.graphParam t z ∈ closure (S.fibre t ∩ {x | u x ≠ ⊥}) := by
  obtain ⟨U, hU, hzU, ha, -⟩ := hl
  rw [mem_closure_iff]
  intro W hW hw
  have ho := hU.inter ((P.continuousOn_graphParam t).isOpen_inter_preimage
    (P.isOpen_graphDomain t) hW)
  have hp := ho.measure_pos volume ⟨z, hzU, hz, hw⟩
  obtain ⟨y, ⟨_, hyd, hyW⟩, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left ha)
  exact ⟨_, hyW, P.graphParam_mem hyd, (P.graphPotential_finite_iff.mp hy).2⟩

end Polydisc

/-- Every point of a nearby fibre belongs to the graph of some framed
chart. One neighbourhood in the base works for all points. -/
theorem eventually_framed_graph_cover (S : Family E X I d) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ x ∈ S.fibre t,
      ∃ P : S.Polydisc, P.Framed ∧ x ∈ P.graphParam t '' P.graphDomain t := by
  let W := ⋃ (P : S.Polydisc) (_ : P.Framed), P.map '' ball 0 1
  have ho : IsOpen W := isOpen_iUnion fun P => isOpen_iUnion fun _ =>
    P.map.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans P.source)
  have hc : S.model.fibre 0 ⊆ W := by
    intro x hx
    obtain ⟨P, hf, rfl⟩ := S.exists_framed hx
    exact mem_iUnion₂.mpr ⟨P, hf, mem_image_of_mem _ (mem_ball_self zero_lt_one)⟩
  filter_upwards [(S.model.eventually_subset_of_central ho hc).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  intro x hx
  obtain ⟨P, hf, hxP⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨P, hf, by rw [P.graph_target ht']; exact ⟨hx, hxP⟩⟩

/-- The closure of the nonpolar locus is relatively open on a
covered nonzero fibre. -/
theorem Normalized.nonpolar_closure_open (hu : S.Normalized t u) (ht : t ≠ 0)
    (hc : ∀ x ∈ S.fibre t,
      ∃ P : S.Polydisc, P.Framed ∧ x ∈ P.graphParam t '' P.graphDomain t)
    {x : X} (hx : x ∈ S.fibre t) (hx' : x ∈ closure (S.fibre t ∩ {y | u y ≠ ⊥})) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ S.fibre t ∩ W ⊆ closure (S.fibre t ∩ {y | u y ≠ ⊥}) := by
  obtain ⟨P, ⟨V, hV, hm⟩, z, hz, rfl⟩ := hc x hx
  have hL := P.graph_mem_locus_of_closure hV hm hu ht hz hx'
  obtain ⟨W, hW, he⟩ := P.graph_image_open ht _
    ((P.isOpen_graphDomain t).inter
      (isOpen_pshIntegrabilityLocus (P.graphPotential V t u) volume)) inter_subset_left
  refine ⟨W, hW, ?_, ?_⟩
  · have hw : P.graphParam t z ∈ S.fibre t ∩ W := he ▸ mem_image_of_mem _ ⟨hz, hL⟩
    exact hw.2
  · rw [← he]
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact P.graph_mem_closure_of_locus V hy hy'

/-- A normalized potential is nonpolar on a dense subset of a
preconnected covered fibre. No bound on the size of its negative part
is needed to obtain this qualitative statement. -/
theorem Normalized.dense_nonpolar (hu : S.Normalized t u) (ht : t ≠ 0)
    (hconn : IsPreconnected (S.fibre t))
    (hc : ∀ x ∈ S.fibre t,
      ∃ P : S.Polydisc, P.Framed ∧ x ∈ P.graphParam t '' P.graphDomain t) :
    S.fibre t ⊆ closure (S.fibre t ∩ {x | u x ≠ ⊥}) := by
  let C := closure (S.fibre t ∩ {x | u x ≠ ⊥})
  let W := interior ((S.fibre t)ᶜ ∪ C)
  have near : ∀ x ∈ S.fibre t, x ∈ C → x ∈ W := by
    intro x hx hxc
    obtain ⟨U, hU, hxU, hsub⟩ := hu.nonpolar_closure_open ht hc hx hxc
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (hU.mem_nhds hxU) fun y hy => ?_
    exact or_iff_not_imp_left.mpr fun h => hsub ⟨not_not.mp h, hy⟩
  obtain ⟨a, ha, ha'⟩ := (hu.model ht).exists_near_max
  have hac : a ∈ C := subset_closure ⟨ha, ((EReal.bot_lt_coe _).trans_le ha').ne'⟩
  have hcov : S.fibre t ⊆ W ∪ Cᶜ := fun y hy => or_iff_not_imp_right.mpr
    fun h => near y hy (not_not.mp h)
  intro x hx
  by_contra hneg
  obtain ⟨y, hy, hyW, hyC⟩ := hconn W Cᶜ isOpen_interior isClosed_closure.isOpen_compl hcov
    ⟨a, ha, near a ha hac⟩ ⟨x, hx, hneg⟩
  exact hyC ((interior_subset hyW).resolve_left fun h => h hy)

theorem eventually_dense_nonpolar (S : Family E X I d) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      S.fibre t ⊆ closure (S.fibre t ∩ {x | u x ≠ ⊥}) := by
  filter_upwards [self_mem_nhdsWithin, S.connected, S.eventually_framed_graph_cover]
    with t ht hconn hc
  exact fun _ hu => hu.dense_nonpolar ht hconn hc

namespace Polydisc

variable (P : S.Polydisc) {V : Frame X}

/-- Consequences of normalization needed on a fixed graph. All
integrability statements concern the real representatives, and the
exceptional sets of infinite values are explicitly null. -/
structure GraphPsh (V : Frame X) (t : ℂ) (u : X → EReal) : Prop where
  psh : PlurisubharmonicOn (P.graphPotential V t u) (P.graphDomain t)
  corrected_ae_finite : ∀ᵐ z ∂volume.restrict (P.graphDomain t),
    P.graphPotential V t u z ≠ ⊤ ∧ P.graphPotential V t u z ≠ ⊥
  corrected_locallyIntegrableOn :
    LocallyIntegrableOn (fun z => (P.graphPotential V t u z).toReal) (P.graphDomain t) volume
  ae_finite : ∀ᵐ z ∂volume.restrict (P.graphDomain t),
    u (P.graphParam t z) ≠ ⊤ ∧ u (P.graphParam t z) ≠ ⊥
  locallyIntegrableOn :
    LocallyIntegrableOn (fun z => (u (P.graphParam t z)).toReal) (P.graphDomain t) volume

private theorem graphPotential_toReal {z : Fin (d - 1) → ℂ}
    (hf : u (P.graphParam t z) ≠ ⊤ ∧ u (P.graphParam t z) ≠ ⊥) :
    (P.graphPotential V t u z).toReal =
      (u (P.graphParam t z)).toReal + P.graphCorrection V t z := by
  rw [graphPotential, EReal.toReal_add hf.1 hf.2 (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe]

/-- Local integrability without any assumption of pointwise finiteness
on the graph. The closure hypothesis follows from normalization on the
covered preconnected fibres. -/
theorem graphPsh_of_dense_nonpolar (hV : V ∈ S.frames)
    (hm : MapsTo P.map (closedBall 0 1) V.domain) (hu : S.Normalized t u)
    (ht : t ≠ 0) (hd : S.fibre t ⊆ closure (S.fibre t ∩ {x | u x ≠ ⊥})) :
    P.GraphPsh V t u := by
  have hl : P.graphDomain t ⊆ pshIntegrabilityLocus (P.graphPotential V t u) volume :=
    fun _ hz => P.graph_mem_locus_of_closure hV hm hu ht hz (hd (P.graphParam_mem hz))
  have ha := ae_finite_of_subset_pshIntegrabilityLocus hl
  have hf := ha.mono fun _ h => P.graphPotential_finite_iff.mp h
  have hi : LocallyIntegrableOn (fun z => (P.graphPotential V t u z).toReal)
      (P.graphDomain t) volume := by
    intro z hz
    obtain ⟨W, hW, hzW, -, hint⟩ := hl hz
    exact ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzW), hint⟩
  refine ⟨P.graph_psh hV hm hu, ha, hi, hf, ?_⟩
  have hc := (P.continuousOn_graphCorrection hm t).locallyIntegrableOn
    (μ := volume) (P.isOpen_graphDomain t).measurableSet
  refine (hi.sub hc).congr (hf.mono fun z hz => ?_)
  rw [Pi.sub_apply, P.graphPotential_toReal hz, add_sub_cancel_right]

variable {P}

/-- The real representatives add only after discarding the polar set. -/
theorem GraphPsh.toReal_ae (h : P.GraphPsh V t u) :
    (fun z => (P.graphPotential V t u z).toReal) =ᵐ[volume.restrict (P.graphDomain t)]
      (fun z => (u (P.graphParam t z)).toReal + P.graphCorrection V t z) :=
  h.ae_finite.mono fun _ hf => P.graphPotential_toReal hf

/-- The full graph domain bundled for distributional test functions. -/
@[expose] def graphOpen (P : S.Polydisc) (t : ℂ) : TopologicalSpace.Opens (Fin (d - 1) → ℂ) :=
  ⟨P.graphDomain t, P.isOpen_graphDomain t⟩

/-- Nonnegativity of the distributional Levi derivatives on the graph,
for all constant complex directions and nonnegative test functions. -/
theorem GraphPsh.nonnegativeLevi (h : P.GraphPsh V t u) :
    HasNonnegativeDistributionalLevi (regularDistribution (Ω := P.graphOpen t) volume
      (fun z => (P.graphPotential V t u z).toReal) h.corrected_locallyIntegrableOn) :=
  PlurisubharmonicOn.hasNonnegativeDistributionalLevi_of_locallyIntegrable
    (Ω := P.graphOpen t) h.psh h.corrected_locallyIntegrableOn h.corrected_ae_finite

end Polydisc

/-- One punctured neighbourhood works for all normalized potentials
and every framed adapted chart in the volume atlas. -/
theorem eventually_graphPsh (S : Family E X I d) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
        MapsTo P.map (closedBall 0 1) V.domain → P.GraphPsh V t u := by
  filter_upwards [self_mem_nhdsWithin, S.eventually_dense_nonpolar] with t ht hd
  exact fun u hu P _ hV hm => P.graphPsh_of_dense_nonpolar hV hm hu ht (hd u hu)

end UniformSkoda.Snc.Family
