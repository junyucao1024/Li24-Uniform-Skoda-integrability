module

public import UniformSkoda.TestFunction.VolumeTransition
public import UniformSkoda.Integration.Cutoff

/-!
# Finite smooth partitions for fibre integrals

Li §2.3, Proposition 2.4. A cover by admissible graph domains determines
a finite partition of unity on a neighbourhood of the compact nonzero
fibre. Each function is smooth in all adapted ambient charts and has
compact support inside its prescribed domain when restricted to the
fibre. Taking the bumps in the total space permits differentiation of
the partition identity before restriction.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Distributions

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- A partition subordinate to a predicate on framed graph domains.
The ambient sum identity is local at every point of the fibre. -/
structure GraphPartition (t : ℂ)
    (B : S.Polydisc → Frame X → Set (Fin (d - 1) → ℂ) → Prop) where
  n : ℕ
  f : Fin n → X → ℝ
  P : Fin n → S.Polydisc
  V : Fin n → Frame X
  U : Fin n → Set (Fin (d - 1) → ℂ)
  L : Fin n → Set (Fin (d - 1) → ℂ)
  admissible : ∀ j, B (P j) (V j) (U j)
  isOpen : ∀ j, IsOpen (U j)
  subset : ∀ j, U j ⊆ (P j).graphDomain t
  compact : ∀ j, IsCompact (L j)
  compact_subset : ∀ j, L j ⊆ U j
  nonneg : ∀ j x, 0 ≤ f j x
  le_one : ∀ j x, f j x ≤ 1
  continuous : ∀ j, Continuous (f j)
  smooth_at : ∀ j (R : S.Polydisc) ⦃z⦄, z ∈ ball 0 1 → ContDiffAt ℝ ∞ (f j ∘ R.map) z
  sum_near : ∀ x ∈ S.fibre t, ∀ᶠ y in 𝓝 x, ∑ j, f j y = 1
  zero_near : ∀ j x, x ∈ S.fibre t → x ∉ (P j).graphParam t '' L j →
    f j =ᶠ[𝓝 x] fun _ => 0

variable {S} {t : ℂ} {B : S.Polydisc → Frame X → Set (Fin (d - 1) → ℂ) → Prop}

namespace GraphPartition

/-- An ambient closed ball projecting into a chosen graph domain. -/
private structure Piece (t : ℂ)
    (B : S.Polydisc → Frame X → Set (Fin (d - 1) → ℂ) → Prop) where
  P : S.Polydisc
  V : Frame X
  U : Set (Fin (d - 1) → ℂ)
  admissible : B P V U
  isOpen : IsOpen U
  subset : U ⊆ P.graphDomain t
  z : Ambient P.p P.q
  b : ContDiffBump z
  small : closedBall z b.rOut ⊆ ball 0 1 ∩ P.graphProjection ⁻¹' U

namespace Piece

private def inner (D : Piece t B) : Set X := D.P.map '' ball D.z D.b.rIn

private def outer (D : Piece t B) : Set X := D.P.map '' closedBall D.z D.b.rOut

private def projected (D : Piece t B) : Set (Fin (d - 1) → ℂ) :=
  D.P.graphProjection '' closedBall D.z D.b.rOut

private def cutoff (D : Piece t B) : X → ℝ := D.P.map.target.indicator (D.b ∘ D.P.map.symm)

private theorem in_source (D : Piece t B) : closedBall D.z D.b.rOut ⊆ D.P.map.source :=
  D.small.trans (inter_subset_left.trans (ball_subset_closedBall.trans D.P.source))

private theorem inner_open (D : Piece t B) : IsOpen D.inner :=
  D.P.map.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_ball D.b.rIn_lt_rOut.le).trans (ball_subset_closedBall.trans D.in_source))

private theorem outer_compact (D : Piece t B) : IsCompact D.outer :=
  (isCompact_closedBall _ _).image_of_continuousOn (D.P.map.continuousOn.mono D.in_source)

private theorem outer_target (D : Piece t B) : D.outer ⊆ D.P.map.target :=
  image_subset_iff.mpr fun _ hx => D.P.map.map_source (D.in_source hx)

private theorem projected_compact (D : Piece t B) : IsCompact D.projected :=
  (isCompact_closedBall _ _).image D.P.graphProjection.continuous

private theorem projected_subset (D : Piece t B) : D.projected ⊆ D.U :=
  image_subset_iff.mpr fun _ hx => (D.small hx).2

private theorem cutoff_on_target (D : Piece t B) {x : X} (hx : x ∈ D.P.map.target) :
    D.cutoff x = D.b (D.P.map.symm x) := indicator_of_mem hx _

private theorem cutoff_one (D : Piece t B) {x : X} (hx : x ∈ D.inner) : D.cutoff x = 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hs := D.in_source (ball_subset_closedBall (ball_subset_ball D.b.rIn_lt_rOut.le hz))
  rw [D.cutoff_on_target (D.P.map.map_source hs), D.P.map.left_inv hs]
  exact D.b.one_of_mem_closedBall (ball_subset_closedBall hz)

private theorem cutoff_zero (D : Piece t B) {x : X} (hx : x ∉ D.outer) : D.cutoff x = 0 := by
  by_cases hm : x ∈ D.P.map.target
  · rw [D.cutoff_on_target hm]
    apply D.b.zero_of_le_dist
    by_contra! h
    exact hx ⟨_, mem_closedBall.mpr h.le, D.P.map.right_inv hm⟩
  exact indicator_of_notMem hm _

private theorem cutoff_nonneg (D : Piece t B) (x : X) : 0 ≤ D.cutoff x :=
  indicator_nonneg (fun _ _ => D.b.nonneg) _

private theorem cutoff_le_one (D : Piece t B) (x : X) : D.cutoff x ≤ 1 := by
  by_cases hx : x ∈ D.P.map.target
  · rw [D.cutoff_on_target hx]
    exact D.b.le_one
  rw [cutoff, indicator_of_notMem hx]
  exact zero_le_one

private theorem cutoff_eventually_zero (D : Piece t B) {x : X} (hx : x ∉ D.outer) :
    D.cutoff =ᶠ[𝓝 x] fun _ => 0 :=
  (D.outer_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy => D.cutoff_zero hy

private theorem continuous_cutoff (D : Piece t B) : Continuous D.cutoff := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ D.outer
  · have ht := D.outer_target hx
    apply (D.b.continuous.continuousAt.comp (D.P.map.continuousAt_symm ht)).congr_of_eventuallyEq
    exact (D.P.map.open_target.eventually_mem ht).mono fun _ hy => D.cutoff_on_target hy
  exact continuousAt_const.congr_of_eventuallyEq (D.cutoff_eventually_zero hx)

private theorem smooth_cutoff (D : Piece t B) (R : S.Polydisc) {z : Ambient R.p R.q} (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (D.cutoff ∘ R.map) z := by
  have hc := (R.analytic z (ball_subset_closedBall hz)).continuousAt
  by_cases hx : R.map z ∈ D.outer
  · have ht := D.outer_target hx
    obtain ⟨w, hw, he⟩ := hx
    have ha := Polydisc.analyticAt_transition hz (D.small hw).1 he.symm
    apply (D.b.contDiffAt.comp z (ha.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [hc.eventually (D.P.map.open_target.eventually_mem ht)] with y hy
    exact D.cutoff_on_target hy
  exact contDiffAt_const.congr_of_eventuallyEq
    ((D.cutoff_eventually_zero hx).comp_tendsto hc.tendsto)

private theorem outer_support (D : Piece t B) (ht : t ≠ 0) {x : X} (hx : x ∈ S.fibre t)
    (ho : x ∈ D.outer) : x ∈ D.P.graphParam t '' D.projected := by
  obtain ⟨z, hz, rfl⟩ := ho
  obtain ⟨-, he⟩ := D.P.graph_recover ht (D.small hz).1 hx
  exact ⟨_, mem_image_of_mem _ hz, congrArg D.P.map he⟩

/-- Shrink around the given point in the total space. Its graph
projection carries the entire closed support into the prescribed set. -/
private theorem exists_inner {x : X} (hx : ∃ P V U, B P V U ∧ IsOpen U ∧
    U ⊆ P.graphDomain t ∧ x ∈ P.graphParam t '' U) :
    ∃ D : Piece (S := S) t B, x ∈ D.inner := by
  obtain ⟨P, V, U, hb, ho, hs, z, hz, rfl⟩ := hx
  have hw : P.graph t z ∈ ball 0 1 ∩ P.graphProjection ⁻¹' U :=
    ⟨P.graph_mem (hs hz), by rw [mem_preimage, P.graphProjection_graph]; exact hz⟩
  obtain ⟨r, hr, he⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_ball.inter (ho.preimage P.graphProjection.continuous)).mem_nhds hw)
  let b : ContDiffBump (P.graph t z) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨⟨P, V, U, hb, ho, hs, _, b, he⟩, mem_image_of_mem _ (mem_ball_self b.rIn_pos)⟩

end Piece

/-- Ordered multiplication gives smooth functions on the entire
ambient charts, including points outside the union of the bumps. -/
private def assemble {n : ℕ} (ht : t ≠ 0) (Q : Fin n → Piece t B)
    (hcover : ∀ x ∈ S.fibre t, ∃ j, x ∈ (Q j).inner) : S.GraphPartition t B where
  n := n
  f j x := (Q j).cutoff x * ∏ i : Fin n with i < j, (1 - (Q i).cutoff x)
  P j := (Q j).P
  V j := (Q j).V
  U j := (Q j).U
  L j := (Q j).projected
  admissible j := (Q j).admissible
  isOpen j := (Q j).isOpen
  subset j := (Q j).subset
  compact j := (Q j).projected_compact
  compact_subset j := (Q j).projected_subset
  nonneg j x := mul_nonneg ((Q j).cutoff_nonneg x)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((Q i).cutoff_le_one x))
  le_one j x := (mul_le_of_le_one_left
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((Q i).cutoff_le_one x))
    ((Q j).cutoff_le_one x)).trans
    (Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr ((Q i).cutoff_le_one x))
      (fun i _ => sub_le_self _ ((Q i).cutoff_nonneg x)))
  continuous j := (Q j).continuous_cutoff.mul
    (continuous_finsetProd _ fun i _ => continuous_const.sub (Q i).continuous_cutoff)
  smooth_at j R _ hz := ((Q j).smooth_cutoff R hz).mul
    (contDiffAt_prod fun i _ => contDiffAt_const.sub ((Q i).smooth_cutoff R hz))
  sum_near x hx := by
    obtain ⟨j, hj⟩ := hcover x hx
    filter_upwards [(Q j).inner_open.eventually_mem hj] with y hy
    have he := Finset.prod_one_sub_ordered Finset.univ (fun i => (Q i).cutoff y)
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (sub_eq_zero.mpr ((Q j).cutoff_one hy).symm)] at he
    exact (sub_eq_zero.mp he.symm).symm
  zero_near j x hx hnot := by
    have hn : x ∉ (Q j).outer := fun h => hnot ((Q j).outer_support ht hx h)
    filter_upwards [(Q j).cutoff_eventually_zero hn] with y hy
    rw [hy, zero_mul]

end GraphPartition

open GraphPartition in
/-- A finite, smooth, nonnegative partition for any open cover of the
compact fibre by admissible subdomains of the adapted graphs. -/
theorem exists_graphPartition (S : Family E X I d)
    {B : S.Polydisc → Frame X → Set (Fin (d - 1) → ℂ) → Prop}
    (ht : t ≠ 0) (hK : IsCompact (S.fibre t))
    (hcov : ∀ x ∈ S.fibre t, ∃ P V U, B P V U ∧ IsOpen U ∧
      U ⊆ P.graphDomain t ∧ x ∈ P.graphParam t '' U) :
    Nonempty (S.GraphPartition t B) := by
  classical
  have hall : S.fibre t ⊆ ⋃ D : Piece t B, D.inner :=
    fun x hx => mem_iUnion.mpr (Piece.exists_inner (hcov x hx))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover Piece.inner Piece.inner_open hall
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨assemble ht (fun j => (e j).val) ?_⟩
  intro x hx
  obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨e.symm ⟨D, hD⟩, by rw [e.apply_symm_apply]; exact hxD⟩

namespace GraphPartition

variable (D : S.GraphPartition t B)

theorem sum (x : X) (hx : x ∈ S.fibre t) : ∑ j, D.f j x = 1 :=
  (D.sum_near x hx).self_of_nhds

theorem ambient_smooth (j : Fin D.n) (R : S.Polydisc) {z : Ambient R.p R.q}
    (hz : z ∈ ball 0 1) (_hx : R.map z ∈ S.fibre t) :
    ContDiffAt ℝ ∞ (D.f j ∘ R.map) z := D.smooth_at j R hz

theorem smooth (j : Fin D.n) (R : S.Polydisc) :
    ContDiffOn ℝ ∞ (D.f j ∘ R.graphParam t) (R.graphDomain t) := by
  intro z hz
  exact ((D.smooth_at j R (R.graph_mem hz)).comp z
    ((R.analyticAt_graph hz).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt

theorem support (j : Fin D.n) (x : X) (hx : x ∈ S.fibre t) (hne : D.f j x ≠ 0) :
    x ∈ (D.P j).graphParam t '' D.L j :=
  by_contra fun hn => hne (D.zero_near j x hx hn).self_of_nhds

/-- The ambient topological support meets the fibre only in the
prescribed compact image. -/
theorem tsupport_on_fibre (j : Fin D.n) :
    S.fibre t ∩ tsupport (D.f j) ⊆ (D.P j).graphParam t '' D.L j := by
  rintro x ⟨hx, h⟩
  exact by_contra fun hn =>
    (notMem_tsupport_iff_eventuallyEq.mpr (D.zero_near j x hx hn)) h

/-- The sum identity as a germ in any ambient chart. -/
theorem sum_near_map (R : S.Polydisc) {z : Ambient R.p R.q} (hz : z ∈ ball 0 1)
    (hx : R.map z ∈ S.fibre t) : ∀ᶠ y in 𝓝 z, ∑ j, D.f j (R.map y) = 1 :=
  (R.analytic z (ball_subset_closedBall hz)).continuousAt.eventually (D.sum_near _ hx)

/-- Restrict one partition function to the ordered graph coordinates
and extend it by zero to the entire vector space. -/
@[expose] def σ (j : Fin D.n) : (Fin (d - 1) → ℂ) → ℝ :=
  ((D.P j).graphDomain t).indicator (D.f j ∘ (D.P j).graphParam t)

theorem σ_eq (j : Fin D.n) {z} (hz : z ∈ (D.P j).graphDomain t) :
    D.σ j z = D.f j ((D.P j).graphParam t z) := indicator_of_mem hz _

theorem σ_nonneg (j : Fin D.n) (z) : 0 ≤ D.σ j z :=
  indicator_nonneg (fun _ _ => D.nonneg j _) _

theorem σ_le_one (j : Fin D.n) (z) : D.σ j z ≤ 1 := by
  by_cases hz : z ∈ (D.P j).graphDomain t
  · rw [D.σ_eq j hz]
    exact D.le_one j _
  rw [σ, indicator_of_notMem hz]
  exact zero_le_one

theorem σ_tsupport_subset_compact (j : Fin D.n) : tsupport (D.σ j) ⊆ D.L j := by
  refine closure_minimal ?_ (D.compact j).isClosed
  intro z hz
  change D.σ j z ≠ 0 at hz
  by_cases h : z ∈ (D.P j).graphDomain t
  · rw [D.σ_eq j h] at hz
    obtain ⟨w, hw, he⟩ := D.support j _ ((D.P j).graphParam_mem h) hz
    exact ((D.P j).injOn_graphParam t (D.subset j (D.compact_subset j hw)) h he) ▸ hw
  exact (hz (indicator_of_notMem h _)).elim

theorem σ_tsupport_subset (j : Fin D.n) : tsupport (D.σ j) ⊆ D.U j :=
  (D.σ_tsupport_subset_compact j).trans (D.compact_subset j)

theorem σ_hasCompactSupport (j : Fin D.n) : HasCompactSupport (D.σ j) :=
  (D.compact j).of_isClosed_subset (isClosed_tsupport _) (D.σ_tsupport_subset_compact j)

theorem σ_smooth (j : Fin D.n) : ContDiff ℝ ∞ (D.σ j) :=
  Integration.smooth_of_tsupport ((D.P j).isOpen_graphDomain t)
    ((D.σ_tsupport_subset j).trans (D.subset j))
    ((D.smooth j (D.P j)).congr fun _ hz => D.σ_eq j hz)

/-- The graph partition itself is a smooth test function for the
distributional inequalities on the chosen open subdomain. -/
@[expose] def test (j : Fin D.n) : 𝓓(⟨D.U j, D.isOpen j⟩, ℝ) :=
  ⟨D.σ j, D.σ_smooth j, D.σ_hasCompactSupport j, D.σ_tsupport_subset j⟩

/-- A local function can be multiplied by the partition function
before testing. Only its differentiability inside the chart matters. -/
theorem σ_mul_contDiff (j : Fin D.n) {n : ℕ∞} {g : (Fin (d - 1) → ℂ) → ℝ}
    (hg : ContDiffOn ℝ n g (D.U j)) : ContDiff ℝ n (fun z => D.σ j z * g z) :=
  Integration.smooth_of_tsupport (D.isOpen j)
    (tsupport_mul_subset_left.trans (D.σ_tsupport_subset j))
    (((D.σ_smooth j).of_le (by simp)).contDiffOn.mul hg)

end GraphPartition

end UniformSkoda.Snc.Family
