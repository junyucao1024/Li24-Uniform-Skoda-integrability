module

public import UniformSkoda.Coordinates

/-!
# A near-maximum away from all crossings

Li §2.3, the first step of Lemma 2.3. One application of the chord
inequality reaches a vertex of the truncated logarithmic simplex. The
lifts of all vertices lie in a single compact set disjoint from the
crossings. No estimates for averages, balls or chains are used here.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X]

namespace Chart

variable (c : Chart X)

/-- A fixed compact set of ambient coordinates allowing every phase
and all transverse coordinates used by the slice inequality. -/
@[expose] def vertexDomain (i : Option (Fin c.p)) : Set (Ambient c.p c.q) :=
  {w | (∀ j, ‖w.1 j‖ ≤ Real.exp (-1)) ∧ ‖w.2‖ ≤ 1 / 4 ∧
    ∀ j, j ≠ i → ‖w.1 j‖ = Real.exp (-1)}

theorem vertexDomain_subset (i : Option (Fin c.p)) :
    c.vertexDomain i ⊆ ball 0 1 := by
  intro w hw
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one]
  exact ⟨fun j => (hw.1 j).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)),
    hw.2.1.trans_lt (by norm_num)⟩

theorem isCompact_vertexDomain (i : Option (Fin c.p)) : IsCompact (c.vertexDomain i) := by
  apply (isCompact_closedBall (0 : Ambient c.p c.q) 1).of_isClosed_subset _
    ((c.vertexDomain_subset i).trans ball_subset_closedBall)
  rw [vertexDomain, ofPred_and, ofPred_and, ofPred_forall, ofPred_forall]
  refine (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun j => ?_))
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

theorem logParam_mem_vertexDomain {t : ℂ} (ht : t ≠ 0) (hT : (c.p : ℝ) + 1 ≤ c.length t)
    {i : Option (Fin c.p)} {z : LogSpace c.p c.q} (hz : radial z = vertex (c.length t) i)
    (hw : ‖z.2‖ ≤ 1 / 4) : logParam (t / c.a) z ∈ c.vertexDomain i := by
  refine ⟨fun j => ?_, hw, fun j hj => ?_⟩
  · rw [norm_logParam (div_ne_zero ht c.a_ne), hz, Real.exp_le_exp]
    exact neg_le_neg (vertex_inside hT i j)
  · rw [norm_logParam (div_ne_zero ht c.a_ne), hz]
    simp only [length, depth_vertex, hj, ↓reduceIte, add_zero]

end Chart

namespace Model

variable (M : Model X)

theorem vertex_disjoint {c : Chart X} (hc : c ∈ M.atlas) (i : Option (Fin c.p)) :
    Disjoint (c.map '' c.vertexDomain i) M.crossings := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ hx
  obtain ⟨j, k, hjk, hj, hk⟩ := (M.crossing c hc _ (c.vertexDomain_subset i hw)).mp hx
  have hz (l) (hl : w.1 l = 0) : l = i := by
    by_contra h
    exact (Real.exp_pos (-1)).ne' ((hw.2.2 l h).symm.trans (by rw [hl, norm_zero]))
  exact hjk ((hz j hj).trans (hz k hk).symm)

/-- The point and its component may depend on the parameter and the
potential. Both the compact set and the loss in height are fixed first. -/
theorem exists_initial_compact :
    ∃ (K : Set X) (A : ℝ), IsCompact K ∧ Disjoint K M.crossings ∧ 0 < A ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : X → EReal, M.Normalized t u →
        ∃ x ∈ M.fibre t ∩ K, ((-A : ℝ) : EReal) ≤ u x := by
  classical
  obtain ⟨s, hs, hcov⟩ := M.finite_cover
  let K := ⋃ c ∈ s, ⋃ i, c.map '' c.vertexDomain i
  have hK : IsCompact K := by
    refine s.finite_toSet.isCompact_biUnion fun c _ => isCompact_iUnion fun i => ?_
    exact (c.isCompact_vertexDomain i).image_of_continuousOn
      (c.continuous.mono (c.vertexDomain_subset i))
  have hd : Disjoint K M.crossings := by
    rw [Set.disjoint_left]
    intro x hx
    obtain ⟨c, hc, hi⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, hx'⟩ := mem_iUnion.mp hi
    exact Set.disjoint_left.mp (M.vertex_disjoint (hs c hc) i) hx'
  choose B hB hpot using fun c : Chart X => c.exists_potential_bound
  let H := fun c : Chart X => 2 * (c.p + 1 : ℝ) * (2 * B c + 2)
  obtain ⟨A, hA⟩ := (s.finite_toSet.image H).bddAbove
  refine ⟨K, max 1 A, hK, hd, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  have hlen : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ c ∈ s, (c.p : ℝ) + 1 ≤ c.length t :=
    (s.eventually_all).mpr fun c _ => (c.eventually_length (c.p + 1)).mono fun _ h => h.1
  filter_upwards [self_mem_nhdsWithin, hcov, hlen,
    tendsto_logLength.eventually (eventually_ge_atTop 1)] with t ht hcover hT hL
  intro u hu
  obtain ⟨x, hx, hmax⟩ := hu.exists_near_max
  obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp (hcover hx)
  have hmem : x ∈ M.fibre t ∩ c.core := ⟨hx, hcx⟩
  rw [M.core_eq_image (hs c hc) ht] at hmem
  obtain ⟨z, hz, rfl⟩ := hmem
  have hr : Inside (c.length t) (radial z) :=
    fun j => (show (1 : ℝ) ≤ c.p + 4 by linarith [Nat.cast_nonneg (α := ℝ) c.p]).trans (hz.1 j)
  have hp : SlicePoint (u ∘ c.lift t) (radial z) (-1) := ⟨z, rfl, hz.2.2, hmax⟩
  obtain ⟨i, w, hw, hw', hhigh⟩ :=
    (hu.tubePsh ht (hs c hc) (hpot c)).vertex_of_point (hB c) hL (hT c hc) hr hp
  refine ⟨c.lift t w, ⟨M.lift_mem_fibre (hs c hc) ht
    ((vertex_inside (hT c hc) i).mem_tube hw hw'), ?_⟩, ?_⟩
  · exact mem_iUnion₂.mpr ⟨c, hc, mem_iUnion.mpr
      ⟨i, _, c.logParam_mem_vertexDomain ht (hT c hc) hw hw', rfl⟩⟩
  · have hle : H c ≤ A := hA (mem_image_of_mem H hc)
    exact (EReal.coe_le_coe_iff.mpr (neg_le_neg (hle.trans (le_max_right 1 A)))).trans hhigh

end Model
end UniformSkoda
