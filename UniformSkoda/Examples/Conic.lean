module

public import UniformSkoda.Examples.ConicGeometry
public import UniformSkoda.Fibre
public import UniformSkoda.Snc.Potential

/-!
# A positive-dimensional example of the family in Theorem 2.9

The local potentials come from the Fubini–Study potential on each
projective patch and the squared norm on the base. On an individual
fibre the second term is constant, so the projective disc test gives
the disc test in the total space without changing the supremum.
-/

public section
noncomputable section

open Set Filter IsManifold Metric MeasureTheory
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- Potential of the product metric restricted to a projective patch. -/
@[expose] def frame (i : Fin 3) : Snc.Frame X where
  domain := project ⁻¹' patch i
  isOpen := (open_patch i).preimage continuous_project
  pot x := fsPotential 1 (lift i (project x)) + ‖π x‖ ^ 2
  continuous := (continuousOn_fsPotential (contMDiffOn_lift_project i).continuousOn
    (fun _ hx => lift_ne_zero hx) 1).add (continuous_π.norm.pow 2).continuousOn

/-- The degeneration of a smooth plane conic into two transverse lines. -/
@[expose] def S : Snc.Family E X (Fin 2) 2 where
  ψ := ContinuousLinearEquiv.refl ℂ E
  π := π
  continuous := continuous_π
  proper := ⟨1, one_pos, proper.isCompact_preimage (isCompact_closedBall _ _)⟩
  connected := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (connected_fibre ht).isPreconnected
  component := component
  nonempty i := ⟨node, node_mem i⟩
  vertical _ _ h := h.1
  simple := simple
  frames := range frame
  covered x _ := by
    obtain ⟨i, hi⟩ := cover (project x)
    exact ⟨frame i, mem_range_self _, hi⟩

theorem project_image (t : ℂ) : project '' S.fibre t = fibre t := project_image_preimage t

theorem crossings_eq : S.crossings = {node} := by
  ext x
  rw [← inter_eq_node]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨hi, hj⟩
    · exact ⟨hj, hi⟩
    · exact (hij rfl).elim
  · exact fun h => ⟨0, 1, zero_ne_one, h.1, h.2⟩

theorem node_mem_crossings : node ∈ S.crossings := by rw [crossings_eq]; exact mem_singleton node

/-- A whole affine line embeds in each fibre, including the central one. -/
theorem line_embedding (t : ℂ) : Set.MapsTo (line 0 t) univ (S.fibre t) ∧
    Function.Injective (line 0 t) := by
  refine ⟨fun w _ => line_time (i := 0) (by decide) t w, ?_⟩
  intro w v h
  have he := congrArg (coords 0) h
  simp only [line, coords_param] at he
  exact congrFun he 1

/-- Translating the upper bound together with the potential leaves the
deficit unchanged. In particular this also holds at a pole. -/
private theorem circle_shift {φ ψ : ℂ → EReal} {U : Set ℂ} (b : ℝ)
    (hφ : CircleSubmeanOn φ U) (he : ∀ z ∈ U, ψ z = φ z + (b : EReal)) :
    CircleSubmeanOn ψ U := by
  intro c r hr hU C hC
  have hc (z) (hz : z ∈ closedBall c r) : φ z ≤ ((C - b : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), ← he _ (hU hz)]
    exact hC z hz
  have hd (z) (hz : z ∈ closedBall c r) :
      (C : EReal) - ψ z = ((C - b : ℝ) : EReal) - φ z := by
    rw [he _ (hU hz)]
    cases φ z with
    | bot => rw [EReal.bot_add, EReal.coe_sub_bot, EReal.coe_sub_bot]
    | top => simp
    | coe a => rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring
  have hd' (θ : ℝ) := hd _ (circleMap_mem_closedBall c hr.le θ)
  simpa only [hd', hd _ (mem_closedBall_self hr.le)] using hφ c r hr hU (C-b) hc

/-- A normalized potential on the original projective fibre satisfies all
disc tests in the explicitly constructed three-chart family. -/
theorem normalized_project {t : ℂ} {u : Point 3 → EReal}
    (hu : Normalized (fibre t) 1 t u) : S.Normalized t (u ∘ project) := by
  have hmap := mapsTo_iff_image_subset.mpr (project_image t).le
  refine ⟨hu.1.comp continuous_project.continuousOn hmap, ?_, ?_⟩
  · rw [image_comp, project_image]
    exact hu.2.1
  rintro _ ⟨i, rfl⟩ U hU f hf hm
  have hp : MapsTo f U (project ⁻¹' patch i) := fun _ hz => (hm hz).2
  have h := hu.2.2 U hU (project ∘ f) (hmap.comp (fun _ hz => (hm hz).1))
    (fun z => lift i (project (f z))) (differentiableOn_lift_disc i hf hp)
    (fun _ hz => ⟨lift_ne_zero (hp hz), mk_lift (hp hz)⟩) i (fun _ hz => lift_self (hp hz))
  refine circle_shift (‖t‖ ^ 2 / logLength t) h ?_
  intro z hz
  simp only [Function.comp_apply, frame, show π (f z) = t from (hm hz).1, add_div,
    EReal.coe_add, add_assoc]

end UniformSkoda.Examples.Conic
