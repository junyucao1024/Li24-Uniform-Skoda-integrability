module

public import UniformSkoda.Examples.ConicComponents
public import UniformSkoda.Examples.PatchMass
public import UniformSkoda.Forms.FSPole

/-!
# The uniform exponential estimate at a node of a plane conic

The two central lines have zero weight. Both occur in any adapted
polydisc centred at the node, so the exponent in (4) is exactly one.
The logarithmic measure on such a polydisc has bounded positive mass.
After normalization the resulting probability satisfies the estimate
for all normalized potentials, including a pole at infinity.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- A single framed chart through the crossing, produced from the local
equations by the general adapted-coordinate construction. -/
@[expose] def nodeChart : S.Polydisc :=
  (S.exists_framed (x := node) node_base).choose

theorem nodeChart_framed : nodeChart.Framed :=
  (S.exists_framed (x := node) node_base).choose_spec.1

theorem nodeChart_centre : nodeChart.map 0 = node :=
  (S.exists_framed (x := node) node_base).choose_spec.2

theorem nodeChart_labels : nodeChart.labels = Finset.univ := by
  ext i
  rw [nodeChart.mem_labels_iff, nodeChart_centre]
  exact iff_of_true (node_mem i) (Finset.mem_univ _)

theorem nodeChart_p : nodeChart.p = 1 := by
  have h := congrArg Finset.card nodeChart_labels
  simpa [Snc.Family.Polydisc.labels] using h

theorem nodeChart_q : nodeChart.q = 0 := by
  have h := nodeChart.dim
  rw [nodeChart_p] at h
  omega

private theorem mem_filter {α : Type*} {s : Finset α} {x : α} {p : α → Prop}
    {D : DecidablePred p} (h : x ∈ s ∧ p x) : x ∈ @Finset.filter α p D s := by
  let _ := D
  exact Finset.mem_filter.mpr h

theorem exponent_zero : S.exponent (fun _ => 0) = 1 := by
  classical
  unfold Snc.Family.exponent
  apply le_antisymm
  · apply Finset.sup_le
    intro J _
    have h := J.card_le_univ
    rw [Fintype.card_fin] at h
    omega
  · have he : (1 : ℕ) = (Finset.univ : Finset (Fin 2)).card - 1 := by simp
    rw [he]
    apply Finset.le_sup (f := fun J : Finset (Fin 2) => J.card - 1)
    apply mem_filter
    exact ⟨Finset.mem_univ _, Finset.univ_nonempty,
      ⟨node, fun i _ => node_mem i⟩, fun _ _ => rfl⟩

theorem nodeChart_maximal : nodeChart.p = S.exponent (fun _ => 0) :=
  nodeChart_p.trans exponent_zero.symm

/-- After the single logarithmic factor of (4), the chart mass is
uniformly bounded above and away from zero. -/
theorem node_mass_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal c ≤ nodeChart.patchMeasure t univ ∧
        nodeChart.patchMeasure t univ ≤ ENNReal.ofReal C :=
  nodeChart.patchMass_bounds nodeChart_maximal

/-- Uniform exponential integrability for every normalized potential
on the smooth conic, for the probability carried by the node chart. -/
theorem node_probability_estimate :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      IsProbabilityMeasure (nodeChart.patchProbability t) ∧
      nodeChart.patchProbability t (S.fibre t)ᶜ = 0 ∧
      ∀ u, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂nodeChart.patchProbability t) ≤
          ENNReal.ofReal C :=
  nodeChart.patchProbability_estimate nodeChart_maximal nodeChart_framed

/-- The first coordinate section gives a pole on the second point at
infinity. The exact pole locus on the full conic is retained. -/
theorem exists_coordinate_pole {t : ℂ} (ht : 0 < logLength t) :
    ∃ u : Point 3 → EReal, Normalized (fibre t) 1 t u ∧
      S.Normalized t (u ∘ project) ∧
      (∀ x ∈ S.fibre t, u (project x) = ⊥ ↔ project x ∉ patch 0) ∧
      ∃ x ∈ S.fibre t, u (project x) = ⊥ := by
  obtain ⟨P, hP, hi⟩ := exists_in_patch t
  obtain ⟨u, hu, hp⟩ := exists_normalized_pole (fibre_compact t)
    (i := 0) ⟨P, hP, hi⟩ (m := 1) one_pos ht
  have hm := mapsTo_iff_image_subset.mpr (project_image t).le
  refine ⟨u, hu, normalized_project hu, fun _ hx => hp _ (hm hx), ?_⟩
  obtain ⟨Q, hQ, ho⟩ := exists_outside_patch t
  obtain ⟨x, hx, rfl⟩ := (project_image t).ge hQ
  exact ⟨x, hx, (hp _ hQ).mpr ho⟩

/-- The uniform bound applies to a genuine singular potential on every
sufficiently small nonzero fibre. -/
theorem node_pole_estimate :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      IsProbabilityMeasure (nodeChart.patchProbability t) ∧
      nodeChart.patchProbability t (S.fibre t)ᶜ = 0 ∧
      ∃ u : X → EReal, S.Normalized t u ∧ (∃ x ∈ S.fibre t, u x = ⊥) ∧
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂nodeChart.patchProbability t) ≤
          ENNReal.ofReal C := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := node_probability_estimate
  refine ⟨min δ 1, α, C, lt_min hδ one_pos, hα, hC, ?_⟩
  intro t ht ht'
  obtain ⟨hd, h1⟩ := lt_min_iff.mp ht'
  obtain ⟨hprob, hnull, hb⟩ := h t ht hd
  obtain ⟨u, _, hu, _, hp⟩ := exists_coordinate_pole (t := t) (neg_pos.mpr (Real.log_neg ht h1))
  exact ⟨hprob, hnull, u ∘ project, hu, hp, hb _ hu⟩

end UniformSkoda.Examples.Conic
