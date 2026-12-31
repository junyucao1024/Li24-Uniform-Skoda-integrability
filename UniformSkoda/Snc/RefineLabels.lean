module

public import UniformSkoda.Snc.Atlas
import UniformSkoda.Coordinates

/-!
# Splitting disconnected labels of an SNC family

Li §2.1 uses irreducible components of the reduced central divisor.
The germwise definition of `Family` also permits one label for several
disjoint components. We split each label into its connected components.
A closed coordinate hyperplane section is connected, so a chart sees
only one piece of each old label. Compactness then makes the new set of
labels finite, even without an a priori finiteness assumption.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- One connected component of a labelled branch, retaining its original label. -/
@[ext] structure RefinedLabel where
  original : I
  carrier : Set X
  witness : ∃ x ∈ S.component original, carrier = connectedComponentIn (S.component original) x

/-- The refined label through a point of the original component. -/
@[expose] def labelAt (i : I) (x : X) (hx : x ∈ S.component i) : S.RefinedLabel :=
  ⟨i, connectedComponentIn (S.component i) x, x, hx, rfl⟩

theorem mem_labelAt {i : I} {x : X} (hx : x ∈ S.component i) :
    x ∈ (S.labelAt i x hx).carrier :=
  mem_connectedComponentIn hx

namespace RefinedLabel

variable {S} (a : S.RefinedLabel)

theorem nonempty : a.carrier.Nonempty := by
  obtain ⟨x, hx, he⟩ := a.witness
  exact ⟨x, he.symm ▸ mem_connectedComponentIn hx⟩

theorem preconnected : IsPreconnected a.carrier := by
  obtain ⟨_, _, he⟩ := a.witness
  rw [he]
  exact isPreconnected_connectedComponentIn

theorem subset : a.carrier ⊆ S.component a.original := by
  obtain ⟨_, _, he⟩ := a.witness
  rw [he]
  exact connectedComponentIn_subset _ _

theorem eq_component {x : X} (hx : x ∈ a.carrier) :
    a.carrier = connectedComponentIn (S.component a.original) x := by
  obtain ⟨_, _, he⟩ := a.witness
  rw [he] at hx ⊢
  exact connectedComponentIn_eq hx

theorem eq_of_mem {a b : S.RefinedLabel} {x : X} (ha : x ∈ a.carrier)
    (hb : x ∈ b.carrier) (he : a.original = b.original) : a = b := by
  apply RefinedLabel.ext he
  rw [a.eq_component ha, b.eq_component hb, he]

end RefinedLabel

namespace Polydisc

variable {S} (P : S.Polydisc)

theorem centre_label (j : Option (Fin P.p)) : P.map 0 ∈ S.component (P.label j) :=
  (P.branches 0 (mem_closedBall_self zero_le_one) _).mpr ⟨j, rfl, rfl⟩

/-- The centre picks the unique piece of each branch visible in the chart. -/
@[expose] def refinedLabel : Option (Fin P.p) ↪ S.RefinedLabel where
  toFun j := S.labelAt (P.label j) (P.map 0) (P.centre_label j)
  inj' _ _ he := P.label.injective (congrArg RefinedLabel.original he)

/-- All points on a local branch belong to the piece containing the centre. -/
theorem mem_refinedLabel {z : Ambient P.p P.q} (hz : z ∈ closedBall 0 1)
    (j : Option (Fin P.p)) (hj : z.1 j = 0) : P.map z ∈ (P.refinedLabel j).carrier := by
  let A := closedBall (0 : Ambient P.p P.q) 1 ∩ {w | w.1 j = 0}
  have hc : Convex ℝ A := by
    refine (convex_closedBall _ _).inter ?_
    intro x hx y hy a b _ _ _
    change x.1 j = 0 at hx
    change y.1 j = 0 at hy
    simp [hx, hy]
  have hi : IsPreconnected (P.map '' A) :=
    hc.isPreconnected.image _ (P.map.continuousOn.mono (inter_subset_left.trans P.source))
  have hs : P.map '' A ⊆ S.component (P.label j) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (P.branches w hw.1 _).mpr ⟨j, rfl, hw.2⟩
  have h0 : P.map 0 ∈ P.map '' A := ⟨0, ⟨mem_closedBall_self zero_le_one, rfl⟩, rfl⟩
  exact hi.subset_connectedComponentIn h0 hs ⟨z, ⟨hz, hj⟩, rfl⟩

theorem same_component {z : Ambient P.p P.q} (hz : z ∈ closedBall 0 1) {i : I}
    (hx : P.map z ∈ S.component i) :
    P.map z ∈ connectedComponentIn (S.component i) (P.map 0) := by
  obtain ⟨j, rfl, hj⟩ := (P.branches z hz i).mp hx
  exact P.mem_refinedLabel hz j hj

end Polydisc

/-- Compactness bounds the number of pieces by the total number of
coordinate branches in a finite cover. -/
theorem finite_refinedLabels : Finite S.RefinedLabel := by
  classical
  let U := fun P : S.Polydisc => P.map '' ball 0 1
  have ho (P : S.Polydisc) : IsOpen (U P) :=
    P.map.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans P.source)
  have hc : S.fibre 0 ⊆ ⋃ P, U P := by
    intro x hx
    obtain ⟨P, rfl, _⟩ := S.exists_polydisc hx univ_mem
    exact mem_iUnion.mpr ⟨P, 0, mem_ball_self zero_lt_one, rfl⟩
  obtain ⟨s, hs⟩ := S.model.isCompact_central.elim_finite_subcover U ho hc
  let f : (Σ P : ↥s, Option (Fin P.val.p)) → S.RefinedLabel :=
    fun b => b.1.val.refinedLabel b.2
  apply Finite.of_surjective f
  intro a
  obtain ⟨x, hx⟩ := a.nonempty
  obtain ⟨P, hP, w, hw, rfl⟩ := mem_iUnion₂.mp (hs (S.vertical a.original (a.subset hx)))
  obtain ⟨j, he, hj⟩ := (P.branches w (ball_subset_closedBall hw) _).mp (a.subset hx)
  exact ⟨⟨⟨P, hP⟩, j⟩, RefinedLabel.eq_of_mem
    (P.mem_refinedLabel (ball_subset_closedBall hw) j hj) hx he⟩

noncomputable instance : Fintype S.RefinedLabel := by
  letI := S.finite_refinedLabels
  exact Fintype.ofFinite _

theorem surjective_original : Function.Surjective (fun a : S.RefinedLabel => a.original) := by
  intro i
  obtain ⟨x, hx⟩ := S.nonempty i
  exact ⟨S.labelAt i x hx, rfl⟩

instance [Nonempty I] : Nonempty S.RefinedLabel := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a, _⟩ := S.surjective_original i
  exact ⟨a⟩

include S in
theorem finite_labels : Finite I :=
  Finite.of_surjective _ S.surjective_original

end UniformSkoda.Snc.Family
