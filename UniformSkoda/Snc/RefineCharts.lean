module

public import UniformSkoda.Snc.RefineLabels
public import UniformSkoda.Snc.Potential
public import UniformSkoda.Snc.Strata

/-!
# Unchanged SNC coordinates and local potentials after splitting labels

The labelling in each germ can be lifted at its centre, since nearby
points of each hyperplane stay in that connected component. Conversely,
distinct branches through one point have distinct original labels.
This gives mutually inverse translations of the adapted polydiscs,
preserving the crossing locus, the atlas and all potential tests.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- The original local equation, with each label replaced by its piece
through the centre of the germ. -/
theorem simple_refined (x : X) (hx : S.π x = 0) :
    SimpleAt S.ψ S.π (fun a : S.RefinedLabel => a.carrier) x := by
  obtain ⟨e, he, hxe, J, l, u, hz, hu, hne, h⟩ := S.simple x hx
  have hmem (j : J) : x ∈ S.component (l j) :=
    (h.self_of_nhds.2 _).mpr ⟨j, rfl, hz j⟩
  let l' : J ↪ S.RefinedLabel :=
    ⟨fun j => S.labelAt (l j) x (hmem j),
      fun _ _ h' => l.injective (congrArg RefinedLabel.original h')⟩
  refine ⟨e, he, hxe, J, l', u, hz, hu, hne, ?_⟩
  obtain ⟨P, hP, _⟩ := S.exists_polydisc hx univ_mem
  have hn : P.map '' ball 0 1 ∈ 𝓝 x := by
    rw [← hP]
    exact (P.map.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans P.source)).mem_nhds ⟨0, mem_ball_self zero_lt_one, rfl⟩
  filter_upwards [h, hn] with y hy hys
  have lift (j : J) (hj : S.ψ (e y) j = 0) : y ∈ (l' j).carrier := by
    have hcomp : y ∈ S.component (l j) := (hy.2 _).mpr ⟨j, rfl, hj⟩
    obtain ⟨w, hw, rfl⟩ := hys
    change P.map w ∈ connectedComponentIn (S.component (l j)) x
    rw [← hP]
    exact P.same_component (ball_subset_closedBall hw) hcomp
  refine ⟨hy.1, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    obtain ⟨j, hel, hj⟩ := (hy.2 _).mp (a.subset ha)
    exact ⟨j, RefinedLabel.eq_of_mem (lift j hj) ha hel, hj⟩
  · rintro ⟨j, rfl, hj⟩
    exact lift j hj

/-- The same family with one label for each connected component of
each original branch. -/
@[expose] def «refine» : Family E X S.RefinedLabel d where
  ψ := S.ψ
  π := S.π
  continuous := S.continuous
  proper := S.proper
  connected := S.connected
  component := RefinedLabel.carrier
  nonempty := RefinedLabel.nonempty
  vertical a := a.subset.trans (S.vertical _)
  simple := S.simple_refined
  frames := S.frames
  covered := S.covered

theorem refine_component_preconnected (a : S.RefinedLabel) :
    IsPreconnected (S.refine.component a) :=
  a.preconnected

theorem refine_component_connected (a : S.RefinedLabel) : IsConnected (S.refine.component a) :=
  ⟨a.nonempty, a.preconnected⟩

theorem component_eq_union_refine (i : I) :
    S.component i = ⋃ a : S.RefinedLabel, ⋃ (_ : a.original = i), S.refine.component a := by
  ext x
  constructor
  · intro hx
    exact mem_iUnion₂.mpr ⟨S.labelAt i x hx, rfl, S.mem_labelAt hx⟩
  · intro hx
    obtain ⟨a, rfl, ha⟩ := mem_iUnion₂.mp hx
    exact a.subset ha

@[simp] theorem refine_fibre (t : ℂ) : S.refine.fibre t = S.fibre t := rfl

@[simp] theorem refine_frames : S.refine.frames = S.frames := rfl

@[simp] theorem refine_normalized (t : ℂ) (u : X → EReal) :
    S.refine.Normalized t u ↔ S.Normalized t u :=
  Iff.rfl

@[simp] theorem refine_crossings : S.refine.crossings = S.crossings := by
  ext x
  constructor
  · rintro ⟨a, b, hne, ha, hb⟩
    exact ⟨a.original, b.original, fun he => hne (RefinedLabel.eq_of_mem ha hb he),
      a.subset ha, b.subset hb⟩
  · rintro ⟨i, j, hne, hi, hj⟩
    exact ⟨S.labelAt i x hi, S.labelAt j x hj, fun he => hne (congrArg RefinedLabel.original he),
      S.mem_labelAt hi, S.mem_labelAt hj⟩

namespace Polydisc

variable {S} (P : S.Polydisc) (Q : S.refine.Polydisc)

/-- Lift a chart, without changing its coordinates. -/
@[expose] def «refine» : S.refine.Polydisc where
  p := P.p
  q := P.q
  dim := P.dim
  map := P.map
  source := P.source
  analytic := P.analytic
  inverse := P.inverse
  a := P.a
  a_ne := P.a_ne
  equation := P.equation
  label := P.refinedLabel
  branches z hz a := by
    constructor
    · intro ha
      obtain ⟨j, he, hj⟩ := (P.branches z hz _).mp (a.subset ha)
      exact ⟨j, RefinedLabel.eq_of_mem (P.mem_refinedLabel hz j hj) ha he, hj⟩
    · rintro ⟨j, rfl, hj⟩
      exact P.mem_refinedLabel hz j hj

/-- Distinct local branches cannot be disjoint pieces of one old label,
since both contain the centre. -/
@[expose] def originalLabel : Option (Fin Q.p) ↪ I where
  toFun j := (Q.label j).original
  inj' i j he := Q.label.injective
    (RefinedLabel.eq_of_mem (Q.centre_label i) (Q.centre_label j) he)

/-- Recover the original labelling of a chart. -/
@[expose] def forget : S.Polydisc where
  p := Q.p
  q := Q.q
  dim := Q.dim
  map := Q.map
  source := Q.source
  analytic := Q.analytic
  inverse := Q.inverse
  a := Q.a
  a_ne := Q.a_ne
  equation := Q.equation
  label := Q.originalLabel
  branches z hz i := by
    constructor
    · intro hi
      obtain ⟨j, he, hj⟩ := (Q.branches z hz (S.labelAt i (Q.map z) hi)).mp (S.mem_labelAt hi)
      exact ⟨j, congrArg RefinedLabel.original he, hj⟩
    · rintro ⟨j, rfl, hj⟩
      exact (Q.label j).subset ((Q.branches z hz _).mpr ⟨j, rfl, hj⟩)

@[simp] theorem refine_forget : P.refine.forget = P := rfl

@[simp] theorem forget_refine : Q.forget.refine = Q := by
  have hl : Q.forget.refinedLabel = Q.label := by
    ext j : 1
    exact RefinedLabel.eq_of_mem (Q.forget.refine.centre_label j) (Q.centre_label j) rfl
  unfold Polydisc.refine
  congr 1

@[simp] theorem refine_toChart (V : Frame X)
    (hm : MapsTo P.map (closedBall 0 1) V.domain) :
    P.refine.toChart V hm = P.toChart V hm := rfl

@[simp] theorem forget_toChart (V : Frame X)
    (hm : MapsTo Q.map (closedBall 0 1) V.domain) :
    Q.forget.toChart V hm = Q.toChart V hm := rfl

@[simp] theorem refine_param (t : ℂ) : P.refine.param t = P.param t := rfl

@[simp] theorem forget_param (t : ℂ) : Q.forget.param t = Q.param t := rfl

end Polydisc

/-- In both directions, only the labels of the adapted chart change. -/
@[expose] def refinePolydiscEquiv : S.Polydisc ≃ S.refine.Polydisc where
  toFun := Polydisc.refine
  invFun := Polydisc.forget
  left_inv := Polydisc.refine_forget
  right_inv := Polydisc.forget_refine

@[simp] theorem refine_atlas : S.refine.atlas = S.atlas := by
  ext c
  constructor
  · rintro ⟨Q, V, hV, hm, rfl⟩
    exact ⟨Q.forget, V, hV, hm, rfl⟩
  · rintro ⟨P, V, hV, hm, rfl⟩
    exact ⟨P.refine, V, hV, hm, rfl⟩

@[simp] theorem refine_model : S.refine.model = S.model := by
  unfold model
  congr 1
  · exact S.refine_crossings
  · exact S.refine_atlas

end UniformSkoda.Snc.Family
