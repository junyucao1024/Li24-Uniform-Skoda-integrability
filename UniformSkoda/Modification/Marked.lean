module

public import UniformSkoda.Modification.Initial
public import UniformSkoda.Modification.Stratum

/-!
# Retain the prescribed normalized coordinates in a finite cover

Adjoining this one chart makes the equal-ratio point of the exceptional
torus intrinsic to the polydisc in Lemma 2.6, regardless of the choices
in the rest of the covering.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace X] [ChartedSpace E X]
  {I : Type*} {n : ℕ}

  {S : Snc.Family E X I (n+1)} {G : S.AmbientMetric}

open Metric

open Ground

theorem coordinate_block {p q d : ℕ} (hd : p + q + 1 = d) :
    ∃ (J : Finset (Fin d)) (B : Option (Fin p) ≃ J)
      (L : Ambient p q ≃L[ℂ] Disc d), ∀ z i, L z (B i) = z.1 i := by
  let e : (Option (Fin p) ⊕ Fin q) ≃ Fin d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_option,Fintype.card_fin]; omega)
  let L : Ambient p q ≃L[ℂ] Disc d :=
    ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm)).toContinuousLinearEquiv
  let j : Option (Fin p) ↪ Fin d := ⟨fun i => e (.inl i),e.injective.comp Sum.inl_injective⟩
  obtain ⟨J,B,hb⟩ := index_finset j
  refine ⟨J,B,L,fun z i => ?_⟩
  rw [hb]
  change ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm z)
    (e.symm (e (.inl i))) = _
  rw [e.symm_apply_apply]
  rfl

theorem Ground.prepare_marked {d : ℕ} {U : Ground E X I d} (hs : U.Normal)
    (P : U.Piece) {x : X} (hx : x ∈ P.U) :
    ∃ R : U.Prepared, ∃ b, R.P b = P ∧ (R.bump b).ρ x ≠ 0 := by
  obtain ⟨R⟩ := U.prepare hs
  obtain ⟨a,ha⟩ := Cutoff.exists_one P.e P.isOpen P.source P.hol hx
  let T := Σ Q : U.Piece, Cutoff E Q.U
  let Q : Fin (R.size+1) → T := Fin.cases ⟨P,a⟩ (fun i => ⟨R.P i,R.bump i⟩)
  refine ⟨⟨_,fun i => (Q i).1,fun i => (Q i).2,?_⟩,0,?_,?_⟩
  · intro y hy
    obtain ⟨b,hb⟩ := R.cover y hy
    exact ⟨b.succ,by simp [Q,hb]⟩
  · simp [Q]
  simp [Q,ha]

namespace Window

variable (A : Window S) (hg : G.HasPotentials)

@[expose] def z (i : Option (Fin A.P.p)) (x : X) := (A.P.map.symm x).1 i

theorem piece :
    ∃ P : (initial S G hg).Piece, A.P.map 0 ∈ P.U ∧
      ∀ j, P.eqn (A.P.label j) = A.z j := by
  obtain ⟨J,B,L,hL⟩ := coordinate_block A.P.dim
  let e := A.P.map.symm.trans L.toHomeomorph.toOpenPartialHomeomorph
  let l := B.symm.toEmbedding.trans A.P.label
  have he (x : X) (i) : e x (B i) = A.z i x := hL _ _
  have hm (w : Ambient A.P.p A.P.q) (hw : w ∈ ball 0 1) (i) :
      e (A.P.map w) (B i) = w.1 i := by
    rw [he,z,A.P.map.left_inv (A.P.source (ball_subset_closedBall hw))]
  let P : (initial S G hg).Piece := {
    e := e
    U := A.frameOn.domain
    isOpen := A.frameOn.isOpen
    source := fun _ hx => ⟨(A.parameter hx).2,trivial⟩
    hol := fun x hx => L.contDiff.contDiffAt.contMDiffAt.comp x (A.inverse hx)
    inverse := fun x hx => (A.P.analytic _ (ball_subset_closedBall (A.parameter hx).1)).comp_of_eq
      L.symm.contDiff.contDiffAt.contMDiffAt (L.symm_apply_apply _)
    J := J
    label := l
    a := fun _ => A.P.a
    scalar := fun _ _ => contMDiffAt_const
    nz := fun _ _ => A.P.a_ne
    equation := by
      rintro _ ⟨w,hw,rfl⟩
      exact (A.P.equation w (ball_subset_closedBall hw)).trans
        (congrArg (A.P.a * ·) (Fintype.prod_equiv B _ _ fun i => by
          change w.1 i = e (A.P.map w) (B i) ^ 1
          rw [hm w hw i,pow_one]))
    labels := by
      rintro _ ⟨w,hw,rfl⟩ i
      change A.P.map w ∈ S.component i ↔ _
      rw [A.P.branches w (ball_subset_closedBall hw)]
      constructor
      · rintro ⟨j,rfl,hj⟩
        exact ⟨B j,by simp [l],(hm w hw j).trans hj⟩
      rintro ⟨k,hk,hk'⟩
      exact ⟨B.symm k,hk,by rw [← hm w hw (B.symm k),B.apply_symm_apply]; exact hk'⟩
    V := A.frameOn
    frame := ⟨A,rfl⟩
    maps := Subset.rfl }
  refine ⟨P,mem_image_of_mem A.P.map (mem_ball_self one_pos),fun j => funext fun x => ?_⟩
  have hl : P.label (B j) = A.P.label j := by
    change l (B j) = _
    simp [l]
  rw [← hl,P.eqn_label]
  exact he x j

theorem marked [Fintype I] :
    ∃ R : (initial S G hg).Prepared, ∃ b, R.frames.ρ b (A.P.map 0) ≠ 0 ∧
      ∀ j x, R.frames.f b x (inc (A.P.label j)) = A.z j x := by
  obtain ⟨P,hp,he⟩ := A.piece hg
  obtain ⟨R,b,hb,ha⟩ := prepare_marked (initial_normal hg) P hp
  refine ⟨R,b,ha,fun j x => ?_⟩
  exact ((R.P b).tuple_inc x (A.P.label j)).trans
    (by rw [hb,he])

end Window

end UniformSkoda.Toroidal
