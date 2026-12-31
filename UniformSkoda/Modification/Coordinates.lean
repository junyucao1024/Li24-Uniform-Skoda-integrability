module

public import UniformSkoda.Modification.Division

/-!
# Labelling the toroidal coordinates

We use entry zero for the invertible factor. Thus a local equation for
an absent component can be the constant one. Independence of the actual
vanishing coordinates follows by lifting the prescribed vector through
the injection of a subset of chart coordinates.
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
  {I : Type*} {d : ℕ}
 [Fintype I]

namespace Ground

variable {S : Ground E X I d}

@[expose] def inc (i : I) : Idx (Fintype.card I) := ((Fintype.equivFin I) i).succ

theorem inc_inj : Function.Injective (inc (I := I)) :=
  fun _ _ h => (Fintype.equivFin I).injective (Fin.succ_injective _ h)

theorem inc_ne (i : I) : inc i ≠ 0 := Fin.succ_ne_zero _

theorem inc_cases (k : Idx (Fintype.card I)) : k = 0 ∨ ∃ i : I, k = inc i := by
  cases k using Fin.cases with
  | zero => exact .inl rfl
  | succ j => exact .inr ⟨(Fintype.equivFin I).symm j, by simp [inc]⟩

@[expose] def weight (S : Ground E X I d) : Weight (Fintype.card I) where
  m := Fin.cases 1 (fun k => S.m ((Fintype.equivFin I).symm k))
  pos k := by
    cases k using Fin.cases with
    | zero => exact Nat.zero_lt_one
    | succ i => exact S.pos _
  unit := rfl

theorem multiplicity (S : Ground E X I d) (i : I) : S.weight.m (inc i) = S.m i := by
  simp [weight,inc]

namespace Piece

variable (P Q : S.Piece) {x : X}

@[expose] def tuple (x : X) : Tuple (Fintype.card I) :=
  Fin.cases (P.a x) (fun k => P.eqn ((Fintype.equivFin I).symm k) x)

@[expose] def ratio (x : X) : Tuple (Fintype.card I) :=
  Fin.cases 1 (fun k => P.transition Q ((Fintype.equivFin I).symm k) x)

theorem tuple_inc (x : X) (i : I) : P.tuple x (inc i) = P.eqn i x := by simp [tuple,inc]

theorem ratio_inc (x : X) (i : I) : P.ratio Q x (inc i) = P.transition Q i x := by
  simp [ratio,inc]

theorem product (hx : x ∈ P.U) : S.weight.prod (P.tuple x) = S.π x := by
  rw [Weight.prod, Fin.prod_univ_succ, S.weight.unit, pow_one, P.equation x hx]
  congr 1
  calc
    _ = ∏ i, P.eqn i x ^ S.m i := by
      symm
      exact Fintype.prod_equiv (Fintype.equivFin I) _ _ fun i => by
        rw [← show inc i = ((Fintype.equivFin I) i).succ from rfl,P.tuple_inc,S.multiplicity]
    _ = _ := (Fintype.prod_of_injective P.label P.label.injective _ _
      (fun i hi => by rw [P.eqn_absent hi,one_pow])
      (fun j => by rw [P.eqn_label])).symm

theorem input_change (hp : x ∈ P.U) (hq : x ∈ Q.U) (τ : ℂ) :
    input (Q.tuple x) τ = P.ratio Q x * input (P.tuple x) τ := by
  funext k
  rcases inc_cases (I := I) k with rfl|⟨i,rfl⟩
  · simp [ratio]
  rw [Pi.mul_apply, input_of_ne _ _ (inc_ne i), input_of_ne _ _ (inc_ne i),
    P.ratio_inc, P.tuple_inc, Q.tuple_inc, mul_comm, (P.transition_spec Q hp hq i).2]

theorem ratio_ne (hp : x ∈ P.U) (hq : x ∈ Q.U) (k : Idx (Fintype.card I)) :
    P.ratio Q x k ≠ 0 := by
  rcases inc_cases (I := I) k with rfl|⟨i,rfl⟩
  · exact one_ne_zero
  rw [P.ratio_inc]
  exact P.transition_ne Q hp hq i

theorem ratio_refl (hp : x ∈ P.U) : P.ratio P x = 1 := by
  funext k
  rcases inc_cases (I := I) k with rfl|⟨i,rfl⟩
  · rfl
  exact (P.ratio_inc P x i).trans (P.transition_refl hp i)

theorem tuple_hol (hp : x ∈ P.U) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Tuple (Fintype.card I)) ω P.tuple x := by
  apply contMDiffAt_pi_module_iff.mpr
  intro k
  rcases inc_cases (I := I) k with rfl|⟨i,rfl⟩
  · exact P.scalar x hp
  simp only [P.tuple_inc]
  exact P.hol_eqn hp i

theorem ratio_hol (hp : x ∈ P.U) (hq : x ∈ Q.U) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Tuple (Fintype.card I)) ω (P.ratio Q) x := by
  apply contMDiffAt_pi_module_iff.mpr
  intro k
  rcases inc_cases (I := I) k with rfl|⟨i,rfl⟩
  · exact contMDiffAt_const
  simp only [P.ratio_inc]
  exact (P.transition_spec Q hp hq i).1

omit [Fintype I] in
theorem analytic_read {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : X → G} (hp : x ∈ P.U) (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,G) ω f x) :
    AnalyticAt ℂ (f ∘ P.e.symm) (P.e x) :=
  (contMDiffAt_iff_contDiffAt.mp
    (h.comp_of_eq (P.inverse _ hp) (P.e.left_inv (P.source hp)))).analyticAt

theorem transverse (hp : x ∈ P.U) : Transverse (P.tuple ∘ P.e.symm) (P.e x) := by
  have h := P.analytic_read hp (P.tuple_hol hp)
  refine ⟨h, fun v => ?_⟩
  let a := Function.extend (fun j : P.J => j.val)
    (fun j => v (inc (P.label j))) (fun _ => 0)
  refine ⟨a,fun k hk => ?_⟩
  rw [Function.comp_apply, P.e.left_inv (P.source hp)] at hk
  rcases inc_cases (I := I) k with rfl|⟨i,rfl⟩
  · exact (P.nz x hp hk).elim
  rw [P.tuple_inc] at hk
  obtain ⟨j,rfl,_⟩ := (P.labels x hp i).mp ((P.eqn_zero hp i).mp hk)
  have he : (fun z => (P.tuple ∘ P.e.symm) z (inc (P.label j))) =ᶠ[𝓝 (P.e x)]
      (ContinuousLinearMap.proj j.val : Disc d →L[ℂ] ℂ) := by
    filter_upwards [P.e.open_target.eventually_mem (P.e.map_source (P.source hp))] with z hz
    rw [Function.comp_apply,P.tuple_inc,P.eqn_label,P.e.right_inv hz]
    rfl
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_apply h.differentiableAt, ContinuousLinearMap.fderiv] at hh
  exact (DFunLike.congr_fun hh a).trans (Subtype.val_injective.extend_apply
    (fun k : P.J => v (inc (P.label k))) (fun _ => 0) j)

end Piece
end Ground

end UniformSkoda.Toroidal
