module

public import UniformSkoda.LogDomain
public import UniformSkoda.Reduction.Analytic
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Centring a normal crossings equation

Move the coordinates vanishing at the centre, with positive exponent, to the
first block of `Ambient p q`. The remaining factors have nonzero product at
the centre and can be absorbed in the analytic unit. The distinguished
coordinate `none` is then used to remove that unit.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace UniformSkoda.Reduction

variable {p q d : ℕ}

private theorem analytic_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] (f : ι → E → ℂ) (x : E)
    (h : ∀ i, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun z => ∏ i, f i z) x := by
  classical
  suffices ∀ s : Finset ι, AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := x))
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (h a).fun_mul ih

/-- Reorder a monomial translated by `a`. The number of independent
coordinates is `p + q`. Only the coordinates defining divisors through the
centre appear in the resulting monomial. -/
theorem reindex_monomial (a : Fin d → ℂ) (β : Fin d → ℕ)
    (hz : ∏ i, a i ^ β i = 0) :
    ∃ (p q : ℕ) (_ : p + q + 1 = d) (L : Ambient p q ≃L[ℂ] (Fin d → ℂ))
      (m : Option (Fin p) → ℕ) (U : Ambient p q → ℂ),
      (∀ i, 0 < m i) ∧ AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧
      ∀ z : Ambient p q, ∏ i, (L z i + a i) ^ β i = U z * ∏ i, z.1 i ^ m i := by
  classical
  let P : Fin d → Prop := fun i => a i = 0 ∧ 0 < β i
  have hne : Nonempty {i // P i} := by
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    exact ⟨i, by_contra fun ha => pow_ne_zero _ ha hi,
      Nat.pos_of_ne_zero fun h => by simp [h] at hi⟩
  let p := Fintype.card {i // P i} - 1
  let q := Fintype.card {i // ¬P i}
  have hcard : p + 1 = Fintype.card {i // P i} :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr hne)
  have hdim : p + q + 1 = d := by
    have h := Fintype.card_congr (Equiv.sumCompl P)
    rw [Fintype.card_sum, Fintype.card_fin] at h
    unfold q
    omega
  let A : Option (Fin p) ≃ {i // P i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, Fintype.card_fin, hcard])
  let B : Fin q ≃ {i // ¬P i} := (Fintype.equivFin _).symm
  let e := (Equiv.sumCongr A B).trans (Equiv.sumCompl P)
  let L : Ambient p q ≃L[ℂ] (Fin d → ℂ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm)).toContinuousLinearEquiv
  let m := fun i => β (A i)
  let f := fun (i : {i // ¬P i}) (z : Ambient p q) => (L z i + a i) ^ β i
  have hA (z : Ambient p q) (i : Option (Fin p)) : L z (A i) = z.1 i := by
    change ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm z)
      (e.symm (e (.inl i))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨p, q, hdim, L, m, fun z => ∏ i, f i z, fun i => (A i).property.2,
    analytic_product f 0 ?_, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro i
    have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i.val).comp
      L.toContinuousLinearMap).analyticAt (0 : Ambient p q)
    exact (h.fun_add analyticAt_const).fun_pow _
  · intro i _
    change (L 0 i + a i) ^ β i ≠ 0
    rw [map_zero, Pi.zero_apply, zero_add]
    by_cases h : β i = 0
    · simp [h]
    · exact pow_ne_zero _ (fun ha => i.property ⟨ha, Nat.pos_of_ne_zero h⟩)
  · intro z
    rw [← Fintype.prod_subtype_mul_prod_subtype P, mul_comm]
    congr 1
    symm
    refine Fintype.prod_equiv A _ _ fun i => ?_
    rw [hA, (A i).property.1, add_zero]

/-- Split the dependent coordinate off the ambient polydisc. -/
private noncomputable def separateFirst (p q : ℕ) : Ambient p q ≃L[ℂ] LogSpace p q × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ((z.1 ∘ some, z.2), z.1 none)
      invFun := fun z => (fun i => i.elim z.2 z.1.1, z.1.2)
      left_inv := by
        intro z
        exact Prod.ext (funext fun i => by cases i <;> rfl) rfl
      right_inv := by intro z; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- Remove a holomorphic unit from an equation already arranged in
`Ambient p q`, preserving the centre and every branch of the divisor. -/
theorem remove_unit {t u : Ambient p q → ℂ} {m : Option (Fin p) → ℕ}
    (hm : 0 < m none) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (ht : ∀ᶠ z in 𝓝 (0 : Ambient p q), t z = u z * ∏ i, z.1 i ^ m i) :
    ∃ e : OpenPartialHomeomorph (Ambient p q) (Ambient p q),
      0 ∈ e.source ∧ e 0 = 0 ∧
      AnalyticAt ℂ (e : Ambient p q → Ambient p q) 0 ∧
      AnalyticAt ℂ (e.symm : Ambient p q → Ambient p q) 0 ∧
      ∀ᶠ z in 𝓝 (0 : Ambient p q), t (e z) = ∏ i, z.1 i ^ m i := by
  let L := separateFirst p q
  let P : LogSpace p q → ℂ := fun z => ∏ i, z.1 i ^ m (some i)
  have hL : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
  have hform : ∀ᶠ z in 𝓝 (0 : LogSpace p q × ℂ),
      t (L.symm z) = u (L.symm z) * z.2 ^ m none * P z.1 := by
    filter_upwards [hL.eventually ht] with z hz
    rw [hz, Fintype.prod_option, ← mul_assoc]
    rfl
  have hu' : AnalyticAt ℂ (u ∘ L.symm) 0 :=
    hu.comp_of_eq (L.symm.analyticAt 0) (map_zero L.symm)
  obtain ⟨d, hd, hd0, hdA, hdS, _, hdE⟩ :=
    absorb_analytic_unit (x := (0 : LogSpace p q)) (t := t ∘ L.symm) (P := P) hm hu'
      (by change u (L.symm 0) ≠ 0; rwa [map_zero]) hform
  change d 0 = 0 at hd0
  change 0 ∈ d.source at hd
  have hdt : (0 : LogSpace p q × ℂ) ∈ d.target := hd0 ▸ d.map_source hd
  have hds : d.symm 0 = 0 := by simpa only [hd0] using d.left_inv hd
  let H := L.toHomeomorph.toOpenPartialHomeomorph
  let e := (H.trans d.symm).trans H.symm
  have h0 : 0 ∈ e.source := by
    refine ⟨⟨trivial, ?_⟩, trivial⟩
    change L 0 ∈ d.target
    rwa [map_zero]
  refine ⟨e, h0, ?_, ?_, ?_, ?_⟩
  · change L.symm (d.symm (L 0)) = 0
    rw [map_zero, hds, map_zero]
  · exact (L.symm.analyticAt _).comp (hdS.comp_of_eq (L.analyticAt _) (map_zero L))
  · exact (L.symm.analyticAt _).comp (hdA.comp_of_eq (L.analyticAt _) (map_zero L))
  · have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [hl.eventually hdE] with z hz
    rw [Fintype.prod_option]
    exact hz

end UniformSkoda.Reduction
