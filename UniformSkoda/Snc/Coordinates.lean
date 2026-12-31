module

public import UniformSkoda.Snc.Family
public import UniformSkoda.Reduction.Analytic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Recentring a labelled SNC chart and removing its unit

Li §2, local coordinates preceding Lemma 2.1. Reorder the divisorial
coordinates, translate the transverse coordinates and absorb the unit in
the first divisorial coordinate. The coordinate change preserves the
zero set of each individual coordinate and hence every global label.
-/

public section
noncomputable section

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d p q : ℕ}

/-- Order the coordinate factors in an arbitrary finite subset of the
coordinate indices. The first block is in bijection with that subset. -/
private theorem reorder (J : Finset (Fin d)) [Nonempty J] :
    ∃ p q : ℕ, p + q + 1 = d ∧
      ∃ (A : Option (Fin p) ≃ J) (L : Ambient p q ≃L[ℂ] (Fin d → ℂ)),
        ∀ z i, L z (A i) = z.1 i := by
  classical
  let P : Fin d → Prop := fun i => i ∈ J
  let p := Fintype.card J - 1
  let q := Fintype.card {i // ¬ P i}
  have hp : p + 1 = Fintype.card J :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance)
  have hdim : p + q + 1 = d := by
    have h := Fintype.card_congr (Equiv.sumCompl P)
    rw [Fintype.card_sum, Fintype.card_fin] at h
    change Fintype.card J + q = d at h
    omega
  let A : Option (Fin p) ≃ J := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, Fintype.card_fin, hp])
  let B := (Fintype.equivFin {i // ¬ P i}).symm
  let e := (Equiv.sumCongr A B).trans (Equiv.sumCompl P)
  let L : Ambient p q ≃L[ℂ] (Fin d → ℂ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm)).toContinuousLinearEquiv
  refine ⟨p, q, hdim, A, L, fun z i => ?_⟩
  change ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm z)
    (e.symm (e (.inl i))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Recenter an arbitrary maximal chart and retain the branch labels
in its translated and reordered product coordinates. -/
theorem SimpleAt.recenter {ψ : E ≃L[ℂ] (Fin d → ℂ)} {π : X → ℂ}
    {D : I → Set X} {x : X} (h : SimpleAt ψ π D x) (hx : π x = 0) :
    ∃ p q : ℕ, p + q + 1 = d ∧ ∃ f : OpenPartialHomeomorph (Ambient p q) X,
      0 ∈ f.source ∧ f 0 = x ∧ ∃ (l : Option (Fin p) ↪ I) (v : Ambient p q → ℂ),
      AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0,
        ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω f z ∧
        ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω f.symm (f z) ∧
        π (f z) = v z * ∏ i, z.1 i ∧
        ∀ i, f z ∈ D i ↔ ∃ j, l j = i ∧ z.1 j = 0 := by
  obtain ⟨e, he, hxe, J, label, u, hz, hu, hn, hnear⟩ := h
  have hp : ∏ j : J, ψ (e x) j = 0 :=
    (mul_eq_zero.mp (hnear.self_of_nhds.1.symm.trans hx)).resolve_left hn
  obtain ⟨i, _, _⟩ := Finset.prod_eq_zero_iff.mp hp
  have : Nonempty J := ⟨i⟩
  obtain ⟨p, q, hdim, A, L, hL⟩ := reorder J
  let B := L.trans ψ.symm
  let H := B.toHomeomorph.trans (Homeomorph.addRight (e x))
  let f := H.toOpenPartialHomeomorph.trans e.symm
  have hH : H 0 = e x := by
    change B 0 + e x = e x
    rw [map_zero, zero_add]
  have hA : ContDiff ℂ ω H := B.contDiff.add contDiff_const
  have hB : ContDiff ℂ ω H.symm := B.symm.contDiff.comp (contDiff_id.add contDiff_const)
  have hf : 0 ∈ f.source :=
    ⟨trivial, show H 0 ∈ e.target by rw [hH]; exact e.map_source hxe⟩
  have hf0 : f 0 = x := by
    change e.symm (H 0) = _
    rw [hH, e.left_inv hxe]
  have ha (z : Ambient p q) (hz : z ∈ f.source) :
      ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω f z :=
    (contMDiffAt_symm_of_mem_maximalAtlas he hz.2).comp z hA.contDiffAt.contMDiffAt
  have hb (y : X) (hy : y ∈ f.target) :
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω f.symm y :=
    hB.contDiffAt.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas he hy.1)
  have htend : Tendsto f (𝓝 0) (𝓝 x) := hf0 ▸ (ha 0 hf).continuousAt.tendsto
  refine ⟨p, q, hdim, f, hf, hf0, A.toEmbedding.trans label, u ∘ f,
    (hu.comp_of_eq (ha 0 hf) hf0).contDiffAt.analyticAt, ?_, ?_⟩
  · simpa only [Function.comp_apply, hf0] using hn
  filter_upwards [htend.eventually hnear, f.open_source.eventually_mem hf] with z hz' hzf
  have hez : ψ (e (f z)) = L z + ψ (e x) := by
    change ψ (e (e.symm (H z))) = _
    rw [e.right_inv (show H z ∈ e.target from hzf.2)]
    change ψ (ψ.symm (L z) + e x) = _
    rw [map_add, ψ.apply_symm_apply]
  have hj (j : Option (Fin p)) : ψ (e (f z)) (A j) = z.1 j := by
    rw [hez, Pi.add_apply, hz, add_zero, hL]
  refine ⟨ha z hzf, hb _ (f.map_source hzf), hz'.1.trans ?_, ?_⟩
  · exact congrArg (u (f z) * ·) (Fintype.prod_equiv A _ _ (fun j => (hj j).symm)).symm
  · intro i
    rw [hz'.2 i]
    constructor
    · rintro ⟨j, hji, hj0⟩
      obtain ⟨k, rfl⟩ := A.surjective j
      exact ⟨k, hji, (hj k).symm.trans hj0⟩
    · rintro ⟨j, hji, hj0⟩
      exact ⟨A j, hji, (hj j).trans hj0⟩

/-- Move the distinguished coordinate to the scalar slot. -/
private def splitFirst (p q : ℕ) : Ambient p q ≃L[ℂ] LogSpace p q × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ((z.1 ∘ some, z.2), z.1 none)
      invFun := fun z => (fun i => i.elim z.2 z.1.1, z.1.2)
      left_inv := fun z => Prod.ext (funext fun i => by cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- Absorb the unit without changing the zero set of any labelled
branch. Only the germ of the unit and the germ of the equation are used. -/
theorem absorb_unit {π v : Ambient p q → ℂ} (hv : AnalyticAt ℂ v 0)
    (hn : v 0 ≠ 0) (he : ∀ᶠ z in 𝓝 (0 : Ambient p q), π z = v z * ∏ i, z.1 i) :
    ∃ g : OpenPartialHomeomorph (Ambient p q) (Ambient p q),
      0 ∈ g.source ∧ g 0 = 0 ∧ AnalyticAt ℂ (g : Ambient p q → Ambient p q) 0 ∧
      AnalyticAt ℂ (g.symm : Ambient p q → Ambient p q) 0 ∧
      ∀ᶠ z in 𝓝 (0 : Ambient p q), π (g z) = ∏ i, z.1 i ∧
        ∀ j, (g z).1 j = 0 ↔ z.1 j = 0 := by
  let L := splitFirst p q
  let P : LogSpace p q → ℂ := fun z => ∏ i, z.1 i
  have hL : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
  have hform : ∀ᶠ z in 𝓝 (0 : LogSpace p q × ℂ),
      π (L.symm z) = v (L.symm z) * z.2 ^ 1 * P z.1 := by
    filter_upwards [hL.eventually he] with z hz
    rw [hz, Fintype.prod_option, ← mul_assoc, pow_one]
    rfl
  obtain ⟨f, hf, hf0, hfA, hfB, hfbranch, hfeq⟩ :=
    Reduction.absorb_analytic_unit (x := (0 : LogSpace p q)) (t := π ∘ L.symm)
      (P := P) zero_lt_one (hv.comp_of_eq (L.symm.analyticAt 0) (map_zero L.symm))
      (by change v (L.symm 0) ≠ 0; rwa [map_zero]) hform
  change f 0 = 0 at hf0
  change 0 ∈ f.source at hf
  have hft : (0 : LogSpace p q × ℂ) ∈ f.target := hf0 ▸ f.map_source hf
  have hfs : f.symm 0 = 0 := by simpa only [hf0] using f.left_inv hf
  have ht : Tendsto f.symm (𝓝 0) (𝓝 0) := by
    conv_rhs => rw [← hfs]
    exact hfB.continuousAt.tendsto
  have hi : ∀ᶠ z in 𝓝 (0 : LogSpace p q × ℂ),
      (f.symm z).1 = z.1 ∧ ((f.symm z).2 = 0 ↔ z.2 = 0) := by
    filter_upwards [ht.eventually hfbranch, f.open_target.eventually_mem hft] with z hz hzt
    rw [f.right_inv hzt] at hz
    exact ⟨hz.1.symm, hz.2.symm⟩
  let H := L.toHomeomorph.toOpenPartialHomeomorph
  let g := (H.trans f.symm).trans H.symm
  have h0 : 0 ∈ g.source := by
    refine ⟨⟨trivial, ?_⟩, trivial⟩
    change L 0 ∈ f.target
    rwa [map_zero]
  refine ⟨g, h0, ?_, ?_, ?_, ?_⟩
  · change L.symm (f.symm (L 0)) = 0
    rw [map_zero, hfs, map_zero]
  · exact (L.symm.analyticAt _).comp (hfB.comp_of_eq (L.analyticAt _) (map_zero L))
  · exact (L.symm.analyticAt _).comp (hfA.comp_of_eq (L.analyticAt _) (map_zero L))
  · have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [hl.eventually hfeq, hl.eventually hi] with z hz hzi
    refine ⟨?_, ?_⟩
    · rw [Fintype.prod_option]
      rw [pow_one] at hz
      exact hz
    · rintro (_ | j)
      · exact hzi.2
      · change (f.symm (L z)).1.1 j = 0 ↔ _
        rw [hzi.1]
        rfl

end UniformSkoda.Snc
