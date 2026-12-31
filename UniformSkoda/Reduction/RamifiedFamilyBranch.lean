module

public import UniformSkoda.Reduction.RamifiedFamilyPunctured

/-!
# Local sheets over the punctured modification

A positive power of the base is locally invertible at a nonzero point.
Use a single inverse branch to obtain a local homeomorphism from the
separated ramified space to the smooth modification. Its inverse maps
to the graph defining the separated space, so continuity includes all
the branch-separating coordinates.
-/

public section
noncomputable section

open Set Filter Topology

namespace UniformSkoda.Reduction

theorem exists_power_branch {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : τ ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, τ ∈ e.source ∧
      (e : ℂ → ℂ) = (fun t : ℂ => t ^ N) ∧ AnalyticAt ℂ (e.symm : ℂ → ℂ) (τ ^ N) := by
  have ha : AnalyticAt ℂ (fun t : ℂ => t ^ N) τ := analyticAt_id.fun_pow _
  apply analytic_parameter ha
  rw [deriv_pow_field]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hτ)

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {π : X → ℂ}

/-- The projection to the smooth modification gives genuine local
coordinates on the separated space off the central fibre. -/
theorem exists_punctured_down_chart (R : Ramification π) (hπ : Continuous π)
    {P : R.Space → ℂ} (hP : P = R.base) (x : {x // P x ≠ 0}) :
    ∃ D : OpenPartialHomeomorph {x // P x ≠ 0} X,
      x ∈ D.source ∧ ∀ u, D u = R.down u.val := by
  subst P
  classical
  let Y := {u : R.Space | R.base u ≠ 0}
  obtain ⟨e, he, heq, -⟩ := exists_power_branch R.pos (show R.base x.val ≠ 0 from x.property)
  let β := e.symm ∘ π
  let V := π ⁻¹' e.target ∩ β ⁻¹' {0}ᶜ
  let U := {u : Y | R.base u.val ∈ e.source}
  have hb : ContinuousOn β (π ⁻¹' e.target) :=
    e.symm.continuousOn.comp hπ.continuousOn (fun _ h => h)
  have hV : IsOpen V := hb.isOpen_inter_preimage (e.open_target.preimage hπ)
    isClosed_singleton.isOpen_compl
  have hU : IsOpen U := e.open_source.preimage (R.continuous_base.comp continuous_subtypeVal)
  have hpair (y : X) (hy : y ∈ V) : (y, β y) ∈ puncturedChange π R.N := by
    refine ⟨hy.2, ?_⟩
    exact ((congrFun heq (β y)).symm.trans (e.right_inv hy.1)).symm
  let g : X → Y := fun y =>
    if h : y ∈ V then
      ⟨⟨Branches.graph R.covers (y, β y),
        subset_closure (mem_image_of_mem _ (hpair y h))⟩, h.2⟩
    else x
  have hg (y : X) (hy : y ∈ V) : (g y).val.val = Branches.graph R.covers (y, β y) := by
    simp only [g, dite_eq_left hy]
  have hc : ContinuousOn g V := by
    apply (IsInducing.subtypeVal (t := Y)).continuousOn_iff.mpr
    apply (IsInducing.subtypeVal (t := closure
      (Branches.graph R.covers '' puncturedChange π R.N))).continuousOn_iff.mpr
    have h := (Branches.continuousOn_graph R.covers).comp
      (continuousOn_id.prodMk (hb.mono inter_subset_left)) hpair
    exact h.congr hg
  have hβ (u : Y) (hu : u ∈ U) : β (R.down u.val) = R.base u.val := by
    rw [show β (R.down u.val) = e.symm (π (R.down u.val)) from rfl,
      R.equation hπ, ← congrFun heq _, e.left_inv hu]
  have hto (u : Y) (hu : u ∈ U) : R.down u.val ∈ V := by
    constructor
    · change π (R.down u.val) ∈ e.target
      rw [R.equation hπ, ← congrFun heq _]
      exact e.map_source hu
    · change β (R.down u.val) ≠ 0
      rw [hβ u hu]
      exact u.property
  let D : OpenPartialHomeomorph Y X :=
    { toFun := fun u => R.down u.val
      invFun := g
      source := U
      target := V
      map_source' := hto
      map_target' := fun y hy => by
        change (g y).val.val.1.2 ∈ e.source
        rw [hg y hy]
        exact e.map_target hy.1
      left_inv' := fun u hu => by
        apply Subtype.ext
        apply Subtype.ext
        rw [hg _ (hto u hu), hβ u hu]
        exact (Branches.val_eq_graph R.covers u.val ⟨u.property, R.equation hπ u.val⟩).symm
      right_inv' := fun y hy => by
        change (g y).val.val.1.1 = y
        rw [hg y hy]
        rfl
      open_source := hU
      open_target := hV
      continuousOn_toFun := (R.continuous_down.comp continuous_subtypeVal).continuousOn
      continuousOn_invFun := hc }
  exact ⟨D, he, fun _ => rfl⟩

end

end UniformSkoda.Reduction
