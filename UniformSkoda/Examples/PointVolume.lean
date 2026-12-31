module

public import UniformSkoda.Examples.PointFamily

/-!
# The canonical trivialization of the point family in Li (2)

The absolute differential of the polynomial variable generates all
differentials after inverting that variable. We pass to the first
exterior power and pull back along the actual patch isomorphism.
On the intersections both images are the differential of the same
base coordinate.
-/

public section
noncomputable section

open Set Polynomial KaehlerDifferential
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Point

/-- The coordinate on the punctured line. -/
@[expose] def coord : Base := algebraMap ℂ[X] Base parameter

/-- The differential of the coordinate on the punctured line. -/
@[expose] def dT : Ω[Base⁄ℂ] := D ℂ Base coord

/-- Differentials on the punctured line are obtained by localizing
those on the affine line. This also identifies the image of `dT`. -/
@[expose] def differentialEquiv : Ω[Base⁄ℂ] ≃ₗ[Base] Base :=
  (tensorKaehlerEquivOfFormallyEtale ℂ ℂ[X] Base).symm.trans
    ((LinearEquiv.baseChange ℂ[X] Base _ _ (polynomialEquiv ℂ)).trans
      (Algebra.TensorProduct.rid ℂ[X] Base Base).toLinearEquiv)

theorem differentialEquiv_dT : differentialEquiv dT = 1 := by
  simp [differentialEquiv, dT, coord, parameter,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem dT_ne_zero : dT ≠ 0 := by
  intro he
  have hu := differentialEquiv_dT
  rw [he, map_zero] at hu
  have hz := congrArg (chart.away 1) hu
  rw [map_zero, map_one] at hz
  exact zero_ne_one hz

theorem differential_polynomial (P : ℂ[X]) :
    D ℂ Base (algebraMap ℂ[X] Base P) ∈ Submodule.span Base {dT} := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
    exact Submodule.zero_mem _
  | add P Q hp hq =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self dT))
      (Submodule.smul_mem _ _ ih)

/-- Clearing the denominator of a Laurent polynomial and differentiating
shows that the coordinate differential still generates. -/
theorem differential_laurent (z : Base) :
    D ℂ Base z ∈ Submodule.span Base {dT} := by
  obtain ⟨n, P, h⟩ := IsLocalization.Away.surj parameter z
  change z * coord ^ n = _ at h
  let M := Submodule.span Base {dT}
  have hp : D ℂ Base (coord ^ n) ∈ M := by
    rw [Derivation.leibniz_pow]
    exact M.nsmul_mem (M.smul_mem _ (Submodule.mem_span_singleton_self dT)) _
  have hz := differential_polynomial P
  rw [← h, Derivation.leibniz] at hz
  have hu : IsUnit coord := IsLocalization.Away.algebraMap_isUnit _
  apply (M.smul_mem_iff_of_isUnit (hu.pow n)).mp
  exact (M.add_mem_iff_right (M.smul_mem z hp)).mp hz

theorem dT_generates : Submodule.span Base {dT} = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation ℂ Base]
  exact Submodule.span_le.mpr (range_subset_iff.mpr differential_laurent)

/-- The single factor in the exterior product is the absolute differential. -/
@[expose] def baseForm : ⋀[Base]^1 Ω[Base⁄ℂ] :=
  exteriorPower.ιMulti Base 1 (fun _ => dT)

theorem baseForm_ne_zero : baseForm ≠ 0 := by
  intro he
  have h := congrArg (exteriorPower.oneEquiv Base Ω[Base⁄ℂ]) he
  rw [baseForm, exteriorPower.oneEquiv_ιMulti, map_zero] at h
  exact dT_ne_zero h

theorem baseForm_generates : Submodule.span Base {baseForm} = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span Base 1 Ω[Base⁄ℂ] dT_generates]
  apply Submodule.span_mono
  rintro _ ⟨v, hv, rfl⟩
  have he : v = fun _ => dT := funext fun i => hv (mem_range_self i)
  rw [he]
  exact mem_singleton _

/-- The form on the normalized patch is the pullback of the base form. -/
@[expose] def patchForm (i : Fin 1) : ⋀[Patch i]^1 Ω[Patch i⁄ℂ] :=
  pullForm ((patchEquiv i).restrictScalars ℂ).toAlgHom 1 baseForm

theorem patchForm_ne_zero (i : Fin 1) : patchForm i ≠ 0 := by
  let e := (patchEquiv i).restrictScalars ℂ
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℂ Base :=
    AlgHom.ext fun r => e.symm_apply_apply r
  intro he
  have h := congrArg (pullForm e.symm.toAlgHom 1) he
  change pullForm e.symm.toAlgHom 1 (pullForm e.toAlgHom 1 baseForm) = _ at h
  rw [pullForm_comp, hid, pullForm_id, map_zero] at h
  exact baseForm_ne_zero h

theorem patchForm_generates (i : Fin 1) :
    Submodule.span (Patch i) {patchForm i} = ⊤ :=
  pullForm_generates ((patchEquiv i).restrictScalars ℂ) baseForm_generates

theorem patchForm_eq (i : Fin 1) :
    patchForm i = exteriorPower.ιMulti (Patch i) 1
      (fun _ => D ℂ (Patch i) (patchParameter family.polynomial i coord)) := by
  unfold patchForm baseForm dT
  rw [pullForm_wedge _ (fun _ : Fin 1 => coord)]
  rfl

/-- Equal restrictions on the two blocks of the overlap ring. -/
theorem overlap (i j : Fin 1) (b : Bool) :
    pullForm (Overlap.incl family.polynomial i j b) 1 (patchForm (Overlap.idx i j b)) =
      exteriorPower.ιMulti (Overlap.Ring family.polynomial i j) 1
        (fun _ => D ℂ _ (Overlap.base family.polynomial i j coord)) := by
  rw [patchForm_eq, pullForm_wedge _ (fun _ : Fin 1 =>
    patchParameter family.polynomial (Overlap.idx i j b) coord), Overlap.incl_base]

/-- A concrete trivializing section of the canonical bundle of the total space. -/
@[expose] def volumeForm : family.Trivialization 1 where
  form := patchForm
  generates := patchForm_generates
  overlap i j := (overlap i j false).trans (overlap i j true).symm

end UniformSkoda.Examples.Point
