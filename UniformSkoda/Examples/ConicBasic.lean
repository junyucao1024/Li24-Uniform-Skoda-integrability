module

public import UniformSkoda.Algebraic
public import UniformSkoda.Reduction.ProjectiveCharts
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# The proper family of conics `x y = t z²`

The equation is imposed on the actual projective plane. Its homogeneous
pullback to the nonzero vectors is closed, hence so is the total space.
The projection is proper by compactness of the projective plane.
-/

public section
noncomputable section

open Set Filter Topology Metric
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- Complex dimension two on the total space. -/
abbrev E := Fin 2 → ℂ

/-- A projective conic, including the union of lines at the origin. -/
@[expose] def fibre (t : ℂ) : Set (Point 3) :=
  {P | P.rep 0 * P.rep 1 = t * P.rep 2 ^ 2}

/-- Total space cut out by the homogeneous equation. -/
@[expose] def locus : Set (Total 3) := {w | w.2 ∈ fibre w.1}

abbrev X := ↥locus

/-- A compatible metric on the total space. Its topology is the existing
subspace topology of the product with the projective plane. -/
instance instMetricSpace : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X

/-- The parameter and projective point on the original total space. -/
abbrev π (x : X) : ℂ := x.val.1

abbrev project (x : X) : Point 3 := x.val.2

theorem continuous_π : Continuous π := continuous_fst.comp continuous_subtypeVal

theorem continuous_project : Continuous project := continuous_snd.comp continuous_subtypeVal

theorem equation (x : X) :
    (project x).rep 0 * (project x).rep 1 = π x * (project x).rep 2 ^ 2 :=
  x.property

/-- The defining identity can be checked on any nonzero representative. -/
theorem mk_mem_fibre (t : ℂ) (v : Vec 3) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ fibre t ↔ v 0 * v 1 = t * v 2 ^ 2 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  simp only [fibre, mem_ofPred_eq, ← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  rw [show (a : ℂ) * v 0 * ((a : ℂ) * v 1) = (a : ℂ) ^ 2 * (v 0 * v 1) by ring,
    show t * ((a : ℂ) * v 2) ^ 2 = (a : ℂ) ^ 2 * (t * v 2 ^ 2) by ring]
  exact mul_right_inj' (pow_ne_zero 2 a.ne_zero)

theorem lift_equation {x : X} {i : Fin 3} (hx : project x ∈ patch i) :
    lift i (project x) 0 * lift i (project x) 1 = π x * lift i (project x) 2 ^ 2 := by
  rw [← mk_mem_fibre _ _ (lift_ne_zero hx), mk_lift hx]
  exact x.property

theorem locus_closed : IsClosed locus := by
  let q : {v : Vec 3 // v ≠ 0} → Point 3 := Projectivization.mk' ℂ
  have hq : IsOpenQuotientMap q := Projectivization.isOpenQuotientMap_mk'
  have hid : IsOpenQuotientMap (id : ℂ → ℂ) := IsOpenQuotientMap.id
  rw [← (hid.prodMap hq).isQuotientMap.isClosed_preimage]
  have h : Prod.map (id : ℂ → ℂ) q ⁻¹' locus =
      {w : ℂ × {v : Vec 3 // v ≠ 0} | w.2.val 0 * w.2.val 1 = w.1 * w.2.val 2 ^ 2} := by
    ext w
    exact mk_mem_fibre w.1 w.2.val w.2.property
  rw [h]
  have hc (j : Fin 3) : Continuous (fun w : ℂ × {v : Vec 3 // v ≠ 0} => w.2.val j) :=
    (continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)
  exact isClosed_eq ((hc 0).mul (hc 1)) (continuous_fst.mul ((hc 2).pow 2))

theorem proper : IsProperMap π :=
  isProperMap_fst_of_compactSpace.comp locus_closed.isProperMap_subtypeVal

theorem fibre_compact (t : ℂ) : IsCompact (fibre t) :=
  (locus_closed.preimage (show Continuous (fun P : Point 3 => (t, P)) from
    continuous_const.prodMk continuous_id)).isCompact

theorem project_image_preimage (t : ℂ) : project '' (π ⁻¹' {t}) = fibre t := by
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (show π x = t from hx) ▸ (show project x ∈ fibre (π x) from x.property)
  · intro hP
    exact ⟨⟨(t, P), hP⟩, rfl, rfl⟩

/-- The point at infinity `[1:0:0]` is present in every fibre. -/
theorem exists_in_patch (t : ℂ) : ∃ P ∈ fibre t, P ∈ patch 0 := by
  let v : Vec 3 := ![1, 0, 0]
  have hv : v ≠ 0 := fun he => one_ne_zero (congrFun he 0 : (1 : ℂ) = 0)
  exact ⟨Projectivization.mk ℂ v hv,
    (mk_mem_fibre t v hv).mpr (by simp [v]), (mk_mem_patch_iff _ _ _).mpr one_ne_zero⟩

/-- The other point at infinity `[0:1:0]` is outside the first patch. -/
theorem exists_outside_patch (t : ℂ) : ∃ P ∈ fibre t, P ∉ patch 0 := by
  let v : Vec 3 := ![0, 1, 0]
  have hv : v ≠ 0 := fun he => one_ne_zero (congrFun he 1 : (1 : ℂ) = 0)
  exact ⟨Projectivization.mk ℂ v hv, (mk_mem_fibre t v hv).mpr (by simp [v]),
    fun h => (mk_mem_patch_iff _ _ _).mp h rfl⟩

end UniformSkoda.Examples.Conic
