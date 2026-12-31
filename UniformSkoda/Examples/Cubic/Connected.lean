module

public import UniformSkoda.Examples.Cubic.ConnectedFermat

/-!
# Path connectedness of all fibres of the punctured cubic family

Each normalized affine patch is a copy of the affine Fermat cubic. The
first two cover the projective fibre and meet at the point `[1:-1:0]`.
-/

public section
noncomputable section

open Set
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic

variable (q : ComplexPoint Base) (i : Fin 3)

/-- Representatives in the three patches, normalized at the chosen index. -/
@[expose] def patchVector (p : ℂ × ℂ) : Vec 3 :=
  ![![1, -p.1, scale q * p.2], ![-p.1, 1, scale q * p.2],
    ![p.1 / scale q, p.2 / scale q, 1]] i

theorem patchVector_self (p : ℂ × ℂ) : patchVector q i p i = 1 := by
  fin_cases i <;> rfl

theorem patchVector_ne_zero (p : ℂ × ℂ) : patchVector q i p ≠ 0 := by
  intro h
  exact one_ne_zero ((patchVector_self q i p).symm.trans (congrFun h i) : (1 : ℂ) = 0)

/-- Projective points in patch `i` parametrized by two affine coordinates. -/
@[expose] def patchPoint (p : ℂ × ℂ) : Projective.Point 3 :=
  Projectivization.mk ℂ _ (patchVector_ne_zero q i p)

theorem patchPoint_mem (p : ℂ × ℂ) : patchPoint q i p ∈ patch i := by
  rw [patchPoint, mk_mem_patch_iff, patchVector_self]
  exact one_ne_zero

theorem continuous_patchPoint : Continuous (patchPoint q i) := by
  apply Projectivization.continuous_mk _ (patchVector_ne_zero q i)
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [patchVector] <;> fun_prop

theorem patchPoint_mem_fibre_iff (p : ℂ × ℂ) :
    patchPoint q i p ∈ family.fibre q ↔ p ∈ fermat := by
  rw [patchPoint, mk_mem_fibre]
  change _ ↔ p.1 ^ 3 + p.2 ^ 3 = 1
  fin_cases i
  · change 1 ^ 3 + (-p.1) ^ 3 = q T * (scale q * p.2) ^ 3 ↔ _
    rw [one_pow, Odd.neg_pow (by decide : Odd 3), mul_pow, ← mul_assoc, scale_cube, one_mul,
      ← sub_eq_add_neg, sub_eq_iff_eq_add', eq_comm]
  · change (-p.1) ^ 3 + 1 ^ 3 = q T * (scale q * p.2) ^ 3 ↔ _
    rw [add_comm, one_pow, Odd.neg_pow (by decide : Odd 3), mul_pow, ← mul_assoc, scale_cube,
      one_mul, ← sub_eq_add_neg, sub_eq_iff_eq_add', eq_comm]
  · change (p.1 / scale q) ^ 3 + (p.2 / scale q) ^ 3 = q T * 1 ^ 3 ↔ _
    rw [one_pow, mul_one, div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ (scale_ne_zero q)),
      scale_cube]

private def coordinates (v : Vec 3) : ℂ × ℂ :=
  ![(-v 1, v 2 / scale q), (-v 0, v 2 / scale q), (v 0 * scale q, v 1 * scale q)] i

/-- Read the Fermat coordinates off a normalized projective representative. -/
def patchPair (P : Projective.Point 3) : ℂ × ℂ := coordinates q i (lift i P)

theorem continuousAt_patchPair {P : Projective.Point 3} (hi : P ∈ patch i) :
    ContinuousAt (patchPair q i) P := by
  have hc : Continuous (coordinates q i) := by
    unfold coordinates
    fin_cases i <;> simp <;> constructor <;> fun_prop
  exact hc.continuousAt.comp (continuousAt_lift hi)

theorem patchPair_patchPoint (p : ℂ × ℂ) : patchPair q i (patchPoint q i p) = p := by
  unfold patchPair patchPoint
  rw [lift_mk, patchVector_self, inv_one, one_smul]
  fin_cases i <;> simp [patchVector, coordinates, scale_ne_zero q]

theorem patchPoint_patchPair {P : Projective.Point 3} (hi : P ∈ patch i) :
    patchPoint q i (patchPair q i P) = P := by
  have he : patchVector q i (patchPair q i P) = lift i P := by
    funext j
    have hh := lift_self hi
    fin_cases i <;> fin_cases j <;>
      simp [patchVector, patchPair, coordinates, scale_ne_zero q, mul_div_cancel₀ _ (scale_ne_zero q)] <;>
      exact hh.symm
  refine Eq.trans ?_ (mk_lift hi)
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [one_smul, he]⟩

theorem image_fermat : patchPoint q i '' fermat = family.fibre q ∩ patch i := by
  ext P
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(patchPoint_mem_fibre_iff q i p).mpr hp, patchPoint_mem q i p⟩
  · rintro ⟨hP, hi⟩
    refine ⟨patchPair q i P, ?_, patchPoint_patchPair q i hi⟩
    rwa [← patchPoint_mem_fibre_iff, patchPoint_patchPair q i hi]

/-- Every affine patch of every nonzero fibre is homeomorphic to the
fixed affine Fermat curve. -/
def patchHomeomorph : fermat ≃ₜ ↥(family.fibre q ∩ patch i) where
  toFun p := ⟨patchPoint q i p, (patchPoint_mem_fibre_iff _ _ _).mpr p.property,
    patchPoint_mem _ _ _⟩
  invFun P := ⟨patchPair q i P, by
    rw [← patchPoint_mem_fibre_iff, patchPoint_patchPair q i P.property.2]
    exact P.property.1⟩
  left_inv p := Subtype.ext (patchPair_patchPoint q i p)
  right_inv P := Subtype.ext (patchPoint_patchPair q i P.property.2)
  continuous_toFun := ((continuous_patchPoint q i).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun P =>
      (continuousAt_patchPair q i P.property.2).comp continuous_subtypeVal.continuousAt

/-- Each patch contains points with arbitrary first Fermat coordinate. -/
theorem infinite_patch : (family.fibre q ∩ patch i).Infinite := by
  let f : ℂ → Projective.Point 3 := fun z => patchPoint q i (z, thirdRoot (1 - z ^ 3))
  have hl : Function.LeftInverse (fun P => (patchPair q i P).1) f :=
    fun z => by simp [f, patchPair_patchPoint]
  refine Set.infinite_of_injective_forall_mem hl.injective fun z =>
    ⟨(patchPoint_mem_fibre_iff _ _ _).mpr ?_, patchPoint_mem _ _ _⟩
  simp [fermat]

theorem infinite_fibre : (family.fibre q).Infinite :=
  (infinite_patch q 0).mono inter_subset_left

theorem pathConnected_patch : IsPathConnected (family.fibre q ∩ patch i) := by
  rw [← image_fermat]
  exact pathConnected_fermat.image (continuous_patchPoint q i)

theorem pathConnected : IsPathConnected (family.fibre q) := by
  have he : family.fibre q = family.fibre q ∩ patch 0 ∪ family.fibre q ∩ patch 1 := by
    ext P
    rw [← inter_union_distrib_left]
    exact ⟨fun h => ⟨h, patch_cover h⟩, fun h => h.1⟩
  obtain ⟨P, hP, hx, hy, _⟩ := exists_zero_z q
  rw [he]
  exact (pathConnected_patch q 0).union (pathConnected_patch q 1) ⟨P, ⟨hP, hx⟩, hP, hy⟩

theorem connected : IsConnected (family.fibre q) := (pathConnected q).isConnected

end UniformSkoda.Examples.Cubic
