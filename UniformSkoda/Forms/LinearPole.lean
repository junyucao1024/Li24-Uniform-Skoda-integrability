module

public import UniformSkoda.Forms.FSPole
import UniformSkoda.TransportPsh

/-!
# Hyperplane sections through prescribed points

The normalization by the maximum on a compact projective set remains
valid for an arbitrary linear combination of homogeneous coordinates.
Two distinct points on the set suffice to place a logarithmic pole
anywhere, including at a point of the support of a measure.
-/

public section
noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace UniformSkoda.Reduction.Projective

variable {d : ℕ} (L : Vec d →L[ℂ] ℂ)

/-- Squared Fubini–Study length of a linear combination of sections. -/
@[expose] def linearWeight (P : Point d) : ℝ := ‖L P.rep‖ ^ 2 / sectionMass P.rep

theorem linearWeight_mk (v : Vec d) (hv : v ≠ 0) :
    linearWeight L (Projectivization.mk ℂ v hv) = ‖L v‖ ^ 2 / sectionMass v := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have he : sectionMass ((c : ℂ) • v) = ‖(c : ℂ)‖ ^ 2 * sectionMass v := by
    simp [sectionMass, mul_pow, Finset.mul_sum]
  rw [linearWeight, ← hc, Units.smul_def, he, map_smul, norm_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr c.ne_zero))

theorem continuous_linearWeight : Continuous (linearWeight L) := by
  rw [(Projectivization.isQuotientMap_mk' (K := ℂ) (V := Vec d)).continuous_iff]
  have he : linearWeight L ∘ Projectivization.mk' ℂ =
      fun v : {v : Vec d // v ≠ 0} => ‖L v.val‖ ^ 2 / sectionMass v.val :=
    funext fun v => linearWeight_mk L v.val v.property
  rw [he]
  exact Continuous.div ((L.continuous.comp continuous_subtypeVal).norm.pow 2)
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtypeVal).norm.pow 2)
    fun v => (sectionMass_pos v.property).ne'

/-- Cancellation of the metric denominator on all affine lifts,
including zeros of the linear functional. -/
private theorem linearWeight_log {B : ℝ} (hB : 0 < B) (v : Vec d) (hv : v ≠ 0) :
    ENNReal.log (ENNReal.ofReal (linearWeight L (Projectivization.mk ℂ v hv) / B)) +
      (fsPotential 1 v : EReal) = ENNReal.log (ENNReal.ofReal ‖L v ^ 2 / (B : ℂ)‖) := by
  rw [linearWeight_mk, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hB.le]
  by_cases hz : L v = 0
  · simp [hz]
  have hn := pow_pos (norm_pos_iff.mpr hz) 2
  have hd := sectionMass_pos hv
  rw [ENNReal.log_ofReal_of_pos (div_pos (div_pos hn hd) hB),
    ENNReal.log_ofReal_of_pos (div_pos hn hB), ← EReal.coe_add, EReal.coe_eq_coe_iff,
    Real.log_div (div_pos hn hd).ne' hB.ne', Real.log_div hn.ne' hB.ne',
    Real.log_div hn.ne' hd.ne', fsPotential, Nat.cast_one, div_one]
  ring

/-- A section whose squared norm is positive somewhere on a compact
projective set gives a normalized pole on its entire zero set. -/
theorem exists_linear_pole {K : Set (Point d)} {t : ℂ}
    (hK : IsCompact K) (ht : 0 < logLength t) (hL : ∃ P ∈ K, 0 < linearWeight L P) :
    ∃ u, Normalized K 1 t u ∧ ∀ P, L P.rep = 0 → u P = ⊥ := by
  obtain ⟨P, hP, hp⟩ := hL
  obtain ⟨Q, hQ, hmax⟩ := hK.exists_isMaxOn ⟨P, hP⟩ (continuous_linearWeight L).continuousOn
  let B := linearWeight L Q
  have hB : 0 < B := hp.trans_le (hmax hP)
  let φ (R : Point d) := ENNReal.log (ENNReal.ofReal (linearWeight L R / B))
  have hφ : ScaledNormalized K 1 1 φ := by
    refine ⟨?_, ?_, ?_⟩
    · have hc := ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp
        ((continuous_linearWeight L).div_const B))
      exact hc.upperSemicontinuous.upperSemicontinuousOn K
    · apply le_antisymm
      · apply sSup_le
        rintro _ ⟨R, hR, rfl⟩
        exact ENNReal.log_le_zero_iff.mpr
          (ENNReal.ofReal_le_one.mpr ((div_le_one hB).mpr (hmax hR)))
      · have he : φ Q = 0 := by
          change ENNReal.log (ENNReal.ofReal (B / B)) = 0
          rw [div_self hB.ne', ENNReal.ofReal_one, ENNReal.log_one]
        exact le_sSup ⟨Q, hQ, he⟩
    · intro U hU g _ v hv hv' _ _
      have hf : DifferentiableOn ℂ (fun z => L (v z) ^ 2 / (B : ℂ)) U :=
        ((L.differentiable.comp_differentiableOn hv).pow 2).div_const _
      refine (circleSubmeanOn_log_norm hU hf).congr ?_
      intro z hz
      obtain ⟨hn, he⟩ := hv' z hz
      simpa only [φ, one_mul, ← he] using (linearWeight_log L hB (v z) hn).symm
  have hs := hφ.scale (inv_pos.mpr ht)
  rw [mul_one, ← normalized_iff_scaled] at hs
  refine ⟨_, hs, ?_⟩
  intro R hR
  simp [φ, linearWeight, hR, EReal.coe_mul_bot_of_pos (inv_pos.mpr ht)]

/-- A hyperplane through P avoiding any given distinct Q. -/
theorem separating_linear_form {P Q : Point d} (hne : Q ≠ P) :
    ∃ L : Vec d →L[ℂ] ℂ, L P.rep = 0 ∧ 0 < linearWeight L Q := by
  obtain ⟨i, hi⟩ := cover P
  have hn : P.rep i ≠ 0 := hi
  obtain ⟨j, hj⟩ : ∃ j, P.rep i * Q.rep j ≠ P.rep j * Q.rep i := by
    by_contra! he
    apply hne
    refine Q.mk_rep.symm.trans <| Eq.trans ?_ P.mk_rep
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ Q.rep_ne_zero P.rep_ne_zero).mpr
    refine ⟨Q.rep i / P.rep i, ?_⟩
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (he j).symm
  let L : Vec d →L[ℂ] ℂ := P.rep i • ContinuousLinearMap.proj j -
    P.rep j • ContinuousLinearMap.proj i
  have hQ : L Q.rep ≠ 0 := by simpa [L] using sub_ne_zero.mpr hj
  exact ⟨L, by simp [L, mul_comm],
    div_pos (pow_pos (norm_pos_iff.mpr hQ) 2) (sectionMass_pos Q.rep_ne_zero)⟩

/-- Arbitrary prescribed poles on any nontrivial compact projective set. -/
theorem exists_normalized_pole_at {K : Set (Point d)} {t : ℂ}
    (hK : IsCompact K) (hne : K.Nontrivial) (ht : 0 < logLength t) (P : Point d) :
    ∃ u, Normalized K 1 t u ∧ u P = ⊥ := by
  obtain ⟨Q, hQ, hQP⟩ := hne.exists_ne P
  obtain ⟨L, hP, hL⟩ := separating_linear_form hQP
  obtain ⟨u, hu, h⟩ := exists_linear_pole L hK ht ⟨Q, hQ, hL⟩
  exact ⟨u, hu, h P hP⟩

end UniformSkoda.Reduction.Projective
