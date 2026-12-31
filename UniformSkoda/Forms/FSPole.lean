module

public import UniformSkoda.Forms.FSPoleLog
import UniformSkoda.TransportPsh

/-!
# Normalized projective potentials with prescribed hyperplane poles

Li §1, Theorem 1.3. Normalize the squared norm of a coordinate section
by its positive maximum on the given compact set. Taking the extended
logarithm gives a genuine pole on the hyperplane. The local Fubini–Study
correction cancels the denominator, leaving the logarithm of the norm of
one holomorphic function on the test disc.
-/

public section
noncomputable section

open Set Metric Topology
open scoped ENNReal

namespace UniformSkoda.Reduction.Projective

variable {d m : ℕ} {K : Set (Point d)} {i : Fin d} {b A : ℝ}

/-- Squared norm of the coordinate section in the Fubini–Study metric. -/
@[expose] def coordinateWeight (i : Fin d) (P : Point d) : ℝ :=
  ‖P.rep i‖ ^ 2 / sectionMass P.rep

theorem coordinateWeight_mk (i : Fin d) (v : Vec d) (hv : v ≠ 0) :
    coordinateWeight i (Projectivization.mk ℂ v hv) = ‖v i‖ ^ 2 / sectionMass v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have he : sectionMass ((a : ℂ) • v) = ‖(a : ℂ)‖ ^ 2 * sectionMass v := by
    simp [sectionMass, mul_pow, Finset.mul_sum]
  rw [coordinateWeight, ← ha, Units.smul_def, he, Pi.smul_apply, norm_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr a.ne_zero))

theorem continuous_coordinateWeight (i : Fin d) : Continuous (coordinateWeight i) := by
  rw [(Projectivization.isQuotientMap_mk' (K := ℂ) (V := Vec d)).continuous_iff]
  have he : coordinateWeight i ∘ Projectivization.mk' ℂ =
      fun v : {v : Vec d // v ≠ 0} => ‖v.val i‖ ^ 2 / sectionMass v.val :=
    funext fun v => coordinateWeight_mk i v.val v.property
  rw [he]
  have hc (j : Fin d) : Continuous (fun v : {v : Vec d // v ≠ 0} => ‖v.val j‖ ^ 2) :=
    ((continuous_apply j).comp continuous_subtypeVal).norm.pow 2
  exact Continuous.div (hc i) (continuous_finsetSum _ fun j _ => hc j)
    fun v => (sectionMass_pos v.property).ne'

theorem coordinateWeight_pos {P : Point d} (hp : P ∈ patch i) :
    0 < coordinateWeight i P :=
  div_pos (pow_pos (norm_pos_iff.mpr hp) 2) (sectionMass_pos P.rep_ne_zero)

/-- The normalization constant `A` is the maximum of `coordinateWeight i`.
Writing it inside the logarithm avoids subtracting infinities. -/
@[expose] def polePotential (i : Fin d) (m : ℕ) (b A : ℝ) (P : Point d) : EReal :=
  ((b / m : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (coordinateWeight i P / A))

theorem polePotential_eq_bot_iff (hm : 0 < m) (hb : 0 < b) (hA : 0 < A) (P : Point d) :
    polePotential i m b A P = ⊥ ↔ P ∉ patch i := by
  have hbm : 0 < b / (m : ℝ) := by positivity
  by_cases h : P ∈ patch i
  · rw [polePotential, ENNReal.log_ofReal_of_pos (div_pos (coordinateWeight_pos h) hA),
      ← EReal.coe_mul]
    exact iff_of_false (EReal.coe_ne_bot _) (not_not.mpr h)
  · have hz : P.rep i = 0 := not_ne_iff.mp h
    rw [polePotential, coordinateWeight, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      zero_div, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hbm]
    exact iff_of_true rfl h

/-- The singular correction has an exact scalar expression in any
nonzero homogeneous lift, even where its coordinate vanishes. -/
theorem polePotential_add_fsPotential (hm : 0 < m) (hb : 0 < b) (hA : 0 < A)
    (i : Fin d) (v : Vec d) (hv : v ≠ 0) :
    polePotential i m b A (Projectivization.mk ℂ v hv) + ((b * fsPotential m v : ℝ) : EReal) =
      ((b / m : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖v i ^ 2 / (A : ℂ)‖) := by
  have hbm : 0 < b / (m : ℝ) := by positivity
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hA.le]
  by_cases h : v i = 0
  · have hbot := (polePotential_eq_bot_iff (i := i) hm hb hA _).mpr
      (mt (mk_mem_patch_iff i v hv).mp (not_not.mpr h))
    rw [hbot, EReal.bot_add, h, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      ENNReal.ofReal_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hbm]
  · have hnum := pow_pos (norm_pos_iff.mpr h) 2
    have hden := sectionMass_pos hv
    rw [polePotential, coordinateWeight_mk, ENNReal.log_ofReal_of_pos
      (div_pos (div_pos hnum hden) hA), ENNReal.log_ofReal_of_pos (div_pos hnum hA),
      ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
      Real.log_div (div_pos hnum hden).ne' hA.ne', Real.log_div hnum.ne' hden.ne',
      Real.log_div hnum.ne' hA.ne', fsPotential]
    ring

/-- If `A` is the positive maximum of the squared section norm,
the associated logarithmic pole is a normalized test function. -/
theorem scaledNormalized_polePotential (hm : 0 < m) (hb : 0 < b) (hA : 0 < A)
    (hmax : ∀ P ∈ K, coordinateWeight i P ≤ A)
    (hatt : ∃ P ∈ K, coordinateWeight i P = A) :
    ScaledNormalized K m b (polePotential i m b A) := by
  have hbm : 0 < b / (m : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp
      ((continuous_coordinateWeight i).div_const A))
    exact upperSemicontinuousOn_pos_mul (h.upperSemicontinuous.upperSemicontinuousOn K) hbm
  · apply le_antisymm
    · apply sSup_le
      rintro _ ⟨P, hP, rfl⟩
      have h := ENNReal.log_le_zero_iff.mpr
        (ENNReal.ofReal_le_one.mpr ((div_le_one hA).mpr (hmax P hP)))
      exact (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hbm.le)).trans_eq (mul_zero _)
    · obtain ⟨P, hP, he⟩ := hatt
      have hz : polePotential i m b A P = 0 := by
        rw [polePotential, he, div_self hA.ne', ENNReal.ofReal_one, ENNReal.log_one, mul_zero]
      exact le_sSup ⟨P, hP, hz⟩
  · intro U hU g _ v hv hmk _ _
    have hf : DifferentiableOn ℂ (fun z => v z i ^ 2 / (A : ℂ)) U :=
      ((differentiableOn_pi.mp hv i).pow 2).div_const _
    refine ((circleSubmeanOn_log_norm hU hf).pos_mul hbm).congr ?_
    intro z hz
    obtain ⟨hn, he⟩ := hmk z hz
    dsimp only
    rw [← he, polePotential_add_fsPotential hm hb hA]

/-- Every compact projective set meeting the prescribed affine patch
admits a normalized potential with exactly the corresponding hyperplane
pole set, for every positive scaling of the background form. -/
theorem exists_scaledNormalized_pole (hK : IsCompact K) (hi : (K ∩ patch i).Nonempty)
    (hm : 0 < m) (hb : 0 < b) :
    ∃ u, ScaledNormalized K m b u ∧ ∀ P ∈ K, (u P = ⊥ ↔ P ∉ patch i) := by
  obtain ⟨x, hx, hx'⟩ := hi
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ (continuous_coordinateWeight i).continuousOn
  have hA := (coordinateWeight_pos hx').trans_le (hmax hx)
  exact ⟨_, scaledNormalized_polePotential hm hb hA (fun _ hp => hmax hp) ⟨y, hy, rfl⟩,
    fun P _ => polePotential_eq_bot_iff hm hb hA P⟩

/-- Li §1 with the original factor `1 / logLength t`. The potential
has a genuine pole whenever the projective set meets the hyperplane. -/
theorem exists_normalized_pole (hK : IsCompact K) (hi : (K ∩ patch i).Nonempty)
    (hm : 0 < m) {t : ℂ} (ht : 0 < logLength t) :
    ∃ u, Normalized K m t u ∧ ∀ P ∈ K, (u P = ⊥ ↔ P ∉ patch i) := by
  obtain ⟨u, hu, hp⟩ := exists_scaledNormalized_pole hK hi hm (inv_pos.mpr ht)
  exact ⟨u, normalized_iff_scaled.mpr hu, hp⟩

end UniformSkoda.Reduction.Projective
