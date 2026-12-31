module

public import UniformSkoda.Integration.LocalAverage
public import UniformSkoda.ScaleAverageCover

/-!
# Finding an entire log scale inside the fixed Skoda domain

The scale used to bound the local integral can meet the chart margin.
Move all but one of its depths inward by a fixed amount. The remaining
depth absorbs this displacement. The resulting full dyadic annulus is
inside the same compact domain as the original truncated scale.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Integration

open MeasureTheory Metric
open scoped ENNReal

variable {p q : ℕ} {T ε ρ H : ℝ} {i : Option (Fin p)} {y : Fin p → ℝ}

theorem point_of_average {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {U : Set Z}
    {u : Z → EReal} {C : ℝ} (hC : 0 < C) (hu : MeasurableSet U)
    (hp : 0 < μ U) (hf : μ U < ⊤)
    (h : (∫⁻ z in U, (u z).abs ∂μ) ≤ ENNReal.ofReal C * μ U) :
    ∃ z ∈ U, ((-(C + 1) : ℝ) : EReal) ≤ u z := by
  by_contra! hn
  have hle (z) (hz : z ∈ U) : ENNReal.ofReal (C + 1) ≤ (u z).abs := by
    have hv := hn z hz
    generalize u z = a at *
    induction a using EReal.rec with
    | bot => simp
    | top => exact (not_lt_of_ge le_top hv).elim
    | coe a =>
      rw [EReal.abs_def]
      exact ENNReal.ofReal_le_ofReal (by linarith [EReal.coe_lt_coe_iff.mp hv,neg_le_abs a])
  have hi := (setLIntegral_mono' (μ := μ) hu hle).trans h
  rw [setLIntegral_const] at hi
  have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) hi
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ C + 1),
    ENNReal.toReal_ofReal hC.le] at hc
  linarith [ENNReal.toReal_pos hp.ne' hf.ne]

theorem measurable_annularLogBox (p q : ℕ) (b ρ : ℝ) :
    MeasurableSet (annularLogBox p q b ρ) := by
  rw [annularLogBox,Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i => ?_).inter
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [Set.ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).measurableSet.inter
    (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- The displacement has total depth zero. -/
@[expose] def inset (i : Option (Fin p)) : Fin p → ℝ := ((p : ℝ) + 4) • vertex 0 i

theorem inset_depth (j : Option (Fin p)) :
    depth 0 (inset i) j =
      if j = i then -(p : ℝ) * (p + 4) else p + 4 := by
  have he : depth 0 (inset i) j = (p + 4 : ℝ) * depth 0 (vertex 0 i) j := by
    cases j <;> simp [inset,Finset.mul_sum]
  rw [he,depth_vertex]
  split <;> ring

theorem inset_core (hT : 4 ≤ T) (hy : ∀ j, 0 ≤ depth T y j)
    (hi : p * (2 * ((p : ℝ) + 4) + 1 + 1) + 1 ≤ depth T y i) :
    ∀ j, (p : ℝ) + 4 ≤ depth T (y + inset i) j := by
  intro j
  rw [Margin.depth_add,inset_depth]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl]
    by_cases hp : p = 0
    · subst p
      have h : depth T y i = T := by
        rw [Subsingleton.elim i default]
        simpa using sum_depth T y
      simpa [h]
    have h : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
    nlinarith
  rw [ite_eq_right hj]
  exact le_add_of_nonneg_left (hy j)

theorem fluctuation {z : LogSpace p q} (hz : z ∈ logBox p q) (j : Option (Fin p)) :
    |depth 0 (radial z) j| ≤ (p : ℝ) + 1 := by
  cases j with
  | some k => exact (hz.1 k).1.trans (by simp)
  | none =>
    rw [depth_none,zero_sub,abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => |radial z j|) 1
      (fun j _ => (hz.1 j).1) |>.trans (by simp)

theorem inset_box {z : LogSpace p q} (hz : z ∈ logBox p q) (i : Option (Fin p)) :
    shift q (inset i) + z ∈ Margin.K q ε ρ (2 * ((p : ℝ) + 4) + 1) i := by
  refine ⟨fun j hj => ?_,fun j => by simpa [shift] using (hz.1 j).2,
    by simpa [shift] using hz.2.trans (le_max_right ρ (1/4))⟩
  have he : radial (shift q (inset i) + z) = inset i + radial z := by
    funext k
    simp [shift,radial]
  rw [he,Margin.depth_add,inset_depth,ite_eq_right hj]
  obtain ⟨ha,hb⟩ := abs_le.mp (fluctuation hz j)
  exact ⟨by linarith [min_le_right ε 1],by linarith⟩

/-- At a centre in the core the whole period box fits in the region
used for the estimate at the margin. -/
theorem full_box_subset {r : Fin p → ℝ} (hr : ∀ j, (p : ℝ) + 2 ≤ depth T r j) :
    (fun z => shift q r + z) '' logBox p q ⊆ marginScale q T 1 (1/4) (p+1) r := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨fun j => ?_,fun j => by simpa [shift] using (hz.1 j).2,
    by simpa [shift] using hz.2⟩
  have he : radial (shift q r + z) = r + radial z := by
    funext k
    simp [shift,radial]
  rw [he,Margin.depth_add,add_sub_cancel_left]
  exact ⟨by linarith [(abs_le.mp (fluctuation hz j)).1,hr j],fluctuation hz j⟩

end UniformSkoda.Integration
