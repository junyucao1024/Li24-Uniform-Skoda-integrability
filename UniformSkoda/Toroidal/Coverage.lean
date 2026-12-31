module

public import UniformSkoda.Toroidal.Preservation

/-!
# The affine charts cover the closure of the graph

The integer cone covering extends to real orders by taking limits of
scaled floor vectors. Apply it to log B minus the logarithms of the old
coordinates. A bounded old tuple then lifts into one of finitely many
fixed compact polydiscs.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r M : ℕ} {w : Weight r}

namespace Weight

@[expose] def pair (w : Weight r) (M : ℕ) (a : Word r) (x : Idx r → ℝ) : ℝ :=
  ∑ i, (a (w.dilate M (axis i)) : ℝ) * x i

theorem pair_div (w : Weight r) (M : ℕ) (a : Word r) (x : Vec r) (t : ℝ) :
    w.pair M a (fun i => (x i : ℝ) / t) = (a (w.dilate M x) : ℝ) / t := by
  rw [← LinearMap.comp_apply,word_apply]
  simp [pair,Finset.sum_div,mul_div_assoc]

theorem pair_sub (w : Weight r) (M : ℕ) (a : Word r) (x y : Idx r → ℝ) :
    w.pair M a (x - y) = w.pair M a x - w.pair M a y :=
  by simp [pair,mul_sub,Finset.sum_sub_distrib]

theorem pair_log (w : Weight r) {f : Tuple r} {τ : ℂ} (ht : τ ≠ 0) (he : w.prod f = τ ^ M)
    (a : Word r) : w.pair M a (fun i => Real.log ‖f i‖) =
      (M : ℝ) * Real.log ‖charVal (input f τ) a‖ := by
  have hf := w.ne_of_prod (he ▸ pow_ne_zero M ht : w.prod f ≠ 0)
  have hz := input_ne hf ht
  rw [← Real.log_pow,← norm_pow,← charVal_nat,← w.expansion M a,charVal_sum hz,
    norm_prod,Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (charVal_ne hz _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [charVal_smul,w.recover ht he,norm_zpow,Real.log_zpow]

end Weight

namespace Cells

variable (D : Cells w M) (s : D.tops)

theorem dual_nonneg {x : Vec r} (hx : Cone s.val x) (i : s.val) :
    0 ≤ D.dual s i (w.dilate M x) := by
  refine hx.nonneg (u := (D.dual s i).comp (w.dilate M)) ?_
  intro v hv
  let j : s.val := ⟨v,hv⟩
  change 0 ≤ D.dual s i (w.dilate M j.val)
  rw [← D.expand_lifted s j,Weight.dilate_expand,map_smul,smul_eq_mul,
    dual_eval]
  split <;> simp

theorem real_cover (x : Idx r → ℝ) (hx : 0 ≤ x) :
    ∃ t : D.tops, ∀ i : t.val, 0 ≤ w.pair M (D.dual t i) x := by
  let U (t : D.tops) := ⋂ i : t.val, {y | 0 ≤ w.pair M (D.dual t i) y}
  have hc : IsClosed (⋃ t, U t) :=
    isClosed_iUnion_of_finite fun t => isClosed_iInter fun i =>
      isClosed_le continuous_const (by unfold Weight.pair; fun_prop)
  let f (k : ℝ) (i : Idx r) := (⌊x i * k⌋₊ : ℝ) / k
  have hlim : Tendsto f atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nat_floor_mul_div_atTop (hx i)
  have he : ∀ᶠ k in atTop, f k ∈ ⋃ t, U t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    let v : Vec r := fun i => ⌊x i * k⌋₊
    obtain ⟨t,ht⟩ := D.cover v fun i => Nat.cast_nonneg _
    refine mem_iUnion.mpr ⟨t,mem_iInter.mpr fun i => ?_⟩
    have hv : f k = fun i => (v i : ℝ) / k := by ext; simp [f,v]
    change 0 ≤ w.pair M (D.dual t i) (f k)
    rw [hv,w.pair_div]
    exact div_nonneg (by exact_mod_cast D.dual_nonneg t ht i) hk.le
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hc.mem_of_tendsto hlim he)
  exact ⟨t,mem_iInter.mp ht⟩

@[expose] def bound (B : ℝ) (i : s.val) : ℝ :=
  Real.exp (w.pair M (D.dual s i) (fun _ => Real.log B) / M)

theorem bounded_lift {f : Tuple r} {τ : ℂ} (ht : τ ≠ 0) (he : w.prod f = τ ^ M)
    {B : ℝ} (hb : ∀ i, ‖f i‖ ≤ B) :
    ∃ t : D.tops, ∀ i : t.val, ‖D.torus t (input f τ) i‖ ≤ D.bound t B i := by
  have hf := w.ne_of_prod (he ▸ pow_ne_zero M ht : w.prod f ≠ 0)
  let b := fun _ : Idx r => Real.log B
  let u := fun i => Real.log ‖f i‖
  obtain ⟨t,ht'⟩ := D.real_cover (b - u) (sub_nonneg.mpr fun i =>
    Real.log_le_log (norm_pos_iff.mpr (hf i)) (hb i))
  refine ⟨t,fun i => ?_⟩
  have h := ht' i
  rw [Weight.pair_sub,sub_nonneg,w.pair_log ht he] at h
  rw [torus,bound,← Real.log_le_log_iff (norm_pos_iff.mpr
    (charVal_ne (input_ne hf ht) _)) (Real.exp_pos _),Real.log_exp,
    le_div_iff₀ (by exact_mod_cast D.pos : (0 : ℝ) < M),mul_comm]
  exact h

end Cells

end UniformSkoda.Toroidal
