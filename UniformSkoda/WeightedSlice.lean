module

public import UniformSkoda.LogDomain
public import UniformSkoda.WeightedDisk
import Mathlib.Tactic

/-!
# Division along coordinate hyperplanes

Li, §3.1. We work with continuous coefficients holomorphic separately in
the vertical variables. This class contains the holomorphic coefficients
of a top form. Removing a factor of a coordinate preserves the class by
the parameterized disc estimates and the locally uniform limit theorem.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda.Divisor

variable {p q : ℕ}

/-- Vary a single divisorial coordinate, leaving the others fixed. -/
@[expose] def line (w : Ambient p q) (i : Option (Fin p)) (s : ℂ) : Ambient p q :=
  (Function.update w.1 i s, w.2)

variable {w : Ambient p q} {i j : Option (Fin p)} {s : ℂ}

@[simp] theorem line_coord (w : Ambient p q) (i : Option (Fin p)) (s : ℂ) :
    (line w i s).1 i = s := Function.update_self _ _ _

theorem line_other (w : Ambient p q) (h : j ≠ i) (s : ℂ) :
    (line w i s).1 j = w.1 j := Function.update_of_ne h _ _

@[simp] theorem line_self (w : Ambient p q) (i : Option (Fin p)) :
    line w i (w.1 i) = w := Prod.ext (Function.update_eq_self _ _) rfl

@[simp] theorem line_idem (w : Ambient p q) (i : Option (Fin p)) (t s : ℂ) :
    line (line w i t) i s = line w i s := Prod.ext (Function.update_idem _ _ _) rfl

theorem coord_mem (hw : w ∈ ball 0 1) (i : Option (Fin p)) : w.1 i ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one] at hw
  exact mem_ball_zero_iff.mpr (hw.1 i)

theorem line_mem (hw : w ∈ ball 0 1) (i : Option (Fin p)) (hs : s ∈ ball 0 1) :
    line w i s ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one] at hw ⊢
  refine ⟨fun j => ?_, hw.2⟩
  by_cases h : j = i
  · simpa [h] using (mem_ball_zero_iff.mp hs)
  · rw [line_other w h]
    exact hw.1 j

@[fun_prop] theorem continuous_line {X : Type*} [TopologicalSpace X]
    {w : X → Ambient p q} {t : X → ℂ} (hw : Continuous w) (ht : Continuous t)
    (i : Option (Fin p)) : Continuous (fun x => line (w x) i (t x)) :=
  (hw.fst.update _ ht).prodMk hw.snd

theorem differentiable_line (w : Ambient p q) (i : Option (Fin p)) :
    Differentiable ℂ (line w i) := by
  unfold line
  refine Differentiable.prodMk (differentiable_pi.mpr fun j => ?_) (differentiable_const _)
  by_cases h : j = i <;> simp [h]

/-- Regularity needed for successive division in vertical directions. -/
@[expose] def Regular (f : Ambient p q → ℂ) : Prop :=
  ContinuousOn f (ball 0 1) ∧ ∀ i, ∀ w ∈ ball 0 1,
    DifferentiableOn ℂ (fun s => f (line w i s)) (ball 0 1)

variable {f : Ambient p q → ℂ}

theorem regular_of_differentiableOn (hf : DifferentiableOn ℂ f (ball 0 1)) : Regular f :=
  ⟨hf.continuousOn, fun i w hw =>
    hf.comp (differentiable_line w i).differentiableOn (fun _ => line_mem hw i)⟩

theorem continuousAt_line (hf : ContinuousOn f (ball 0 1)) (i : Option (Fin p))
    (hw : w ∈ ball 0 1) (hs : s ∈ ball 0 1) :
    ContinuousAt (Function.uncurry fun w t => f (line w i t)) (w, s) :=
  (hf.continuousAt (isOpen_ball.mem_nhds (line_mem hw i hs))).comp
    (x := (w, s)) (f := fun p : Ambient p q × ℂ => line p.1 i p.2)
    (continuous_line continuous_fst continuous_snd i).continuousAt

/-- Division by a coordinate, using the derivative at a zero coordinate. -/
@[expose] def divided (f : Ambient p q → ℂ) (i : Option (Fin p)) (w : Ambient p q) : ℂ :=
  dslope (fun s => f (line w i s)) 0 (w.1 i)

theorem mul_divided (hzero : ∀ w ∈ ball 0 1, f (line w i 0) = 0) (hw : w ∈ ball 0 1) :
    w.1 i * divided f i w = f w := by
  simpa only [sub_zero, smul_eq_mul, hzero w hw, line_self, divided] using
    sub_smul_dslope (fun s => f (line w i s)) 0 (w.1 i)

theorem Regular.continuousOn_divided (hf : Regular f) (i : Option (Fin p)) :
    ContinuousOn (divided f i) (ball 0 1) := by
  intro w hw
  have h := Disk.continuousAt_dslope (F := fun x t => f (line x i t))
    (fun _ hs => continuousAt_line hf.1 i hw hs)
    ((isOpen_ball.eventually_mem hw).mono fun _ h => hf.2 i _ h) (coord_mem hw i)
  exact (h.comp (x := w) (f := fun z : Ambient p q => (z, z.1 i))
    (by fun_prop)).continuousWithinAt

/-- Division preserves holomorphy also in a different coordinate, even
when the point lies on the hyperplane of division. -/
private theorem Regular.differentiableOn_divided_other (hf : Regular f)
    (hzero : ∀ w ∈ ball 0 1, f (line w i 0) = 0) (hw : w ∈ ball 0 1) (hji : j ≠ i) :
    DifferentiableOn ℂ (fun s => divided f i (line w j s)) (ball 0 1) := by
  let F (t s : ℂ) := divided f i (line (line w i t) j s)
  have hc (s : ℂ) (hs : s ∈ ball 0 1) :
      ContinuousAt (Function.uncurry F) (w.1 i, s) := by
    have h := (hf.continuousOn_divided i).continuousAt (isOpen_ball.mem_nhds
      (line_mem (line_mem hw i (coord_mem hw i)) j hs))
    exact h.comp (x := (w.1 i, s)) (f := fun p : ℂ × ℂ => line (line w i p.1) j p.2)
      (continuous_line (continuous_line continuous_const continuous_fst i)
        continuous_snd j).continuousAt
  have : (𝓝[{0}ᶜ] (w.1 i)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_compl_singleton 0 _)
  have hd : ∀ᶠ t in 𝓝[{0}ᶜ] (w.1 i), DifferentiableOn ℂ (F t) (ball 0 1) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (coord_mem hw i))] with t ht ht'
    have hwt := line_mem hw i ht'
    refine ((hf.2 j _ hwt).div_const t).congr fun s hs => ?_
    have h := mul_divided hzero (line_mem hwt j hs)
    rw [line_other _ hji.symm, line_coord] at h
    exact (eq_div_iff (show t ≠ 0 from ht)).mpr ((mul_comm _ _).trans h)
  simpa only [F, line_self] using Disk.differentiableOn_limit hc nhdsWithin_le_nhds hd

theorem Regular.divided (hf : Regular f) (hzero : ∀ w ∈ ball 0 1, f (line w i 0) = 0) :
    Regular (divided f i) := by
  refine ⟨hf.continuousOn_divided i, ?_⟩
  intro j w hw
  by_cases h : j = i
  · subst j
    have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr
      (hf.2 i w hw)
    exact hd.congr fun s _ => by simp [Divisor.divided]
  exact hf.differentiableOn_divided_other hzero hw h

end UniformSkoda.Divisor
