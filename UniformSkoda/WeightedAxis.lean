module

public import UniformSkoda.WeightedSlice
import UniformSkoda.Branches.Polydisc
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Removing all powers of one component

Li, §3.1. In the unit polydisc suppose the zero set is contained in a
finite union of coordinate hyperplanes. If the coefficient vanishes at
one point of a component away from the others, the disc argument and
connectedness show that it vanishes on that whole component. We divide
by its equation until the coefficient is nonzero off the remaining
hyperplanes. The order on a single fixed transverse disc decreases by
one at each step, so the process terminates.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda.Divisor

variable {p q : ℕ}

/-- Remove the hyperplanes indexed by `s` from the polydisc. -/
@[expose] def complement (q : ℕ) (s : Finset (Option (Fin p))) : Set (Ambient p q) :=
  {w | w ∈ ball 0 1 ∧ ∀ i ∈ s, w.1 i ≠ 0}

variable {s : Finset (Option (Fin p))} {i : Option (Fin p)} {f : Ambient p q → ℂ}

private theorem punctured_subset_complement (s : Finset (Option (Fin p))) :
    Branches.punctured p q ⊆ complement q s := fun _ h => ⟨h.1, fun i _ => h.2 i⟩

theorem isPreconnected_complement (q : ℕ) (s : Finset (Option (Fin p))) :
    IsPreconnected (complement q s) := by
  have hd : IsPreconnected (ball (0 : ℂ) 1 \ {0}) :=
    Branches.isPreconnected_punctured_disc zero_lt_one (fun h => (h rfl).elim)
  have he : Branches.punctured p q =
      (univ.pi (fun _ => ball (0 : ℂ) 1 \ {0})) ×ˢ ball 0 1 := by
    ext w
    simp only [Branches.punctured, mem_ofPred_eq, mem_ball_zero_iff, Prod.norm_def, max_lt_iff,
      pi_norm_lt_iff zero_lt_one, mem_prod, Set.mem_pi, mem_univ, forall_true_left, Set.mem_sdiff,
      mem_singleton_iff, forall_and]
    tauto
  have hp : IsPreconnected (Branches.punctured p q) := by
    rw [he]
    exact (isPreconnected_univ_pi fun _ => hd).prod isPreconnected_ball
  exact hp.subset_closure (punctured_subset_complement s)
    (fun _ hw => Branches.subset_closure_punctured hw.1)

theorem line_mem_complement (hi : i ∉ s) {w : Ambient p q} (hw : w ∈ complement q s)
    {z : ℂ} (hz : z ∈ ball 0 1) (hne : z ≠ 0) : line w i z ∈ complement q (insert i s) := by
  refine ⟨line_mem hw.1 i hz, ?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rwa [line_coord]
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [line_other _ hji]
    exact hw.2 _ hj

/-- Vanishing on the chosen face propagates along that face. -/
private theorem zero_iff_on_complement (hf : Regular f) (hi : i ∉ s)
    (hn : ∀ w ∈ complement q (insert i s), f w ≠ 0) {w v : Ambient p q}
    (hw : w ∈ complement q s) (hv : v ∈ complement q s) :
    f (line w i 0) = 0 ↔ f (line v i 0) = 0 := by
  refine (isPreconnected_complement q s).induction₂
    (fun a b => f (line a i 0) = 0 ↔ f (line b i 0) = 0) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hw hv
  intro a ha
  have hne (w) (hw : w ∈ complement q s) (z) (hz : z ∈ ball 0 1) (hne : z ≠ 0) :=
    hn _ (line_mem_complement hi hw hz hne)
  by_cases h : f (line a i 0) = 0
  · have hp := Disk.zero_persists (F := fun x t => f (line x i t))
      (fun _ hz => continuousAt_line hf.1 i ha.1 hz) h (hne a ha)
    filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds]
      with b hb hb'
    exact iff_of_true h (hb' (hf.2 i _ hb.1) (hne b hb))
  · have hc : ContinuousAt (fun w => f (line w i 0)) a :=
      (hf.1.continuousAt (isOpen_ball.mem_nhds (line_mem ha.1 i
        (mem_ball_self zero_lt_one)))).comp (x := a)
        (f := fun w => line w i 0) (continuous_line continuous_id continuous_const i).continuousAt
    exact ((hc.eventually_ne h).filter_mono nhdsWithin_le_nhds).mono
      fun _ hb => iff_of_false h hb

/-- If relaxing the nonvanishing condition on coordinate `i` introduces
any zero, the whole coordinate hyperplane divides the coefficient. -/
theorem zero_on_hyperplane (hf : Regular f) (hi : i ∉ s)
    (hn : ∀ w ∈ complement q (insert i s), f w ≠ 0)
    (hz : ¬ ∀ w ∈ complement q s, f w ≠ 0) :
    ∀ w ∈ ball 0 1, f (line w i 0) = 0 := by
  push Not at hz
  obtain ⟨v, hv, hv0⟩ := hz
  have hi0 : v.1 i = 0 := by
    by_contra h
    refine hn v ⟨hv.1, ?_⟩ hv0
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h
    · exact hv.2 _ hj
  have h0 : f (line v i 0) = 0 := by
    rw [show line v i 0 = v from hi0 ▸ line_self v i, hv0]
  intro w hw
  have hc : ContinuousAt (fun a => f (line a i 0)) w :=
    (hf.1.continuousAt (isOpen_ball.mem_nhds (line_mem hw i (mem_ball_self zero_lt_one)))).comp
      (x := w) (f := fun a => line a i 0)
      (continuous_line continuous_id continuous_const i).continuousAt
  by_contra h
  have hfreq := mem_closure_iff_frequently.mp (Branches.subset_closure_punctured hw)
  obtain ⟨a, ha, hne⟩ := (hfreq.and_eventually (hc.eventually_ne h)).exists
  exact hne ((zero_iff_on_complement hf hi hn hv (punctured_subset_complement s ha)).mp h0)

/-- The order on a transverse disc drops by one after division. -/
private theorem order_divided_lt (hf : Regular f) (hi : i ∉ s)
    (hn : ∀ w ∈ complement q (insert i s), f w ≠ 0)
    (hz : ∀ w ∈ ball 0 1, f (line w i 0) = 0) {v : Ambient p q}
    (hv : v ∈ complement q s) :
    analyticOrderNatAt (fun z => divided f i (line v i z)) 0 <
      analyticOrderNatAt (fun z => f (line v i z)) 0 := by
  let G (z) := divided f i (line v i z)
  have hG : AnalyticAt ℂ G 0 :=
    ((hf.divided hz).2 i _ hv.1).analyticAt (ball_mem_nhds _ zero_lt_one)
  have he : (fun z => f (line v i z)) =ᶠ[𝓝 0] id * G := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z h
    simpa only [Pi.mul_apply, id_eq, G, line_coord] using
      (mul_divided hz (line_mem hv.1 i h)).symm
  have hfin : analyticOrderAt G 0 ≠ ⊤ := by
    intro h
    obtain ⟨z, ⟨hz', hz0⟩, hG0⟩ := (((isOpen_ball.eventually_mem
      (mem_ball_self (x := (0 : ℂ)) zero_lt_one)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ))).and
        ((analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds) |>.exists
    have hvz := line_mem_complement hi hv hz' hz0
    apply hn _ hvz
    rw [← mul_divided hz hvz.1, show divided f i (line v i z) = 0 from hG0, mul_zero]
  change (analyticOrderAt G 0).toNat < (analyticOrderAt _ _).toNat
  rw [analyticOrderAt_congr he, analyticOrderAt_mul analyticAt_id hG, analyticOrderAt_id,
    ENat.toNat_add (by simp) hfin]
  simp

/-- Extract the complete power of a specified coordinate. -/
theorem remove_axis (hf : Regular f) (hi : i ∉ s)
    (hn : ∀ w ∈ complement q (insert i s), f w ≠ 0) :
    ∃ (k : ℕ) (g : Ambient p q → ℂ), Regular g ∧
      (∀ w ∈ complement q s, g w ≠ 0) ∧ ∀ w ∈ ball 0 1, f w = w.1 i ^ k * g w := by
  have hne : (complement q s).Nonempty := by
    have h := mem_closure_iff_frequently.mp (Branches.subset_closure_punctured
      (mem_ball_self (x := (0 : Ambient p q)) zero_lt_one))
    obtain ⟨v, hv⟩ := h.exists
    exact ⟨v, punctured_subset_complement s hv⟩
  obtain ⟨v, hv⟩ := hne
  generalize ho : analyticOrderNatAt (fun z => f (line v i z)) 0 = N
  induction N using Nat.strong_induction_on generalizing f with
  | ind N ih =>
    by_cases h : ∀ w ∈ complement q s, f w ≠ 0
    · exact ⟨0, f, hf, h, fun _ _ => by simp⟩
    have hz := zero_on_hyperplane hf hi hn h
    have hlt := order_divided_lt hf hi hn hz hv
    rw [ho] at hlt
    have hn' : ∀ w ∈ complement q (insert i s), divided f i w ≠ 0 := by
      intro w hw
      apply right_ne_zero_of_mul (a := w.1 i)
      rw [mul_divided hz hw.1]
      exact hn w hw
    obtain ⟨k, g, hg, hg', hfg⟩ := ih _ hlt (hf.divided hz) hn' rfl
    refine ⟨k + 1, g, hg, hg', ?_⟩
    intro w hw
    rw [← mul_divided hz hw, hfg w hw, pow_succ', mul_assoc]

end UniformSkoda.Divisor
