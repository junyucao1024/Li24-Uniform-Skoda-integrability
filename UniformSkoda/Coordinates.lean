module

public import UniformSkoda.Model

/-!
# Adapted coordinates and shrinking the base

The charts of §2.1 give a fixed finite cover of every sufficiently small
fibre. In each chart the product equation determines the missing variable
exactly. The logarithms of the other variables have a principal lift, also
on the negative real axis. No branch of the logarithm is assumed continuous.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {X : Type*} [TopologicalSpace X]

/-- Product of the coordinates recovers the base parameter. -/
@[simp] theorem prod_logParam (s : ℂ) (z : LogSpace p q) :
    (∏ i, (logParam s z).1 i) = s := by
  rw [Fintype.prod_option]
  simp only [logParam, Option.elim_none, Option.elim_some, ← Complex.exp_sum,
    Finset.sum_neg_distrib, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

theorem norm_logParam {s : ℂ} (hs : s ≠ 0) (z : LogSpace p q) (i : Option (Fin p)) :
    ‖(logParam s z).1 i‖ = Real.exp (-depth (logLength s) (radial z) i) := by
  cases i with
  | none =>
    simp only [logParam, Option.elim_none, norm_mul, Complex.norm_exp,
      Complex.re_sum, depth_none, radial]
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, exp_neg_logLength hs, mul_comm]
  | some j => simp [logParam, radial, Complex.norm_exp]

theorem logParam_mem_ball {s : ℂ} (hs : s ≠ 0) {z : LogSpace p q}
    (hz : z ∈ tube p q (logLength s)) : logParam s z ∈ ball 0 1 := by
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    pi_norm_lt_iff zero_lt_one]
  refine ⟨fun j => ?_, hz.2⟩
  rw [norm_logParam hs, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (hz.1 j)

/-- Existence of a principal logarithmic lift on the fibre. -/
theorem exists_logParam {s : ℂ} (hs : s ≠ 0) {w : Ambient p q} (he : ∏ i, w.1 i = s) :
    ∃ z : LogSpace p q, logParam s z = w ∧ ∀ j, |(z.1 j).im| ≤ Real.pi := by
  have hne : ∀ i, w.1 i ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mp (he ▸ hs : (∏ i, w.1 i) ≠ 0) i (Finset.mem_univ i)
  let z : LogSpace p q := (fun j => - Complex.log (w.1 (some j)), w.2)
  have h (j : Fin p) : (logParam s z).1 (some j) = w.1 (some j) := by
    simp [logParam, z, Complex.exp_log (hne _)]
  refine ⟨z, Prod.ext (funext fun i => ?_) rfl, fun j => ?_⟩
  · cases i with
    | some j => exact h j
    | none =>
      have hh := (prod_logParam s z).trans he.symm
      rw [Fintype.prod_option, Fintype.prod_option] at hh
      simp_rw [h] at hh
      exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hne (some i)) hh
  · simpa [z, Complex.log_im] using Complex.abs_arg_le_pi (w.1 (some j))

namespace Chart
variable (c : Chart X)

theorem coreDomain_subset : c.coreDomain ⊆ ball 0 1 := by
  intro z hz
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one]
  exact ⟨fun i => (hz.1 i).trans_lt (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity))), hz.2.trans_lt (by norm_num)⟩

theorem isCompact_coreDomain : IsCompact c.coreDomain := by
  apply (isCompact_closedBall (0 : Ambient c.p c.q) 1).of_isClosed_subset _
    (c.coreDomain_subset.trans ball_subset_closedBall)
  rw [coreDomain, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem zero_mem_interior_coreDomain : (0 : Ambient c.p c.q) ∈ interior c.coreDomain := by
  apply mem_interior_iff_mem_nhds.mpr
  let r := min (Real.exp (-(c.p + 4 : ℝ))) (1/4)
  have hr : 0 < r := by dsimp [r]; positivity
  refine mem_of_superset (ball_mem_nhds _ hr) ?_
  intro z hz
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hr] at hz
  exact ⟨fun i => (hz.1 i).le.trans (min_le_left _ _), hz.2.le.trans (min_le_right _ _)⟩

/-- The image of the interior is open also for charts given by a finite cover. -/
@[expose] def small : Set X := c.map '' interior c.coreDomain

theorem isOpen_small : IsOpen c.small :=
  c.opens _ isOpen_interior (interior_subset.trans c.coreDomain_subset)

theorem small_subset_core : c.small ⊆ c.core := image_mono interior_subset

theorem isCompact_core : IsCompact c.core :=
  c.isCompact_coreDomain.image_of_continuousOn (c.continuous.mono c.coreDomain_subset)

theorem logParam_mem_coreDomain {t : ℂ} (ht : t ≠ 0) {z : LogSpace c.p c.q}
    (hz : z ∈ innerBox c.p c.q (c.length t)) :
    logParam (t / c.a) z ∈ c.coreDomain := by
  refine ⟨fun j => ?_, hz.2.2⟩
  rw [norm_logParam (div_ne_zero ht c.a_ne), Real.exp_le_exp]
  exact neg_le_neg (hz.1 j)

theorem mem_of_logParam_mem_coreDomain {t : ℂ} (ht : t ≠ 0) {z : LogSpace c.p c.q}
    (hz : logParam (t / c.a) z ∈ c.coreDomain) (him : ∀ j, |(z.1 j).im| ≤ Real.pi) :
    z ∈ innerBox c.p c.q (c.length t) := by
  refine ⟨fun j => ?_, him, hz.2⟩
  have h := hz.1 j
  rw [norm_logParam (div_ne_zero ht c.a_ne), Real.exp_le_exp, neg_le_neg_iff] at h
  exact h

end Chart

namespace Model
variable (M : Model X) {c : Chart X} {t : ℂ}

@[simp] theorem mem_fibre {x : X} : x ∈ M.fibre t ↔ M.π x = t := Iff.rfl

theorem isClosed_fibre (t : ℂ) : IsClosed (M.fibre t) :=
  isClosed_singleton.preimage M.continuous

theorem isCompact_central : IsCompact (M.fibre 0) := by
  obtain ⟨ρ, hρ, h⟩ := M.proper
  exact h.of_isClosed_subset (M.isClosed_fibre _) (fun x hx => by
    change M.π x ∈ closedBall 0 ρ
    rw [(M.mem_fibre).mp hx]
    exact mem_closedBall_self hρ.le)

theorem lift_mem_fibre (hc : c ∈ M.atlas) (ht : t ≠ 0)
    {z : LogSpace c.p c.q} (hz : z ∈ tube c.p c.q (c.length t)) :
    c.lift t z ∈ M.fibre t := by
  rw [mem_fibre, Chart.lift,
    M.equation c hc _ (logParam_mem_ball (div_ne_zero ht c.a_ne) hz),
    prod_logParam, mul_div_cancel₀ _ c.a_ne]

theorem exists_lift {w : Ambient c.p c.q} (hc : c ∈ M.atlas) (ht : t ≠ 0)
    (hw : w ∈ ball 0 1) (he : c.map w ∈ M.fibre t) :
    ∃ z : LogSpace c.p c.q, logParam (t / c.a) z = w ∧
      ∀ j, |(z.1 j).im| ≤ Real.pi := by
  rw [M.mem_fibre, M.equation c hc w hw] at he
  exact exists_logParam (div_ne_zero ht c.a_ne) ((eq_div_iff c.a_ne).mpr
    ((mul_comm _ _).trans he))

/-- The chosen inner polydisc is covered by exactly the logarithmic domain
used in the summation, up to the redundant boundary angles. -/
theorem core_eq_image (hc : c ∈ M.atlas) (ht : t ≠ 0) :
    M.fibre t ∩ c.core = c.lift t '' innerBox c.p c.q (c.length t) := by
  ext x
  constructor
  · rintro ⟨hf, w, hw, rfl⟩
    obtain ⟨z, he, him⟩ := M.exists_lift hc ht (c.coreDomain_subset hw) hf
    exact ⟨z, c.mem_of_logParam_mem_coreDomain ht (he ▸ hw) him, congrArg c.map he⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨M.lift_mem_fibre hc ht ?_, _, c.logParam_mem_coreDomain ht hz, rfl⟩
    exact ⟨fun j => lt_of_lt_of_le (by positivity) (hz.1 j), hz.2.2.trans_lt (by norm_num)⟩

/-- Properness near zero lets us shrink the base after choosing any open
neighbourhood of the central fibre. -/
theorem eventually_subset_of_central {V : Set X} (ho : IsOpen V) (h : M.fibre 0 ⊆ V) :
    ∀ᶠ t in 𝓝 (0 : ℂ), M.fibre t ⊆ V := by
  obtain ⟨ρ, hρ, hk⟩ := M.proper
  have hclosed := ((hk.diff ho).image M.continuous).isClosed
  have hn : 0 ∈ (M.π '' (M.π ⁻¹' closedBall 0 ρ \ V))ᶜ :=
    fun ⟨_, hx, he⟩ => hx.2 (h he)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hn, closedBall_mem_nhds _ hρ] with t ht ht'
  intro x hx
  by_contra hnot
  exact ht ⟨x, ⟨by simpa only [mem_preimage, (M.mem_fibre.mp hx)] using ht', hnot⟩, hx⟩

theorem finite_atlas :
    ∃ s : Finset (Chart X), (∀ c ∈ s, c ∈ M.atlas) ∧ M.fibre 0 ⊆ ⋃ c ∈ s, c.small := by
  classical
  have hcov : M.fibre 0 ⊆ ⋃ c ∈ M.atlas, c.small := by
    intro x hx
    obtain ⟨c, hc, he⟩ := M.centred _ hx
    exact mem_iUnion₂.mpr ⟨c, hc, 0, c.zero_mem_interior_coreDomain, he⟩
  obtain ⟨s, hs, hf, h⟩ := M.isCompact_central.elim_finite_subcover_image
    (fun c _ => c.isOpen_small) hcov
  exact ⟨hf.toFinset, fun c hc => hs (hf.mem_toFinset.mp hc), by simpa using h⟩

theorem finite_cover :
    ∃ s : Finset (Chart X), (∀ c ∈ s, c ∈ M.atlas) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), M.fibre t ⊆ ⋃ c ∈ s, c.core := by
  obtain ⟨s, hs, hcov⟩ := M.finite_atlas
  refine ⟨s, hs, ?_⟩
  filter_upwards [(M.eventually_subset_of_central
    (isOpen_iUnion fun c => isOpen_iUnion fun _ => c.isOpen_small) hcov).filter_mono
    nhdsWithin_le_nhds] with t ht
  exact ht.trans (iUnion₂_mono fun c _ => c.small_subset_core)

variable {M} {u : X → EReal}

theorem Normalized.nonpos (hu : M.Normalized t u) {x : X} (hx : x ∈ M.fibre t) :
    u x ≤ 0 := (le_sSup (mem_image_of_mem u hx)).trans_eq hu.2.1

theorem Normalized.exists_near_max (hu : M.Normalized t u) :
    ∃ x ∈ M.fibre t, ((-1 : ℝ) : EReal) ≤ u x := by
  by_contra! hn
  have h : sSup (u '' M.fibre t) ≤ ((-1 : ℝ) : EReal) := by
    apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact (hn x hx).le
  rw [hu.2.1, EReal.coe_nonneg] at h
  linarith

theorem Normalized.tubePsh (hu : M.Normalized t u) (ht : t ≠ 0)
    (hc : c ∈ M.atlas) {P : ℝ} (hP : ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P) :
    TubePsh (c.length t) (logLength t) P (u ∘ c.lift t) := by
  refine ⟨fun z hz => hu.nonpos (M.lift_mem_fibre hc ht hz),
    fun z => c.pot (logParam (t/c.a) z), fun z hz => ?_, hu.2.2 c hc⟩
  exact hP _ (ball_subset_closedBall (logParam_mem_ball (div_ne_zero ht c.a_ne) hz))

end Model

end UniformSkoda
