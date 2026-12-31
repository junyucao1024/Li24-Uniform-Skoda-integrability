module

public import UniformSkoda.PolarWeight
public import UniformSkoda.Coordinates
public import UniformSkoda.Branches.Polydisc
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Independent holomorphic coordinates of a product fibre

Li, §§3.1–3.2. Solving for the dependent coordinate gives an ordinary
complex coordinate domain. Its pullback along independent exponentials is
exactly the logarithmic tube. The formulas hold with zero independent
divisorial variables or zero transverse variables.
-/

public section
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff

namespace UniformSkoda

/-- Independent coordinates of the fibre with product equation `∏ zᵢ = s`
inside the unit polydisc. -/
@[expose] def independentDomain (p q : ℕ) (s : ℂ) : Set (LogSpace p q) :=
  {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre s z ∈ ball 0 1}

theorem innerBox_subset_tube (p q : ℕ) (T : ℝ) :
    innerBox p q T ⊆ tube p q T := by
  intro z hz
  exact ⟨fun i => lt_of_lt_of_le (by positivity) (hz.1 i), hz.2.2.trans_lt (by norm_num)⟩

theorem isCompact_innerBox (p q : ℕ) (T : ℝ) :
    IsCompact (innerBox p q T) := by
  refine (isCompact_closedBall (0 : LogSpace p q) (|T| + Real.pi + 1)).of_isClosed_subset ?_ ?_
  · rw [innerBox, Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
    refine (isClosed_iInter ?_).inter ((isClosed_iInter ?_).inter
      (isClosed_le (by fun_prop) continuous_const))
    · intro i
      refine isClosed_le continuous_const ?_
      cases i <;> simp only [depth, radial] <;> fun_prop
    · exact fun _ => isClosed_le (by fun_prop) continuous_const
  · intro z hz
    have hi : Inside T (radial z) := fun i =>
      (by linarith [Nat.cast_nonneg (α := ℝ) p] : 1 ≤ (p : ℝ) + 4).trans (hz.1 i)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, hz.2.2.trans (by linarith [Real.pi_pos, abs_nonneg T])⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |T| + Real.pi + 1)).mpr fun i => ?_
    have hre : |(z.1 i).re| ≤ |T| := by
      rw [abs_of_nonneg (zero_le_one.trans (hi (some i)) : 0 ≤ (z.1 i).re)]
      exact (depth_le_total hi (some i)).trans (le_abs_self _)
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add hre (hz.2.1 i)).trans (le_add_of_nonneg_right zero_le_one))

variable {p q : ℕ} {s : ℂ}

/-- The solution in the dependent coordinate is holomorphic away from
the independent coordinate hyperplanes. -/
theorem analyticAt_cartesianFibre (s : ℂ) {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0) :
    AnalyticAt ℂ (cartesianFibre s) z := by
  suffices ContDiffAt ℂ ω (cartesianFibre s) z from this.analyticAt
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr ?_) (by fun_prop)
  intro i
  cases i with
  | none =>
    have h0 : (∏ i, z.1 i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz i
    change ContDiffAt ℂ ω (fun y : LogSpace p q => s / ∏ j, y.1 j) z
    fun_prop (disch := assumption)
  | some j => fun_prop

theorem analyticOnNhd_cartesianFibre (p q : ℕ) (s : ℂ) :
    AnalyticOnNhd ℂ (cartesianFibre s) (independentDomain p q s) :=
  fun _ hz => analyticAt_cartesianFibre s hz.1

theorem differentiableOn_cartesianFibre (p q : ℕ) (s : ℂ) :
    DifferentiableOn ℂ (cartesianFibre s) (independentDomain p q s) :=
  (analyticOnNhd_cartesianFibre p q s).differentiableOn

theorem isOpen_independentDomain (p q : ℕ) (s : ℂ) : IsOpen (independentDomain p q s) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hn : ∀ᶠ w : LogSpace p q in 𝓝 z, ∀ j, w.1 j ≠ 0 :=
    eventually_all.mpr fun j =>
      ((continuous_apply j).comp continuous_fst).continuousAt.eventually_ne (hz.1 j)
  exact hn.and ((analyticAt_cartesianFibre s hz.1).continuousAt.eventually
    (isOpen_ball.mem_nhds hz.2))

theorem mapsTo_cartesianFibre (hs : s ≠ 0) :
    MapsTo (cartesianFibre s) (independentDomain p q s) (Branches.punctured p q) :=
  fun _ hz => ⟨hz.2, cartesianFibre_ne_zero hs hz.1⟩

theorem independentBox_subset_independentDomain (p q : ℕ) (hs : s ≠ 0) :
    independentBox p q (logLength s) ⊆ independentDomain p q s := by
  intro z hz
  refine ⟨hz.2.1, ?_⟩
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one]
  refine ⟨fun i => ?_, hz.2.2.trans_lt (by norm_num)⟩
  have h := hz.1 i
  rw [logLength, ← neg_log_norm_cartesianFibre hs hz.2.1] at h
  exact (Real.log_neg_iff (norm_pos_iff.mpr (cartesianFibre_ne_zero hs hz.2.1 i))).mp
    (by linarith [Nat.cast_nonneg (α := ℝ) p])

/-- In logarithms, membership in the Cartesian patch is precisely the
tube constraint including the missing coordinate. -/
theorem polarProjection_preimage_independentDomain (p q : ℕ) (hs : s ≠ 0) :
    polarProjection ⁻¹' independentDomain p q s = tube p q (logLength s) := by
  ext z
  rw [mem_preimage, independentDomain, mem_ofPred_eq, cartesianFibre_polarProjection]
  constructor
  · rintro ⟨_, h⟩
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one] at h
    refine ⟨fun i => ?_, h.2⟩
    have hi := h.1 i
    rwa [norm_logParam hs, Real.exp_lt_one_iff, neg_lt_zero] at hi
  · intro hz
    exact ⟨fun _ => Complex.exp_ne_zero _, logParam_mem_ball hs hz⟩

theorem polarProjection_image_tube (p q : ℕ) (hs : s ≠ 0) :
    polarProjection '' tube p q (logLength s) = independentDomain p q s := by
  rw [← polarProjection_preimage_independentDomain p q hs]
  apply image_preimage_eq_of_subset
  intro z hz
  refine ⟨(fun j => -Complex.log (z.1 j), z.2), Prod.ext (funext fun j => ?_) rfl⟩
  simp [polarProjection, Complex.exp_log (hz.1 j)]

/-- The closed angular box projects onto all independent points in the
inner chart, including those on the branch cut. -/
theorem polarProjection_image_innerBox (p q : ℕ) (T : ℝ) :
    polarProjection '' innerBox p q T = independentBox p q T := by
  rw [← preimage_independentBox_inter_angularBox]
  ext z
  constructor
  · rintro ⟨w, ⟨hw, _⟩, rfl⟩
    exact hw
  · intro hz
    let w : LogSpace p q := (fun j => -Complex.log (z.1 j), z.2)
    have he : polarProjection w = z := by
      refine Prod.ext (funext fun j => ?_) rfl
      simp [polarProjection, w, Complex.exp_log (hz.2.1 j)]
    refine ⟨w, ⟨show polarProjection w ∈ independentBox p q T by rwa [he], ?_⟩, he⟩
    intro i
    simpa only [w, Complex.neg_im, abs_neg, Complex.log_im] using Complex.abs_arg_le_pi (z.1 i)

theorem isCompact_independentBox (p q : ℕ) (T : ℝ) : IsCompact (independentBox p q T) := by
  rw [← polarProjection_image_innerBox]
  exact (isCompact_innerBox _ _ _).image continuous_polarProjection

theorem cartesianFibre_injective (s : ℂ) :
    Function.Injective (cartesianFibre (p := p) (q := q) s) := by
  intro z w h
  exact Prod.ext (funext fun i => congrFun (congrArg Prod.fst h) (some i))
    (congrArg Prod.snd h : (cartesianFibre s z).2 = (cartesianFibre s w).2)

theorem analyticAt_polarProjection (z : LogSpace p q) :
    AnalyticAt ℂ polarProjection z := by
  suffices ContDiffAt ℂ ω polarProjection z from this.analyticAt
  unfold polarProjection
  fun_prop

@[fun_prop] theorem differentiable_polarProjection :
    Differentiable ℂ (polarProjection (p := p) (q := q)) :=
  fun z => (analyticAt_polarProjection z).differentiableAt

theorem cartesianFibre_comp_polarProjection (p q : ℕ) (s : ℂ) :
    cartesianFibre s ∘ polarProjection = logParam (p := p) (q := q) s :=
  funext (cartesianFibre_polarProjection s)

theorem cartesianFibre_image_independentDomain (p q : ℕ) (hs : s ≠ 0) :
    cartesianFibre s '' independentDomain p q s =
      {w | w ∈ ball 0 1 ∧ ∏ i, w.1 i = s} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.2, prod_cartesianFibre _ hz.1⟩
  · rintro ⟨hw, hprod⟩
    obtain ⟨z, rfl, _⟩ := exists_logParam hs hprod
    refine ⟨polarProjection z, ⟨fun _ => Complex.exp_ne_zero _, ?_⟩,
      cartesianFibre_polarProjection s z⟩
    rwa [cartesianFibre_polarProjection]

theorem cartesianFibre_image_independentBox (p q : ℕ) (s : ℂ) (T : ℝ) :
    cartesianFibre s '' independentBox p q T = logParam s '' innerBox p q T := by
  rw [← polarProjection_image_innerBox, ← Set.image_comp, cartesianFibre_comp_polarProjection]

/-- The original compact coordinate patch on a punctured fibre is obtained
by the Cartesian parametrization of the independent variables. -/
theorem Model.core_eq_cartesian_image {X : Type*} [TopologicalSpace X] (M : Model X)
    {c : Chart X} {t : ℂ} (hc : c ∈ M.atlas) (ht : t ≠ 0) :
    M.fibre t ∩ c.core = (c.map ∘ cartesianFibre (t / c.a)) ''
      independentBox c.p c.q (c.length t) := by
  rw [M.core_eq_image hc ht, Set.image_comp, cartesianFibre_image_independentBox]
  exact Set.image_comp _ _ _

theorem analyticAt_logParam (s : ℂ) (z : LogSpace p q) : AnalyticAt ℂ (logParam s) z := by
  rw [← cartesianFibre_comp_polarProjection]
  exact (analyticAt_cartesianFibre s (fun _ => Complex.exp_ne_zero _)).comp
    (analyticAt_polarProjection z)

@[fun_prop] theorem differentiable_logParam (s : ℂ) :
    Differentiable ℂ (logParam (p := p) (q := q) s) :=
  fun z => (analyticAt_logParam s z).differentiableAt

/-- Chain rule for the logarithmic parametrization, valid at every lift
regardless of the choice of angular period. -/
theorem fderiv_logParam (s : ℂ) (z : LogSpace p q) :
    fderiv ℂ (logParam s) z =
      (fderiv ℂ (cartesianFibre s) (polarProjection z)).comp (fderiv ℂ polarProjection z) := by
  rw [← cartesianFibre_comp_polarProjection]
  exact fderiv_comp z
    (analyticAt_cartesianFibre s (fun _ => Complex.exp_ne_zero _)).differentiableAt
    (differentiable_polarProjection z)

end UniformSkoda
