module

public import UniformSkoda.TestFunction.Volume

/-!
# Choosing a smallest branch coordinate

Li §2.3. To bound the background volume uniformly, cover each
adapted chart by the pieces where a fixed branch coordinate has
smallest modulus. Interchanging that coordinate with the first
coordinate gives another adapted chart of the original family.
-/

public section
noncomputable section

open Set Metric MeasureTheory

namespace UniformSkoda.TestFunction

variable {p q : ℕ}

/-- Exchange two branch coordinates, preserving the transverse coordinates. -/
@[expose] def swapFirst (k : Option (Fin p)) : Ambient p q ≃L[ℂ] Ambient p q :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (fun i => w.1 (Equiv.swap none k i), w.2)
      invFun := fun w => (fun i => w.1 (Equiv.swap none k i), w.2)
      left_inv := by intro w; simp
      right_inv := by intro w; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

@[simp] theorem swapFirst_fst (k : Option (Fin p)) (w : Ambient p q) (i : Option (Fin p)) :
    (swapFirst k w).1 i = w.1 (Equiv.swap none k i) := rfl

@[simp] theorem swapFirst_swapFirst (k : Option (Fin p)) (w : Ambient p q) :
    swapFirst k (swapFirst k w) = w :=
  Prod.ext (funext fun _ => by simp) rfl

theorem swapFirst_mem_closedBall (k : Option (Fin p)) {w : Ambient p q}
    (hw : w ∈ closedBall 0 1) : swapFirst k w ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one] at hw ⊢
  exact ⟨fun _ => hw.1 _, hw.2⟩

theorem swapFirst_mem_ball (k : Option (Fin p)) {w : Ambient p q}
    (hw : w ∈ ball 0 1) : swapFirst k w ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one] at hw ⊢
  exact ⟨fun _ => hw.1 _, hw.2⟩

end UniformSkoda.TestFunction

namespace UniformSkoda.Snc.Family.Polydisc

open UniformSkoda.TestFunction

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc)

/-- Make the coordinate labelled by `k` the dependent variable. -/
@[expose] def swapBranch (k : Option (Fin P.p)) : S.Polydisc where
  p := P.p
  q := P.q
  dim := P.dim
  map := (swapFirst (q := P.q) k).toHomeomorph.toOpenPartialHomeomorph.trans P.map
  source := fun _ hz => ⟨trivial, P.source (swapFirst_mem_closedBall k hz)⟩
  analytic := fun z hz => (P.analytic _ (swapFirst_mem_closedBall k hz)).comp z
    (swapFirst k).contDiff.contDiffAt.contMDiffAt
  inverse := fun z hz => (swapFirst (q := P.q) k).symm.contDiff.contDiffAt.contMDiffAt.comp
    (P.map (swapFirst k z)) (P.inverse _ (swapFirst_mem_closedBall k hz))
  a := P.a
  a_ne := P.a_ne
  equation := by
    intro z hz
    change S.π (P.map (swapFirst k z)) = _
    rw [P.equation _ (swapFirst_mem_closedBall k hz)]
    exact congrArg (P.a * ·) (Equiv.prod_comp (Equiv.swap none k) z.1)
  label := (Equiv.swap none k).toEmbedding.trans P.label
  branches := by
    intro z hz i
    refine (P.branches _ (swapFirst_mem_closedBall k hz) i).trans ?_
    constructor
    · rintro ⟨j, hj, hj'⟩
      exact ⟨Equiv.swap none k j, by simpa using hj, hj'⟩
    · rintro ⟨j, hj, hj'⟩
      exact ⟨Equiv.swap none k j, hj, by simpa using hj'⟩

/-- Subdomain where the dependent coordinate has smallest modulus.
Points tied for the minimum may occur on several pieces. -/
@[expose] def minDomain (t : ℂ) : Set (LogSpace P.p P.q) :=
  independentDomain P.p P.q (t / P.a) ∩
    {u | ∀ j, ‖(cartesianFibre (t / P.a) u).1 none‖ ≤ ‖u.1 j‖}

theorem measurableSet_minDomain (t : ℂ) : MeasurableSet (P.minDomain t) := by
  refine (isOpen_independentDomain _ _ _).measurableSet.inter ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => measurableSet_le ?_ ?_
  · change Measurable fun u : LogSpace P.p P.q => ‖t / P.a / (∏ i, u.1 i)‖
    fun_prop
  · fun_prop

theorem minDomain_subset_ball (t : ℂ) :
    P.minDomain t ⊆ ball 0 1 := by
  intro u hu
  have h := hu.1.2
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one] at h ⊢
  exact ⟨fun j => h.1 (some j), h.2⟩

/-- A smallest-coordinate piece in the original space. -/
@[expose] def minPatch (t : ℂ) : Set X :=
  P.param t '' P.minDomain t

theorem mem_minPatch {t : ℂ} (ht : t ≠ 0) {w : Ambient P.p P.q}
    (hw : w ∈ ball 0 1) (hf : P.map w ∈ S.fibre t)
    (hmin : ∀ j, ‖w.1 none‖ ≤ ‖w.1 (some j)‖) : P.map w ∈ P.minPatch t := by
  obtain ⟨hz, he⟩ := P.graph_recover ht hw hf
  let u := (flatten P.graphDim).symm (P.graphProjection w)
  refine ⟨u, ⟨hz, ?_⟩, congrArg P.map he⟩
  intro j
  change ‖(P.graph t (P.graphProjection w)).1 none‖ ≤
    ‖(P.graph t (P.graphProjection w)).1 (some j)‖
  rw [he]
  exact hmin j

/-- Every point is accounted for by one of finitely many permutations. -/
theorem subset_iUnion_minPatch {t : ℂ} (ht : t ≠ 0) :
    S.fibre t ∩ P.map '' ball 0 1 ⊆ ⋃ k, (P.swapBranch k).minPatch t := by
  rintro x ⟨hf, w, hw, rfl⟩
  obtain ⟨k, _, hmin⟩ := Finset.univ.exists_min_image (fun j => ‖w.1 j‖) Finset.univ_nonempty
  have he : (P.swapBranch k).map (swapFirst k w) = P.map w :=
    congrArg P.map (swapFirst_swapFirst k w)
  refine mem_iUnion.mpr ⟨k, ?_⟩
  rw [← he]
  refine (P.swapBranch k).mem_minPatch ht (swapFirst_mem_ball k hw) (he.symm ▸ hf) ?_
  intro j
  change Fin P.p at j
  change ‖w.1 (Equiv.swap none k none)‖ ≤ ‖w.1 (Equiv.swap none k (some j))‖
  rw [Equiv.swap_apply_left]
  exact hmin _ (Finset.mem_univ _)

end UniformSkoda.Snc.Family.Polydisc
