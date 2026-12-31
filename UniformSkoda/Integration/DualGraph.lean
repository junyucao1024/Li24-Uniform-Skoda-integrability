module

public import UniformSkoda.Integration.DualGraphChain

/-!
# Uniform propagation over the finite dual graph

Li §2.3, Proposition 2.4. The same loss function can be iterated
at most `card I - 1` times. More generally, each directed edge can
supply its own output bound and parameter neighbourhood for any fixed
input bound. The starting component may vary with the parameter and
with the potential.
-/

public section
noncomputable section

open Set Filter Function

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

section Iteration

variable [Fintype I] {i : I}

/-- A finite-stage induction, requiring the step only up to the
last possible edge of a simple path. -/
theorem adjacent_stages {P : ℕ → I → Prop} (hi : P 0 i)
    (step : ∀ k < Fintype.card I - 1, ∀ j l, j ≠ l →
      (S.component j ∩ S.component l).Nonempty → P k j → P (k + 1) l) :
    ∀ j, ∃ k ≤ Fintype.card I - 1, P k j := by
  intro j
  obtain ⟨n, c, hn, h0, hj, _, hc⟩ := S.exists_overlap_chain i j
  have hall (k : ℕ) (hk : k ≤ n) : P k (c k) := by
    induction k with
    | zero => rwa [h0]
    | succ k ih =>
      obtain ⟨hne, hadj⟩ := hc k hk
      exact step k (lt_of_lt_of_le hk hn) _ _ hne hadj (ih (Nat.le_of_succ_le hk))
  exact ⟨n, hn, hj ▸ hall n le_rfl⟩

variable {α : Type*} {P : I → α → Prop} {a : α}

/-- The loss need not be monotone when recording the stage reached
by each individual component. -/
theorem exists_adjacent_iterate (f : α → α) (hi : P i a)
    (step : ∀ j k, j ≠ k → (S.component j ∩ S.component k).Nonempty →
      ∀ b, P j b → P k (f b)) :
    ∀ j, ∃ n ≤ Fintype.card I - 1, P j (f^[n] a) := by
  apply S.adjacent_stages (P := fun n j => P j (f^[n] a)) hi
  intro n _ j k hne hadj hj
  rw [Function.iterate_succ_apply']
  exact step j k hne hadj _ hj

/-- One uniform constant after at most the number of components minus
one applications of a monotone loss function. -/
theorem adjacent_iterate [Preorder α] (f : α → α) (hf : Monotone f) (ha : a ≤ f a)
    (hP : ∀ j, Monotone (P j)) (hi : P i a)
    (step : ∀ j k, j ≠ k → (S.component j ∩ S.component k).Nonempty →
      ∀ b, P j b → P k (f b)) :
    ∀ j, P j (f^[Fintype.card I - 1] a) := by
  intro j
  obtain ⟨n, hn, hj⟩ := S.exists_adjacent_iterate f hi step j
  exact hP j (hf.monotone_iterate_of_le_map ha hn) hj

/-- If the loss itself has no monotonicity, keep the larger of the
old bound and the new bound at every step. -/
theorem adjacent_iterate_max [LinearOrder α] (f : α → α)
    (hP : ∀ j, Monotone (P j)) (hi : P i a)
    (step : ∀ j k, j ≠ k → (S.component j ∩ S.component k).Nonempty →
      ∀ b, P j b → P k (f b)) :
    ∀ j, P j ((fun b => max b (f b))^[Fintype.card I - 1] a) := by
  let F := fun b => max b (f b)
  have hF : Monotone fun n : ℕ => F^[n] a := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact le_max_left _ _
  have hstep : ∀ j k, j ≠ k → (S.component j ∩ S.component k).Nonempty →
      ∀ b, P j b → P k (F b) :=
    fun j k hne hadj b hj => hP k (le_max_right b (f b)) (step j k hne hadj b hj)
  intro j
  obtain ⟨n, hn, hj⟩ := S.exists_adjacent_iterate F hi hstep j
  exact hP j (hF hn) hj

end Iteration

section Eventual

variable [Finite I] {Ω W : Type*} {l : Filter Ω} {H : Ω → W → Prop}
    {P : Ω → W → I → ℝ → Prop} {A : ℝ}

/-- A fixed source controls each target on some neighbourhood. Edge
constants and neighbourhoods may depend on the previous bound. -/
theorem eventually_transfer_from (hA : 0 < A)
    (step : ∀ i j, i ≠ j → (S.component i ∩ S.component j).Nonempty →
      ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ t in l, ∀ u, H t u → P t u i C → P t u j D) (i : I) :
    ∀ j, ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in l, ∀ u, H t u → P t u i A → P t u j B := by
  apply S.adjacent_induction (i := i) (P := fun j =>
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in l, ∀ u, H t u → P t u i A → P t u j B)
  · exact ⟨A, hA, Eventually.of_forall fun _ _ _ h => h⟩
  · rintro j k hne hadj ⟨C, hC, hj⟩
    obtain ⟨D, hD, hk⟩ := step j k hne hadj C hC
    refine ⟨D, hD, ?_⟩
    filter_upwards [hj, hk] with t hjt hkt
    exact fun u hu h => hkt u hu (hjt u hu h)

/-- The source can depend on both `t` and `u`. There is one bound
and one neighbourhood for all targets and all admissible potentials. -/
theorem eventually_uniform_of_adjacent (hP : ∀ t u, H t u → ∀ i, Monotone (P t u i))
    (hA : 0 < A) (hstart : ∀ᶠ t in l, ∀ u, H t u → ∃ i, P t u i A)
    (step : ∀ i j, i ≠ j → (S.component i ∩ S.component j).Nonempty →
      ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ t in l, ∀ u, H t u → P t u i C → P t u j D) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in l, ∀ u, H t u → ∀ j, P t u j M := by
  choose B _ hb using S.eventually_transfer_from hA step
  obtain ⟨M, hM⟩ := (finite_range fun p : I × I => B p.1 p.2).bddAbove
  have hall : ∀ᶠ t in l, ∀ i j, ∀ u, H t u → P t u i A → P t u j (B i j) :=
    eventually_all.mpr fun i => eventually_all.mpr (hb i)
  refine ⟨max A M, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hstart, hall] with t ht h
  intro u hu j
  obtain ⟨i, hi⟩ := ht u hu
  have hle : B i j ≤ M := hM (mem_range_self (i, j))
  exact hP t u hu j (hle.trans (le_max_right _ _)) (h i j u hu hi)

end Eventual
end UniformSkoda.Snc.Family
