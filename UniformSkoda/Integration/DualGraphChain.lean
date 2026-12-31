module

public import UniformSkoda.Snc.Strata
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import UniformSkoda.Strata

/-!
# The finite dual graph of a labelled SNC fibre

Li §2.3, Proposition 2.4. The central fibre is preconnected by properness,
connectedness of the punctured fibres and the local product equations.
Its finite closed covering by components has connected intersection
graph whenever the central fibre is nonempty. The empty family needs
no extra hypothesis for the pairwise reachability statement.
-/

public section
noncomputable section

open Set

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- One edge for each pair of distinct components meeting in the total space. -/
@[expose] def dualGraph : SimpleGraph I where
  Adj i j := i ≠ j ∧ (S.component i ∩ S.component j).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem dualGraph_adj {i j : I} :
    S.dualGraph.Adj i j ↔ i ≠ j ∧ (S.component i ∩ S.component j).Nonempty := Iff.rfl

/-- A coordinate vanishes at every central point, and its label
provides the component containing the point. -/
theorem iUnion_component : (⋃ i, S.component i) = S.fibre 0 := by
  refine Subset.antisymm (iUnion_subset S.vertical) ?_
  intro x hx
  obtain ⟨P, _, rfl⟩ := S.exists_framed hx
  obtain ⟨i, hi⟩ := P.labels_nonempty
  exact mem_iUnion.mpr ⟨i, (P.mem_labels_iff i).mp hi⟩

theorem central_nonempty_iff : (S.fibre 0).Nonempty ↔ Nonempty I := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← S.iUnion_component] at hx
    obtain ⟨i, _⟩ := mem_iUnion.mp hx
    exact ⟨i⟩
  · rintro ⟨i⟩
    exact (S.nonempty i).mono (S.vertical i)

section Finite

variable [Finite I]

/-- Any nontrivial partition of the labels is crossed by an edge.
The two unions used in the separation argument are finite and closed. -/
theorem exists_adjacent_of_cut (P : I → Prop) (hp : ∃ i, P i) (hn : ∃ j, ¬ P j) :
    ∃ i j, P i ∧ ¬ P j ∧ i ≠ j ∧ (S.component i ∩ S.component j).Nonempty := by
  let U := fun Q : I → Prop => ⋃ i : Subtype Q, S.component i.val
  have hcl (Q : I → Prop) : IsClosed (U Q) :=
    isClosed_iUnion_of_finite fun i => S.isClosed_component i.val
  have hne (Q : I → Prop) (h : ∃ i, Q i) : (S.fibre 0 ∩ U Q).Nonempty := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨x, hx⟩ := S.nonempty i
    exact ⟨x, S.vertical i hx, mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩⟩
  have hcov : S.fibre 0 ⊆ U P ∪ U (fun i => ¬ P i) := by
    intro x hx
    rw [← S.iUnion_component] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases h : P i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
  have hcon : IsPreconnected (S.fibre 0) := S.model.central_preconnected
  obtain ⟨x, _, hx, hy⟩ := isPreconnected_closed_iff.mp hcon _ _ (hcl _) (hcl _) hcov
    (hne P hp) (hne _ hn)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  exact ⟨i.val, j.val, i.property, j.property,
    fun he => j.property (he ▸ i.property), x, hi, hj⟩

/-- A property that passes to each adjacent component holds everywhere
as soon as it holds for a single label. -/
theorem adjacent_induction {P : I → Prop} {i : I} (hi : P i)
    (step : ∀ j k, j ≠ k → (S.component j ∩ S.component k).Nonempty → P j → P k) :
    ∀ j, P j := by
  intro j
  by_contra h
  obtain ⟨l, k, hl, hk, hne, hadj⟩ := S.exists_adjacent_of_cut P ⟨i, hi⟩ ⟨j, h⟩
  exact hk (step l k hne hadj hl)

theorem dualGraph_preconnected : S.dualGraph.Preconnected := by
  intro i
  apply S.adjacent_induction (P := S.dualGraph.Reachable i) (SimpleGraph.Reachable.refl i)
  intro j k hne hadj hj
  exact hj.trans (SimpleGraph.Adj.reachable (G := S.dualGraph) ⟨hne, hadj⟩)

theorem dualGraph_connected [Nonempty I] : S.dualGraph.Connected :=
  ⟨S.dualGraph_preconnected⟩

theorem dualGraph_connected_iff : S.dualGraph.Connected ↔ (S.fibre 0).Nonempty := by
  rw [S.central_nonempty_iff]
  exact ⟨fun h => h.nonempty, fun _ => S.dualGraph_connected⟩

end Finite

variable [Fintype I]

/-- A simple path uses at most one fewer edges than the number of components. -/
theorem exists_dualGraph_path (i j : I) :
    ∃ p : S.dualGraph.Walk i j, p.IsPath ∧ p.length ≤ Fintype.card I - 1 := by
  obtain ⟨p, hp⟩ := (S.dualGraph_preconnected i j).exists_isPath
  exact ⟨p, hp, Nat.le_sub_one_of_lt hp.length_lt⟩

/-- Explicit list of consecutive labels in the form of an indexed chain.
Only indices in `[0,n]` are used. No label repeats on this interval. -/
theorem exists_overlap_chain (i j : I) :
    ∃ (n : ℕ) (c : ℕ → I), n ≤ Fintype.card I - 1 ∧ c 0 = i ∧ c n = j ∧
      InjOn c (Iic n) ∧ ∀ k < n, c k ≠ c (k + 1) ∧
        (S.component (c k) ∩ S.component (c (k + 1))).Nonempty := by
  obtain ⟨p, hp, hlen⟩ := S.exists_dualGraph_path i j
  exact ⟨p.length, p.getVert, hlen, p.getVert_zero, p.getVert_length, hp.getVert_injOn,
    fun _ hk => p.adj_getVert_succ hk⟩

end UniformSkoda.Snc.Family
