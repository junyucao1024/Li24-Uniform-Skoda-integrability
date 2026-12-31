module

public import UniformSkoda.Examples.Conic
public import UniformSkoda.Snc.Strata

/-!
# The two components of the central fibre

The complement of the node in each line is a single affine chart.
The other chart is a coordinate axis in the product coordinates.
These charts meet, so the two labels really do represent connected
components of the smooth part of the central fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- The coordinate axis in the patch containing the node. -/
@[expose] def axis (j : Fin 2) (w : ℂ) : X := param 2 (Pi.single j w)

theorem continuous_axis (j : Fin 2) : Continuous (axis j) :=
  (continuous_param 2).comp (show Continuous (fun w : ℂ => (Pi.single j w : E)) by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k; simp; exact continuous_id
    · simp [Pi.single_eq_of_ne h]; exact continuous_const)

theorem axis_mem {i j : Fin 2} (hij : i ≠ j) (w : ℂ) : axis j w ∈ component i := by
  rw [axis, component_z (param_mem 2 _), coords_param, Pi.single_eq_of_ne hij]

theorem axis_unit (j : Fin 2) : project (axis j 1) ∈ patch j.castSucc := by
  rw [axis, ← lift_ne_zero_iff (param_mem 2 _), lift_param]
  have he (v : E) : vector 2 v j.castSucc = v j := by fin_cases j <;> rfl
  rw [he, Pi.single_eq_same]
  exact one_ne_zero

theorem component_ne {i j : Fin 2} (hij : i ≠ j) : component i ≠ component j := by
  intro he
  have h : axis j 1 ∈ component j := he ▸ axis_mem hij 1
  exact axis_unit j h.2

theorem component_compact (i : Fin 2) : IsCompact (component i) :=
  (proper.isCompact_preimage (K := {0}) isCompact_singleton).of_isClosed_subset
    (S.isClosed_component i) (S.vertical i)

private theorem component_line {i j : Fin 2} (hij : i ≠ j) {x : X}
    (hx : project x ∈ patch j.castSucc) : x ∈ component i ↔ π x = 0 := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact (component_y hx 0).trans (and_iff_right rfl)
  · exact (component_x hx 1).trans (and_iff_right rfl)
  · exact (hij rfl).elim

/-- The punctured component is one affine line. -/
theorem component_sdiff_node {i j : Fin 2} (hij : i ≠ j) :
    component i \ {node} = range (line j.castSucc 0) := by
  have hj : j.castSucc ≠ 2 := by fin_cases j <;> decide
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    apply mem_line hj hx.1
    by_contra h
    have hi : project x ∉ patch i.castSucc := fun hu => hu hx.2
    apply hn
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact eq_node hi h
    · exact eq_node h hi
    · exact (hij rfl).elim
  · rintro ⟨w, rfl⟩
    have hm : project (line j.castSucc 0 w) ∈ patch j.castSucc := param_mem _ _
    refine ⟨(component_line hij hm).mpr (line_time hj _ _), ?_⟩
    intro he
    rw [mem_singleton_iff.mp he] at hm
    exact hm (node_mem j).2

theorem component_sdiff_connected (i : Fin 2) : IsConnected (component i \ {node}) := by
  obtain ⟨j, hj⟩ := exists_ne i
  rw [component_sdiff_node hj.symm]
  exact isConnected_range (continuous_line _ _)

/-- Each of the two compact projective lines is connected. -/
theorem component_connected (i : Fin 2) : IsConnected (component i) := by
  obtain ⟨j, hj⟩ := exists_ne i
  have he : component i = component i \ {node} ∪ range (axis j) := by
    apply Subset.antisymm
    · intro x hx
      by_cases hn : x = node
      · subst x; exact Or.inr ⟨0, by simp [axis, node]⟩
      · exact Or.inl ⟨hx, hn⟩
    · exact union_subset sdiff_subset (range_subset_iff.mpr (axis_mem hj.symm))
  rw [he]
  refine IsConnected.union ⟨axis j 1, ⟨axis_mem hj.symm _, ?_⟩, mem_range_self _⟩
    (component_sdiff_connected i) (isConnected_range (continuous_axis j))
  intro h
  have hu := axis_unit j
  rw [mem_singleton_iff.mp h] at hu
  exact hu (node_mem j).2

end UniformSkoda.Examples.Conic
