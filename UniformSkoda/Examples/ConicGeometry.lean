module

public import UniformSkoda.Examples.ConicCharts
public import UniformSkoda.Snc.Family

/-!
# The node and the smooth fibres of the conic family

The two projective lines in the special fibre are labelled by their
vanishing coordinates. On the third patch the equation is exactly
`t = u v`. Away from their unique intersection the parameter is
itself a coordinate. Each nonzero fibre is the union of two copies
of the affine line meeting over the nonzero parameters of either line.
-/

public section
noncomputable section

open Set Filter IsManifold
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- The line cut out by the vanishing of the corresponding coordinate. -/
@[expose] def component (i : Fin 2) : Set X :=
  {x | π x = 0 ∧ (project x).rep i.castSucc = 0}

/-- The point over the origin with homogeneous coordinates `[0:0:1]`. -/
@[expose] def node : X := param 2 0

theorem node_base : π node = 0 := by simp [node, π_param, base]

theorem base_z {x : X} (hx : project x ∈ patch 2) :
    π x = coords 2 x 0 * coords 2 x 1 := by
  simpa [base] using (base_coords hx).symm

theorem component_z {x : X} (hx : project x ∈ patch 2) (i : Fin 2) :
    x ∈ component i ↔ coords 2 x i = 0 := by
  have hu : coords 2 x i = lift 2 (project x) i.castSucc := by fin_cases i <;> rfl
  have hz : (project x).rep i.castSucc = 0 ↔ coords 2 x i = 0 := by
    rw [hu]
    exact not_iff_not.mp (lift_ne_zero_iff (j := i.castSucc) hx).symm
  refine ⟨fun h => hz.mp h.2, fun h => ⟨?_, hz.mpr h⟩⟩
  rw [base_z hx]
  fin_cases i <;> simp at h <;> simp [h]

theorem node_mem (i : Fin 2) : node ∈ component i :=
  (component_z (param_mem 2 0) i).mpr (by rw [coords_param]; rfl)

theorem component_x {x : X} (hx : project x ∈ patch 0) (i : Fin 2) :
    x ∈ component i ↔ 1 = i ∧ π x = 0 := by
  have hn : (project x).rep 0 ≠ 0 := hx
  fin_cases i
  · change (π x = 0 ∧ (project x).rep 0 = 0) ↔ (1 : Fin 2) = 0 ∧ π x = 0
    simp [hn]
  · refine ⟨fun h => ⟨rfl, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    exact (mul_eq_zero.mp ((equation x).trans (by rw [h.2, zero_mul]))).resolve_left hn

theorem component_y {x : X} (hx : project x ∈ patch 1) (i : Fin 2) :
    x ∈ component i ↔ 0 = i ∧ π x = 0 := by
  have hn : (project x).rep 1 ≠ 0 := hx
  fin_cases i
  · refine ⟨fun h => ⟨rfl, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    exact (mul_eq_zero.mp ((equation x).trans (by rw [h.2, zero_mul]))).resolve_right hn
  · change (π x = 0 ∧ (project x).rep 1 = 0) ↔ (0 : Fin 2) = 1 ∧ π x = 0
    simp [hn]

/-- Outside the first two patches only the node remains. -/
theorem eq_node {x : X} (h₀ : project x ∉ patch 0) (h₁ : project x ∉ patch 1) :
    x = node := by
  have hx : project x ∈ patch 2 := by
    obtain ⟨i, hi⟩ := cover (project x)
    fin_cases i
    · exact (h₀ hi).elim
    · exact (h₁ hi).elim
    · exact hi
  have he : coords 2 x = 0 := by
    funext j
    fin_cases j
    · exact not_ne_iff.mp (mt (lift_ne_zero_iff (j := 0) hx).mp h₀)
    · exact not_ne_iff.mp (mt (lift_ne_zero_iff (j := 1) hx).mp h₁)
  exact (param_coords hx).symm.trans (congrArg (param 2) he)

theorem inter_eq_node : component 0 ∩ component 1 = {node} := by
  ext x
  exact ⟨fun h => eq_node (fun h' => h' h.1.2) (fun h' => h' h.2.2),
    fun he => (mem_singleton_iff.mp he).symm ▸ ⟨node_mem 0, node_mem 1⟩⟩

/-- The two standard affine-line parametrizations are given by `i = 0, 1`. -/
@[expose] def line (i : Fin 3) (t w : ℂ) : X := param i ![t, w]

theorem continuous_line (i : Fin 3) (t : ℂ) : Continuous (line i t) :=
  (continuous_param i).comp (show Continuous (fun w : ℂ => (![t, w] : E)) by
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop)

theorem line_time {i : Fin 3} (hi : i ≠ 2) (t w : ℂ) : π (line i t w) = t := by
  simp [line, π_param, base, hi]

theorem mem_line {i : Fin 3} {x : X} {t : ℂ} (hi : i ≠ 2)
    (ht : π x = t) (hx : project x ∈ patch i) : x ∈ range (line i t) := by
  refine ⟨lift i (project x) 2, ?_⟩
  simpa [coords, hi, ht, line] using param_coords hx

theorem connected_fibre {t : ℂ} (ht : t ≠ 0) : IsConnected (π ⁻¹' {t}) := by
  have he : π ⁻¹' {t} = range (line 0 t) ∪ range (line 1 t) := by
    ext x
    change π x = t ↔ _
    constructor
    · intro hx
      by_cases h₀ : project x ∈ patch 0
      · exact Or.inl (mem_line (by decide) hx h₀)
      by_cases h₁ : project x ∈ patch 1
      · exact Or.inr (mem_line (by decide) hx h₁)
      rw [eq_node h₀ h₁, node_base] at hx
      exact (ht hx.symm).elim
    · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩) <;> exact line_time (by decide) _ _
  have hu : project (line 0 t 1) ∈ patch 1 := by
    rw [← lift_ne_zero_iff (show project (line 0 t 1) ∈ patch 0 from param_mem _ _)]
    simp [line, lift_param, vector, ht]
  rw [he]
  exact IsConnected.union ⟨line 0 t 1, mem_range_self _, mem_line (by decide)
    (line_time (by decide) _ _) hu⟩ (isConnected_range (continuous_line _ _))
    (isConnected_range (continuous_line _ _))

/-- On either of the two patches at infinity there is just one branch,
equal to the coordinate `t = 0`. -/
private theorem simple_edge {x : X} {j : Fin 3} (i : Fin 2) (hj : j ≠ 2)
    (hx : project x ∈ patch j) (ht : π x = 0)
    (hb : ∀ y : X, project y ∈ patch j → ∀ k, y ∈ component k ↔ i = k ∧ π y = 0) :
    Snc.SimpleAt (ContinuousLinearEquiv.refl ℂ E) π component x := by
  let J : Finset (Fin 2) := {0}
  have hz (a : J) : a.val = 0 := Finset.mem_singleton.mp a.property
  let l : J ↪ Fin 2 := ⟨fun _ => i, fun a b _ => Subtype.ext ((hz a).trans (hz b).symm)⟩
  have he (y : X) (k : J) : coords j y k = π y := by rw [hz k]; simp [coords, hj]
  refine ⟨chart j, chart_mem j, hx, J, l, fun _ => 1, fun k => (he x k).trans ht,
    contMDiffAt_const, one_ne_zero, ?_⟩
  filter_upwards [(chart j).open_source.mem_nhds hx] with y hy
  change π y = 1 * ∏ k : J, coords j y k ∧
    ∀ a, y ∈ component a ↔ ∃ k : J, l k = a ∧ coords j y k = 0
  constructor
  · rw [Finset.prod_coe_sort, Finset.prod_singleton, one_mul]
    simp [coords, hj]
  · intro a
    rw [hb y hy a]
    exact ⟨fun h => ⟨⟨0, Finset.mem_singleton_self _⟩, h.1, (he y _).trans h.2⟩,
      fun ⟨k, hk, hk'⟩ => ⟨hk, (he y k).symm.trans hk'⟩⟩

/-- The exact product equation and both labels occur at the origin. -/
theorem simple_node : Snc.SimpleAt (ContinuousLinearEquiv.refl ℂ E) π component node := by
  let J : Finset (Fin 2) := Finset.univ
  let l : J ↪ Fin 2 := ⟨Subtype.val, Subtype.val_injective⟩
  have hx : node ∈ (chart 2).source := param_mem 2 0
  refine ⟨chart 2, chart_mem 2, hx, J, l, fun _ => 1, ?_, contMDiffAt_const, one_ne_zero, ?_⟩
  · intro j
    exact (component_z hx j).mp (node_mem j)
  filter_upwards [(chart 2).open_source.mem_nhds hx] with y hy
  change π y = 1 * ∏ k : J, coords 2 y k ∧
    ∀ a, y ∈ component a ↔ ∃ k : J, l k = a ∧ coords 2 y k = 0
  constructor
  · rw [Finset.prod_coe_sort, one_mul]
    exact (base_z hy).trans (Fin.prod_univ_two _).symm
  · intro a
    rw [component_z hy a]
    refine ⟨fun h => ⟨⟨a, Finset.mem_univ _⟩, rfl, h⟩, ?_⟩
    rintro ⟨k, rfl, hk⟩
    exact hk

theorem simple (x : X) (ht : π x = 0) :
    Snc.SimpleAt (ContinuousLinearEquiv.refl ℂ E) π component x := by
  by_cases h₀ : project x ∈ patch 0
  · exact simple_edge 1 (by decide) h₀ ht (fun _ => component_x)
  by_cases h₁ : project x ∈ patch 1
  · exact simple_edge 0 (by decide) h₁ ht (fun _ => component_y)
  rw [eq_node h₀ h₁]
  exact simple_node

end UniformSkoda.Examples.Conic
