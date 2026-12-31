module

public import UniformSkoda.Examples.ConicBasic

/-!
# Three holomorphic charts on the total space of the conic

At infinity use `(t,z/x)` or `(t,z/y)`; on the remaining patch use
`(x/z,y/z)`. All inverse charts are polynomial in a normalized
homogeneous representative. The transition to the next patch thus
only requires division by a nonzero polynomial.
-/

public section
noncomputable section

open Set Filter IsManifold
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- Parameter in each of the three charts. -/
@[expose] def base (i : Fin 3) (w : E) : ℂ :=
  if i = 2 then w 0 * w 1 else w 0

/-- The three normalized homogeneous parametrizations. -/
@[expose] def vector (i : Fin 3) (w : E) : Vec 3 :=
  if i = 0 then ![1, w 0 * w 1 ^ 2, w 1]
  else if i = 1 then ![w 0 * w 1 ^ 2, 1, w 1]
  else ![w 0, w 1, 1]

theorem vector_self (i : Fin 3) (w : E) : vector i w i = 1 := by
  fin_cases i <;> simp [vector]

theorem vector_ne (i : Fin 3) (w : E) : vector i w ≠ 0 := by
  intro h
  have he := vector_self i w
  simp [h] at he

theorem vector_equation (i : Fin 3) (w : E) :
    vector i w 0 * vector i w 1 = base i w * vector i w 2 ^ 2 := by
  fin_cases i <;> simp [vector, base]

theorem contDiff_base (i : Fin 3) : ContDiff ℂ ω (base i) := by
  unfold base
  fin_cases i <;> simp <;> fun_prop

theorem contDiff_vector (i : Fin 3) : ContDiff ℂ ω (vector i) := by
  rw [contDiff_pi]
  intro j
  fin_cases i <;> fin_cases j <;> simp [vector] <;> fun_prop

/-- The inverse chart on all of the model vector space. -/
@[expose] def param (i : Fin 3) (w : E) : X :=
  ⟨(base i w, Projectivization.mk ℂ (vector i w) (vector_ne i w)),
    (mk_mem_fibre _ _ _).mpr (vector_equation i w)⟩

theorem π_param (i : Fin 3) (w : E) : π (param i w) = base i w := rfl

theorem continuous_param (i : Fin 3) : Continuous (param i) :=
  ((contDiff_base i).continuous.prodMk
    (Projectivization.continuous_mk (contDiff_vector i).continuous (vector_ne i))).subtype_mk _

theorem param_mem (i : Fin 3) (w : E) : project (param i w) ∈ patch i :=
  (mk_mem_patch_iff i _ _).mpr (by rw [vector_self]; exact one_ne_zero)

theorem lift_param (i : Fin 3) (w : E) : lift i (project (param i w)) = vector i w := by
  change lift i (Projectivization.mk ℂ (vector i w) _) = _
  rw [lift_mk, vector_self, inv_one, one_smul]

/-- Two independent coordinates, chosen by the nonzero homogeneous entry. -/
@[expose] def coords (i : Fin 3) (x : X) : E :=
  if i = 2 then ![lift i (project x) 0, lift i (project x) 1]
  else ![π x, lift i (project x) 2]

theorem coords_param (i : Fin 3) (w : E) : coords i (param i w) = w := by
  funext j
  unfold coords
  rw [lift_param, π_param]
  fin_cases i <;> fin_cases j <;> simp [vector, base]

theorem base_coords {i : Fin 3} {x : X} (hx : project x ∈ patch i) :
    base i (coords i x) = π x := by
  by_cases h : i = 2
  · subst i
    simpa [base, coords, lift_self hx] using lift_equation hx
  · simp [base, coords, h]

theorem vector_coords {i : Fin 3} {x : X} (hx : project x ∈ patch i) :
    vector i (coords i x) = lift i (project x) := by
  have he := lift_equation hx
  have h1 := lift_self hx
  fin_cases i <;> simp at h1 he ⊢
  · rw [h1, one_mul] at he
    funext j
    fin_cases j <;> simp [vector, coords, h1, he]
  · rw [h1, mul_one] at he
    funext j
    fin_cases j <;> simp [vector, coords, h1, he]
  · funext j
    fin_cases j <;> simp [vector, coords, h1]

theorem param_coords {i : Fin 3} {x : X} (hx : project x ∈ patch i) :
    param i (coords i x) = x := by
  apply Subtype.ext
  apply Prod.ext (base_coords hx)
  change Projectivization.mk ℂ (vector i (coords i x)) _ = project x
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (lift_ne_zero hx)).mpr
    ⟨1, by rw [one_smul, vector_coords hx]⟩).trans (mk_lift hx)

theorem continuousOn_coords (i : Fin 3) : ContinuousOn (coords i) (project ⁻¹' patch i) := by
  intro x hx
  have h := (continuousAt_lift (show project x ∈ patch i from hx)).comp
    continuous_project.continuousAt
  have hj (j : Fin 3) : ContinuousAt (fun y => lift i (project y) j) x :=
    (continuous_apply j).continuousAt.comp h
  apply ContinuousAt.continuousWithinAt
  rw [continuousAt_pi]
  intro j
  by_cases hi : i = 2
  · subst i
    fin_cases j <;> simp [coords] <;> exact hj _
  · fin_cases j
    · simp [coords, hi]
      exact continuous_π.continuousAt
    · simp [coords, hi]
      exact hj 2

/-- Each of the three explicit patches is biholomorphic to the full
two-dimensional coordinate space. -/
@[expose] def chart (i : Fin 3) : OpenPartialHomeomorph X E where
  toFun := coords i
  invFun := param i
  source := project ⁻¹' patch i
  target := univ
  map_source' _ _ := trivial
  map_target' w _ := param_mem i w
  left_inv' _ hx := param_coords hx
  right_inv' w _ := coords_param i w
  open_source := (open_patch i).preimage continuous_project
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_coords i
  continuousOn_invFun := (continuous_param i).continuousOn

theorem chart_source (i : Fin 3) : (chart i).source = project ⁻¹' patch i := rfl

theorem chart_apply (i : Fin 3) (x : X) : chart i x = coords i x := rfl

theorem chart_symm (i : Fin 3) : ⇑(chart i).symm = param i := rfl

/-- Holomorphic normalized representatives on every chart overlap. -/
theorem contDiffOn_change_lift (i j : Fin 3) :
    ContDiffOn ℂ ω (fun w => lift j (project (param i w)))
      {w | project (param i w) ∈ patch j} := by
  have he (w : E) : lift j (project (param i w)) = (vector i w j)⁻¹ • vector i w :=
    lift_mk j _ _
  simp only [he]
  have hv : ContDiff ℂ ω (fun w => vector i w j) :=
    (contDiff_apply ℂ _ j).comp (contDiff_vector i)
  refine (hv.contDiffOn.inv ?_).smul (contDiff_vector i).contDiffOn
  exact fun w hw => (mk_mem_patch_iff j _ (vector_ne i w)).mp hw

theorem contDiffOn_transition (i j : Fin 3) :
    ContDiffOn ℂ ω (fun w => chart j (param i w)) {w | project (param i w) ∈ patch j} := by
  have h := contDiffOn_pi.mp (contDiffOn_change_lift i j)
  rw [contDiffOn_pi]
  intro k
  by_cases hj : j = 2
  · subst j
    fin_cases k <;> simp [chart_apply, coords] <;> exact h _
  · fin_cases k
    · simp [chart_apply, coords, hj, π_param]
      exact (contDiff_base i).contDiffOn
    · simp [chart_apply, coords, hj]
      exact h 2

instance instChartedSpace : ChartedSpace E X where
  atlas := range chart
  chartAt x := chart (cover (project x)).choose
  mem_chart_source x := (cover (project x)).choose_spec
  chart_mem_atlas x := ⟨(cover (project x)).choose, rfl⟩

instance instIsManifold : IsManifold 𝓘(ℂ, E) ω X := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact (contDiffOn_transition i j).mono fun _ hw => hw.1.2

theorem chart_mem (i : Fin 3) : chart i ∈ maximalAtlas 𝓘(ℂ, E) ω X :=
  subset_maximalAtlas (show chart i ∈ atlas E X from ⟨i, rfl⟩)

theorem contMDiff_param (i : Fin 3) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (param i) :=
  fun _ => contMDiffAt_symm_of_mem_maximalAtlas (chart_mem i) (Set.mem_univ _)

theorem contMDiff_π : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π := by
  intro x
  obtain ⟨i, hi⟩ := cover (project x)
  have hc := contMDiffAt_of_mem_maximalAtlas (chart_mem i) hi
  apply ((contDiff_base i).contDiffAt.contMDiffAt.comp x hc).congr_of_eventuallyEq
  exact eventuallyEq_of_mem ((chart i).open_source.mem_nhds hi)
    (fun _ h => (base_coords h).symm)

theorem contMDiffOn_lift_project (i : Fin 3) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Vec 3) ω
      (fun x => lift i (project x)) (project ⁻¹' patch i) := by
  intro x hx
  have hc := contMDiffAt_of_mem_maximalAtlas (chart_mem i) hx
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contDiff_vector i).contDiffAt.contMDiffAt.comp x hc).congr_of_eventuallyEq
  exact eventuallyEq_of_mem ((chart i).open_source.mem_nhds hx)
    (fun _ h => (vector_coords h).symm)

/-- Every analytic disc inside a projective patch has an ordinary
holomorphic homogeneous lift, with no assumption on its base map. -/
theorem differentiableOn_lift_disc (i : Fin 3) {U : Set ℂ} {f : ℂ → X}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω f U)
    (hm : MapsTo f U (project ⁻¹' patch i)) :
    DifferentiableOn ℂ (fun z => lift i (project (f z))) U :=
  (contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_lift_project i).comp hf hm)).differentiableOn
    (by simp)

end UniformSkoda.Examples.Conic
