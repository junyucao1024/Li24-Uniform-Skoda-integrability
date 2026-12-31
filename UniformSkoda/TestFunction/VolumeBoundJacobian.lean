module

public import UniformSkoda.TestFunction.VolumeBoundSwap
public import UniformSkoda.TestFunction.GraphTrace

/-!
# Uniform control of the graph differential

The columns of the graph Jacobian in divisorial directions are
normalized differences of Euler fields. Their only possible large
entry is a quotient of branch coordinates. On a smallest-coordinate
piece the quotient has modulus at most one. Transverse columns are
unchanged.
-/

public section
noncomputable section

open Set Metric

namespace UniformSkoda.TestFunction

variable {p q : ℕ}

theorem transverse_mem_tangent (a : ℂ) (x : Ambient p q) (v : Fin q → ℂ) :
    ((0, v) : Ambient p q) ∈ tangent a x := by
  let L := ContinuousLinearMap.fst ℂ (Option (Fin p) → ℂ) (Fin q → ℂ)
  let F := fun u : Option (Fin p) → ℂ => a * ∏ i, u i
  have hd : DifferentiableAt ℂ F (L x) := by unfold F; fun_prop
  change fderiv ℂ (F ∘ L) x (0, v) = 0
  rw [fderiv_comp x hd L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
  exact map_zero _

end UniformSkoda.TestFunction

namespace UniformSkoda.Snc.Family.Polydisc

open UniformSkoda.TestFunction

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc)

theorem graphProjection_pairVector (x : Ambient P.p P.q) (i : Fin P.p) :
    P.graphProjection (pairVector x (some i) none) =
      x.1 (some i) • Pi.single (independentIndex P.graphDim (.inl i)) 1 := by
  change flatten P.graphDim (independentProjection _) = _
  funext j
  obtain ⟨j, rfl⟩ := (independentIndex P.graphDim).surjective j
  cases j with
  | inl k =>
    rw [flatten_inl]
    simp [independentProjection, pairVector, euler, Pi.single_apply]
    split <;> simp_all
  | inr k =>
    rw [flatten_inr]
    simp [independentProjection, pairVector, euler]

theorem graphProjection_transverse (i : Fin P.q) :
    P.graphProjection (0, Pi.single i 1) =
      Pi.single (independentIndex P.graphDim (.inr i)) 1 := by
  change flatten P.graphDim (independentProjection _) = _
  funext j
  obtain ⟨j, rfl⟩ := (independentIndex P.graphDim).surjective j
  cases j with
  | inl k =>
    rw [flatten_inl]
    simp [independentProjection]
  | inr k =>
    rw [flatten_inr]
    simp [independentProjection, Pi.single_apply]

variable {t : ℂ} {z : Fin (d - 1) → ℂ}

/-- The graph differential is right inverse to projection on the tangent space. -/
theorem fderiv_graph_graphProjection (ht : t ≠ 0) (hz : z ∈ P.graphDomain t)
    {v : Ambient P.p P.q} (hv : v ∈ tangent P.a (P.graph t z)) :
    fderiv ℂ (P.graph t) z (P.graphProjection v) = v := by
  have he : productMap P.a (P.graph t z) = t := productMap_graph P.a_ne t hz.1
  have hd := (analyticAt_cartesianFibre (t / P.a) hz.1).differentiableAt
  let e := flatten P.graphDim
  change fderiv ℂ (cartesianFibre (t / P.a) ∘ e.symm) z (e (independentProjection v)) = v
  rw [fderiv_comp z hd e.symm.differentiableAt, e.symm.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℂ (cartesianFibre (t / P.a)) (e.symm z) (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  exact fderiv_graph_projection he ht hv

/-- The divisorial column equals the pair vector divided by the
corresponding independent coordinate. This form also records its sign. -/
theorem fderiv_graph_divisorial (ht : t ≠ 0) (hz : z ∈ P.graphDomain t) (i : Fin P.p) :
    (P.graph t z).1 (some i) •
      fderiv ℂ (P.graph t) z (Pi.single (independentIndex P.graphDim (.inl i)) 1) =
        pairVector (P.graph t z) (some i) none := by
  have h := P.fderiv_graph_graphProjection ht hz
    (pairVector_mem P.a (P.graph t z) (some i) none)
  rwa [P.graphProjection_pairVector, map_smul] at h

theorem fderiv_graph_transverse (ht : t ≠ 0) (hz : z ∈ P.graphDomain t) (i : Fin P.q) :
    fderiv ℂ (P.graph t) z (Pi.single (independentIndex P.graphDim (.inr i)) 1) =
      (0, Pi.single i 1) := by
  rw [← P.graphProjection_transverse]
  exact P.fderiv_graph_graphProjection ht hz (transverse_mem_tangent _ _ _)

/-- The constant one works for every column and every smallest-coordinate piece. -/
theorem norm_fderiv_graph_single_le (ht : t ≠ 0) (hz : z ∈ P.graphDomain t)
    (hmin : ∀ j, ‖(P.graph t z).1 none‖ ≤ ‖(P.graph t z).1 (some j)‖)
    (i : Fin (d - 1)) : ‖fderiv ℂ (P.graph t) z (Pi.single i 1)‖ ≤ 1 := by
  obtain ⟨i, rfl⟩ := (independentIndex P.graphDim).surjective i
  cases i with
  | inl j =>
    have hp : 0 < ‖(P.graph t z).1 (some j)‖ := norm_pos_iff.mpr (hz.1 j)
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_one, ← norm_smul, P.fderiv_graph_divisorial ht hz]
    exact (norm_pairVector_le _ _ _).trans (max_le le_rfl (hmin j))
  | inr j =>
    rw [P.fderiv_graph_transverse ht hz, Prod.norm_def]
    simp [Pi.norm_single]

end UniformSkoda.Snc.Family.Polydisc
