module

public import UniformSkoda.Examples.Conic
public import UniformSkoda.Forms.LinearPole

/-!
# Moving a logarithmic pole through a prescribed point

A coordinate hyperplane in the given embedding may miss the compact
region used to define the probability. We therefore allow a linear
combination of the three sections. A line through a prescribed point
can be chosen to miss at least one of the points at infinity. Its
squared norm has a positive maximum on the conic. Dividing by this
maximum gives the required normalization for every small parameter.
-/

public section
noncomputable section

open Set Filter
open scoped Topology ENNReal
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

export UniformSkoda.Reduction.Projective (linearWeight linearWeight_mk continuous_linearWeight
  exists_linear_pole)

/-- Every point lies on a linear section avoiding one of the two
points at infinity, even when the prescribed point itself is at infinity. -/
theorem separating_section (P : Point 3) (t : ℂ) :
    ∃ L : Vec 3 →L[ℂ] ℂ, L P.rep = 0 ∧ ∃ Q ∈ fibre t, 0 < linearWeight L Q := by
  obtain ⟨i, hi⟩ := cover P
  have hn : P.rep i ≠ 0 := hi
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ 2 := by
    by_cases h : i = 0
    · exact ⟨1, h.symm ▸ (by decide : (1 : Fin 3) ≠ 0), by decide⟩
    · exact ⟨0, Ne.symm h, by decide⟩
  let L : Vec 3 →L[ℂ] ℂ := P.rep i • ContinuousLinearMap.proj j -
    P.rep j • ContinuousLinearMap.proj i
  let v : Vec 3 := Pi.single j 1
  have hv : v ≠ 0 := by
    intro he
    have he' : v j = 1 := Pi.single_eq_same _ _
    simp [he] at he'
  have hLv : L v ≠ 0 := by simp [L, v, Pi.single_eq_of_ne hj.symm, hn]
  refine ⟨L, ?_, Projectivization.mk ℂ v hv, (mk_mem_fibre t v hv).mpr ?_, ?_⟩
  · simp [L, mul_comm]
  · have hj0 : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    rcases hj0 with rfl | rfl <;> simp [v]
  · rw [linearWeight_mk]
    exact div_pos (pow_pos (norm_pos_iff.mpr hLv) 2) (sectionMass_pos hv)

/-- The pole may be placed at any requested point of the actual fibre. -/
theorem exists_pole_at {t : ℂ} (ht : 0 < logLength t) (x : X) :
    ∃ u, S.Normalized t u ∧ u x = ⊥ := by
  obtain ⟨L, hL, hp⟩ := separating_section (project x) t
  obtain ⟨u, hu, he⟩ := exists_linear_pole L (fibre_compact t) ht hp
  exact ⟨u ∘ project, normalized_project hu, he _ hL⟩

end UniformSkoda.Examples.Conic
