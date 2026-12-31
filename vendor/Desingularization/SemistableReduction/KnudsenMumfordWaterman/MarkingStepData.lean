-- Adapted to Lean and Mathlib 4.37.1. Module header and imports adjusted.
-- Provenance and upstream digest in vendor-licenses/kmw.
module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RefinedPointSet

@[expose] public section

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem existsMarkingStepData_of_existsCompatibleNumbering (hExistsUniqueCoordinates : ExistsUniqueCoordinates) (h32 : ExistsCompatibleNumbering) : ExistsMarkingStepData := by
  intro n r X s M hX hs hsimp hM
  have hk : ∀ i (ρ : Finset (RatVec (r i))), ∃ k : ℕ, Marks M i ρ →
      1 ≤ k ∧ X.l i (markedPointOf M i ρ) = s.c * k := by
    intro i ρ
    by_cases hm : Marks M i ρ
    · have hmem : markedPointOf M i ρ ∈ M i := by
        have hm' : (M i ∩ halfOpenBox ρ).Nonempty := hm
        unfold markedPointOf
        rw [dite_eq_left hm']
        exact hm'.some_mem.1
      obtain ⟨k, hk1, hk2⟩ :=
        ConeRefinement.exists_heightForm_eq_level_mul_of_mem_marking (D := SubdivisionStepData.mk X s M 1 0 (fun _ _ => 0) (fun _ => ∅)) hs hM hmem
      exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
    · exact ⟨1, fun h => absurd h hm⟩
  choose kk hkk using hk
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℕ, ∀ i,
      F i = ∏ ρ ∈ (s.A i).powerset.filter (fun ρ => Marks M i ρ), kk i ρ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = ∏ i, F i := ⟨_, rfl⟩
  have hepos : 1 ≤ e := by
    have : 0 < e := by
      rw [he]
      refine Finset.prod_pos fun i _ => ?_
      rw [hF i]
      exact Finset.prod_pos fun ρ hρ =>
        Nat.lt_of_lt_of_le Nat.zero_lt_one (hkk i ρ (Finset.mem_filter.1 hρ).2).1
    omega
  have hdvd : ∀ i ρ, ρ ⊆ s.A i → Marks M i ρ → kk i ρ ∣ e := by
    intro i ρ hρ hm
    have h0 : F i ∣ e := he ▸ Finset.dvd_prod_of_mem F (Finset.mem_univ i)
    rw [hF i] at h0
    exact (Finset.dvd_prod_of_mem (fun ρ => kk i ρ)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hρ, hm⟩)).trans h0
  obtain ⟨N, ν, h1, h2, h3⟩ := h32 n r X s hX hs
  have hfin : ∀ i, (ConeRefinement.refinedPointSet (SubdivisionStepData.mk X s M e N ν (fun _ => ∅)) i).Finite :=
    fun i => ConeRefinement.refinedPointSet_finite hExistsUniqueCoordinates hs hsimp hM i
  refine ⟨e, N, ν, fun i => (hfin i).toFinset, ?_⟩
  exact {
    good := hX
    st := hs
    simp := hsimp
    mark := hM
    epos := hepos
    ediv := fun i ρ hρ hm => by
      obtain ⟨t, ht⟩ := hdvd i ρ hρ.1 hm
      refine ⟨t, ?_⟩
      show (e : ℚ) * s.c = t * X.l i (markedPointOf M i ρ)
      rw [(hkk i ρ hm).2, ht]
      push_cast
      ring
    nuBetweenOneAndN := h1
    injOnA := h2
    compatibleTransition := h3
    pts := fun i p => by
      rw [Set.Finite.mem_toFinset]
      exact Iff.rfl }

end Desingularization.SemistableReduction.RationalConeComplexes
