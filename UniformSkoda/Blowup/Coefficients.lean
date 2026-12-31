module

public import UniformSkoda.Blowup.Cover

/-!
# Changing rows in a fixed affine chart

The cutoff multiplies the coefficients after holomorphic division. The
chosen row uses the identity matrix, so the affine coordinates can be
read off before restriction to the embedded blowup.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Blowup

open Manifold IsManifold TopologicalSpace Toroidal Reduction UniformSkoda.TestFunction Principal
open scoped Manifold ContDiff

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : AnalyticManifold.{u} ℂ E} {J : AnalyticManifold.IdealSheaf X}
    {π : AnalyticMap Y X} {x : X} {y : Y} {n c : ℕ}
    {ψ : E ≃L[ℂ] (Fin n → ℂ)}

universe v
variable {B : Type v} (S : B → System J π) {b : B}

abbrev Index := Σ a, Option (S a).I

@[expose] def raw (z : Y) (k : Index S) : ℂ :=
  (S k.1).cutoff.ρ (π z) * (S k.1).g k.2 (π z)

/-- The coefficients of a weighted row on the base. -/
theorem coefficients (hy : y ∈ (S b).region) (k : Index S) :
    ∃ u : Option (S b).I → E → ℂ,
      (∀ᶠ p in 𝓝 ((S b).e (π y)), ∀ i, ContDiffAt ℝ ∞ (u i) p) ∧
      (∀ᶠ z in 𝓝 y, raw S z k = (S b).pivot z *
        ∑ i, u i ((S b).e (π z)) * direction ((S b).ratio z) i) ∧
      (∀ j, k = ⟨b,j⟩ → ∀ v : (S b).Vertical,
        ∑ i, u i ((S b).e (π y)) * direction v i =
          (S b).cutoff.ρ (π y) * direction v j) := by
  let e := (S b).e
  have hx : π y ∈ e.source := (S b).mem hy
  have ht := e.open_target.eventually_mem (e.map_source hx)
  have hc (a : B) (p : E) (hp : p ∈ e.target) :
      ContDiffAt ℝ ∞ ((S a).cutoff.ρ ∘ e.symm) p :=
    (S a).cutoff.smooth e.symm p
      (contMDiffAt_symm_of_mem_maximalAtlas (S b).chart hp)
  rcases k with ⟨a,l⟩
  by_cases ha : a = b
  · subst a
    refine ⟨fun i => if i = l then (S b).cutoff.ρ ∘ e.symm else fun _ => 0,
      ?_,?_,?_⟩
    · filter_upwards [ht] with p hp
      intro i
      split
      · exact hc b p hp
      exact contDiffAt_const
    · filter_upwards [(S b).isOpen.eventually_mem hy] with z hz
      rw [Finset.sum_eq_single l]
      · simp only [ite_true,Function.comp_apply,raw,System.pivot]
        rw [show e.symm ((S b).e (π z)) = π z from e.left_inv ((S b).mem hz),
          (S b).equation z hz l,mul_left_comm]
      · intro i _ hi
        simp [hi]
      simp
    rintro j he v
    have hj : l = j := by simpa using he
    subst j
    rw [Finset.sum_eq_single l]
    · simp only [ite_true,Function.comp_apply]
      rw [show e.symm ((S b).e (π y)) = π y from e.left_inv hx]
    · intro i _ hi
      simp [hi]
    simp
  have hn (j : Option (S b).I) : (⟨a,l⟩ : Index S) ≠ ⟨b,j⟩ :=
    fun h => ha (congrArg Sigma.fst h)
  by_cases hm : π y ∈ (S a).U
  · obtain ⟨v,hv,he⟩ := (S b).pull_coord hy ((S a).spans _ hm) l
    have hh (i) : AnalyticAt ℂ (v i ∘ e.symm) (e (π y)) :=
      (contMDiffAt_iff_contDiffAt.mp ((hv i).comp_of_eq
        (contMDiffAt_symm_of_mem_maximalAtlas (S b).chart (e.map_source hx))
        (e.left_inv hx))).analyticAt
    refine ⟨fun i p => (S a).cutoff.ρ (e.symm p) * v i (e.symm p),?_,?_,
      fun j h => (hn j h).elim⟩
    · filter_upwards [ht,eventually_all.mpr (fun i => (hh i).eventually_analyticAt)]
        with p hp hu
      exact fun i => (hc a p hp).mul
        ((show ContDiffAt ℂ ∞ _ p from (hu i).contDiffAt).restrict_scalars ℝ)
    filter_upwards [(S b).isOpen.eventually_mem hy,he] with z hz hz'
    simp only [raw,show e.symm ((S b).e (π z)) = π z from
      e.left_inv ((S b).mem hz),hz',mul_assoc,← Finset.mul_sum]
    rw [mul_left_comm]
  refine ⟨fun _ _ => 0,Eventually.of_forall (fun _ _ => contDiffAt_const),
      ?_,fun j h => (hn j h).elim⟩
  filter_upwards [π.contMDiff.continuous.continuousAt.eventually ((S a).cutoff.off _ hm)]
    with z hz
  simp [raw,hz]

end UniformSkoda.Blowup
