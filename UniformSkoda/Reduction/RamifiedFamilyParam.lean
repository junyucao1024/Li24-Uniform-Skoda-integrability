module

public import UniformSkoda.Reduction.RamifiedFamilyBranch
public import UniformSkoda.Paper.Parametrization

/-!
# Changing the base of a projective parametrization

Off zero, the power map and any local branch of its inverse preserve
holomorphic projective parametrizations with a holomorphic left inverse.
The claim is local and does not require choosing a branch on the
punctured disc.
-/

public section
noncomputable section

open Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {p q d : ℕ} {f : Ambient p q → ℂ × Point d} {w : Ambient p q}

private def replaceBase (i : Fin d) (φ : ℂ → ℂ) (z : Vec d) : Vec d :=
  Function.update z i (φ (z i))

private theorem analyticAt_replaceBase (i : Fin d) {φ : ℂ → ℂ} (z : Vec d)
    (h : AnalyticAt ℂ φ (z i)) : AnalyticAt ℂ (replaceBase i φ) z := by
  apply AnalyticAt.pi (f := fun j y => replaceBase i φ y j)
  intro j
  by_cases hj : j = i
  · simp only [replaceBase, hj, Function.update_self]
    exact h.comp_of_eq (ComplexPoint.analyticAt_proj i z) rfl
  · simp only [replaceBase, Function.update_of_ne hj]
    exact ComplexPoint.analyticAt_proj j z

private theorem replaceBase_affine (i : Fin d) (φ : ℂ → ℂ) (x : ℂ × Point d) :
    replaceBase i φ (directAffine i x) = directAffine i (φ x.1, x.2) := by
  simp only [replaceBase, directAffine, Function.update_self, Function.update_idem]

/-- A holomorphic reparametrization of the base with a local holomorphic
left inverse preserves the full rank condition on the ambient chart. -/
theorem ProjectiveParam.change_base (h : ProjectiveParam f w) {φ ψ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ (f w).1) (hψ : AnalyticAt ℂ ψ (φ (f w).1))
    (hi : ∀ᶠ t in 𝓝 (f w).1, ψ (φ t) = t) :
    ProjectiveParam (fun z => (φ (f z).1, (f z).2)) w := by
  obtain ⟨hc, i, hpatch, ha, g, hg, hgf⟩ := h
  have hφ' : AnalyticAt ℂ (replaceBase i φ) (directAffine i (f w)) :=
    analyticAt_replaceBase i _ (by simpa only [directAffine, Function.update_self] using hφ)
  have hψ' : AnalyticAt ℂ (replaceBase i ψ) (directAffine i (φ (f w).1, (f w).2)) :=
    analyticAt_replaceBase i _ (by simpa only [directAffine, Function.update_self] using hψ)
  have hc' : ContinuousAt (fun z => φ (f z).1) w :=
    hφ.continuousAt.comp (f := fun z => (f z).1) hc.fst
  refine ⟨hc'.prodMk hc.snd,
    i, hpatch, ?_, g ∘ replaceBase i ψ, ?_, ?_⟩
  · apply (hφ'.comp_of_eq ha rfl).congr
    exact Eventually.of_forall fun z => replaceBase_affine i φ (f z)
  · apply hg.comp_of_eq hψ'
    rw [replaceBase_affine, hi.self_of_nhds]
  · filter_upwards [hc.fst.eventually hi, hgf] with z hz hz'
    simp only [Function.comp_apply, replaceBase_affine, hz, Prod.mk.eta]
    exact hz'

/-- Away from zero the power map preserves and detects the analytic
parametrizations. In the reverse direction only continuity of the chosen
root is needed to select the correct local branch. -/
theorem projectiveParam_power_iff {N : ℕ} (hN : 0 < N) (hn : (f w).1 ≠ 0)
    (hc : ContinuousAt (fun z => (f z).1) w) :
    ProjectiveParam (fun z => ((f z).1 ^ N, (f z).2)) w ↔ ProjectiveParam f w := by
  obtain ⟨e, he, heq, he'⟩ := exists_power_branch hN hn
  let φ : ℂ → ℂ := fun t => t ^ N
  have ha (z : ℂ) : AnalyticAt ℂ φ z := analyticAt_id.fun_pow _
  have he1 : ∀ᶠ t in 𝓝 (f w).1, e.symm (φ t) = t := by
    filter_upwards [e.open_source.eventually_mem he] with t ht
    exact (congrArg e.symm (congrFun heq t).symm).trans (e.left_inv ht)
  have he2 : ∀ᶠ t in 𝓝 (φ (f w).1), φ (e.symm t) = t := by
    have ht : φ (f w).1 ∈ e.target := by
      rw [show φ = (e : ℂ → ℂ) from heq.symm]
      exact e.map_source he
    filter_upwards [e.open_target.eventually_mem ht] with t ht'
    exact (congrFun heq _).symm.trans (e.right_inv ht')
  constructor
  · intro h
    apply (h.change_base he' (ha _) he2).congr
    filter_upwards [hc.eventually he1] with z hz
    exact Prod.ext hz rfl
  · intro h
    exact h.change_base (ha _) he' he1

end UniformSkoda.Paper
