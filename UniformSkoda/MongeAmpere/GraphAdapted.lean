module

public import UniformSkoda.MongeAmpere.GraphChart
public import UniformSkoda.MongeAmpere.Atlas
public import UniformSkoda.Paper.Parametrization
import UniformSkoda.Reduction.Polynomial

/-!
# Projective coordinates for the analytic graph atlas

On the fibre the base parameter is constant. To pass from the direct
affine coordinates of the family to a homogeneous lift, replace its
base entry by one. For the inverse, put the base value back before
applying the ambient inverse and dropping the dependent coordinate.
-/

public section
noncomputable section

open Set Filter Topology TopologicalSpace
open UniformSkoda.MongeAmpere UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.GraphChart

variable {U : Opens ℂ} {d n : ℕ} {S : Set (bundle U d)} {s : ℂ}
  {D : GraphChart (bundle U d) S parameter n s}
  {X : Type*} [TopologicalSpace X] {ι : X → S} {e : OpenPartialHomeomorph X (Space n)}

private theorem analytic_replace (i : Fin d) (c : ℂ) (v : Vec d) :
    AnalyticAt ℂ (fun u : Vec d => Function.update u i c) v := by
  apply AnalyticAt.pi (f := fun j (u : Vec d) => Function.update u i c j)
  intro j
  by_cases hj : j = i
  · simp only [hj, Function.update_self]
    exact analyticAt_const
  · simp only [Function.update_of_ne hj]
    exact ComplexPoint.analyticAt_proj j v

theorem Represents.adapted (ha : D.Represents ι e) {j : X → Point d}
    (hj : ∀ x, point (ι x).val = j x) : Adapted j e := by
  intro z hz
  let L := independent D.dim
  let σ := D.σ ∘ L
  let a := fun v => (D.f v).val.val
  have hU (w) (hw : w ∈ e.target) : L w ∈ D.U := by rwa [ha.1] at hw
  have hs : AnalyticAt ℂ σ z := (D.analyticAt_graph (hU z hz)).comp (L.analyticAt _)
  have he (w) (hw : w ∈ e.target) : a (σ w) = (s, j (e.symm w)) := by
    refine Prod.ext (D.base _ (hU w hw)) ?_
    exact (congrArg (fun y : S => point y.val) (ha.2 w hw)).symm.trans (hj _)
  have hf : Paper.ProjectiveParam a (σ z) :=
    (Paper.projectiveParam_iff D.f _).mpr (D.param _ (D.maps (hU z hz))).1
  obtain ⟨hfa, i, hi, hd, g, hg, hgi⟩ := hf
  have hi' : j (e.symm z) ∈ patch i := by rw [he z hz] at hi; exact hi
  let v := lift i ∘ j ∘ e.symm
  let b := fun u : Vec d => Function.update u i s
  have hb (w) (hw : w ∈ e.target) : Paper.directAffine i (a (σ w)) = b (v w) := by
    rw [he w hw]
    rfl
  let r := L.symm ∘ independentProjection ∘ g ∘ b
  refine ⟨i, hi', ?_, r, ?_, ?_⟩
  · have hd' : AnalyticAt ℂ (Paper.directAffine i ∘ a ∘ σ) z := hd.comp hs
    have hc : ContinuousAt (a ∘ σ) z :=
      hfa.comp hs.continuousAt
    refine ((analytic_replace i 1 _).comp hd').congr ?_
    filter_upwards [e.open_target.eventually_mem hz, hc.snd.eventually
      ((open_patch i).eventually_mem hi)] with w hw hw'
    change Function.update (Paper.directAffine i (a (σ w))) i 1 = lift i (j (e.symm w))
    change (a (σ w)).2 ∈ patch i at hw'
    rw [Paper.directAffine, Function.update_idem, ← lift_self hw', Function.update_eq_self, he w hw]
  · have hgb : AnalyticAt ℂ (g ∘ b) (v z) :=
      hg.comp_of_eq (analytic_replace i s (v z)) (hb z hz).symm
    exact (L.symm.analyticAt _).comp (((independentProjectionCLM D.p D.q).analyticAt _).comp hgb)
  · filter_upwards [e.open_target.eventually_mem hz, hs.continuousAt.eventually hgi] with w hw hw'
    change L.symm (independentProjection (g (b (v w)))) = w
    rw [← hb w hw, hw']
    exact (congrArg L.symm (D.proj _ (hU w hw))).trans (L.symm_apply_apply w)

end UniformSkoda.GraphChart
