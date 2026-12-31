module

public import UniformSkoda.Modification.Barycentre
public import UniformSkoda.Comparison.Barycentre

/-!
# Descent to the original central period box

Lift by the principal logarithms of the independent coordinates. Their
real parts are controlled by the annulus and their imaginary parts by
one period. The original product equation fixes the remaining coordinate.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace X] [ChartedSpace E X]
  {I : Type*} {n : ℕ}

  {S : Snc.Family E X I (n+1)} {G : S.AmbientMetric}

open Metric

open Ground

namespace Window

variable (A : Window S)

abbrev chart := A.P.toChart A.V A.maps

theorem logarithm {t : ℂ} (ht : t ≠ 0) {x : X} (hx : A.Near t x) :
    ∃ z ∈ logBox A.chart.p A.chart.q,
      A.chart.lift t (shift A.chart.q (Comparison.centre A.chart.p (A.chart.length t)) + z) = x := by
  obtain ⟨hm,hx,hw,hb⟩ := hx
  have h : S.π x = t := hm
  have he : ∏ j, (A.P.map.symm x).1 j = t / A.P.a :=
    (eq_div_iff A.P.a_ne).mpr ((mul_comm _ _).trans ((A.equation hx).symm.trans h))
  obtain ⟨z,hz,hi⟩ := exists_logParam (div_ne_zero ht A.P.a_ne) he
  let r := Comparison.centre A.P.p (logLength (t / A.P.a))
  refine ⟨z - shift A.P.q r,?_,?_⟩
  · change z - shift A.P.q r ∈ logBox A.P.p A.P.q
    refine ⟨fun j => ?_,?_⟩
    · have hd : logLength (A.z (some j) x) = (z.1 j).re := by
        rw [Window.z,← hz,logLength,norm_logParam (div_ne_zero ht A.P.a_ne),
          Real.log_exp,neg_neg]
        rfl
      have hj := hb (some j)
      rw [hd] at hj
      change |((z - shift A.P.q r).1 j).re| ≤ 1 ∧ |((z - shift A.P.q r).1 j).im| ≤ Real.pi
      simp only [shift,Prod.fst_sub,Pi.sub_apply,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im,sub_zero]
      exact ⟨hj,hi j⟩
    rw [← hz] at hw
    simp only [shift,Prod.snd_sub,sub_zero]
    exact hw
  change A.P.map (logParam (t / A.P.a) (shift A.P.q r + (z - shift A.P.q r))) = x
  rw [add_sub_cancel,hz,A.P.map.right_inv (A.parameter hx).2]

end Window

/-- The starting point for the actual central L¹ estimate, uniformly
in all normalized singular potentials on the original fibres. -/
theorem high_in_central_box (hg : G.HasPotentials) {c : Chart X} (hc : c ∈ S.model.atlas) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ z ∈ logBox c.p c.q, ((-H : ℝ) : EReal) ≤
        u (c.lift t (shift c.q (Comparison.centre c.p (c.length t)) + z)) := by
  obtain ⟨P,V,hv,hm,rfl⟩ := hc
  let A : Window S := ⟨P,V,hv,hm⟩
  obtain ⟨H,hH,h⟩ := A.high hg
  refine ⟨H,hH,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t hs ht
  intro u hu
  obtain ⟨x,hx,hhigh⟩ := hs u hu
  obtain ⟨z,hz,he⟩ := A.logarithm ht hx
  exact ⟨z,hz,he.symm ▸ hhigh⟩

end UniformSkoda.Toroidal
