module

public import UniformSkoda.Modification.Prepare
public import UniformSkoda.Integration.Kahler
public import UniformSkoda.Snc.Strata

/-!
# The initial potential on an adapted polydisc

The hypothesis on the original metric tests full framed polydiscs. We
restrict each frame to the interior of such a polydisc and use the
coordinate change rule for the Hermitian forms. No extension of a
potential beyond its given frame is required.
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

structure Window (S : Snc.Family E X I (n+1)) where
  P : S.Polydisc
  V : Snc.Frame X
  frame : V ∈ S.frames
  maps : MapsTo P.map (closedBall 0 1) V.domain

namespace Window

variable (A B : Window S) (hg : G.HasPotentials)

@[expose] def frameOn : Snc.Frame X where
  domain := A.P.map '' ball 0 1
  isOpen := A.P.map.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans A.P.source)
  pot := A.V.pot
  continuous := A.V.continuous.mono (image_subset_iff.mpr
    (A.maps.mono_left ball_subset_closedBall))

theorem parameter {x : X} (hx : x ∈ A.frameOn.domain) :
    A.P.map.symm x ∈ ball 0 1 ∧ x ∈ A.P.map.target := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hs := A.P.source (ball_subset_closedBall hz)
  exact ⟨by rwa [A.P.map.left_inv hs],A.P.map.map_source hs⟩

theorem inverse {x : X} (hx : x ∈ A.frameOn.domain) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Ambient A.P.p A.P.q) ω A.P.map.symm x := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact A.P.inverse z (ball_subset_closedBall hz)

include hg in
theorem strict {x : X} (hx : x ∈ A.frameOn.domain) : Strict E A.V.pot x := by
  obtain ⟨hz,ht⟩ := A.parameter hx
  obtain ⟨hs,hp⟩ := hg A.P A.V A.frame A.maps
  have hc := ball_subset_closedBall hz
  intro H _ _ f w hw hf
  refine strict_of_parameters (A.inverse hx) (A.P.analytic _ hc)
    (A.P.map.eventually_right_inverse ht) (p := A.V.pot ∘ A.P.map) ?_
    (hs.contDiffAt (isOpen_ball.mem_nhds hz)) ?_ hw hf
  · filter_upwards [A.P.map.eventually_right_inverse ht] with y hy
    exact congrArg A.V.pot hy.symm
  intro v hv
  rw [hp _ hz]
  exact mul_pos (by norm_num) ((G.hermitian A.P hc).pos hv)

include hg in
theorem test {x : X} (hx : x ∈ A.frameOn.domain)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : H → X} {z : H} (he : f z = x)
    (hf : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,E) ω f z) (v : H) :
    levi (A.V.pot ∘ f) z v =
      4 * G.lengthSq A.P (A.P.map.symm x) (fderiv ℂ (A.P.map.symm ∘ f) z v) := by
  subst x
  obtain ⟨hz,ht⟩ := A.parameter hx
  obtain ⟨hs,hp⟩ := hg A.P A.V A.frame A.maps
  have ha := contMDiffAt_iff_contDiffAt.mp ((A.inverse hx).comp z hf)
  have ho : A.V.pot ∘ f =ᶠ[𝓝 z] (A.V.pot ∘ A.P.map) ∘ (A.P.map.symm ∘ f) := by
    filter_upwards [hf.continuousAt.eventually (A.P.map.eventually_right_inverse ht)] with y hy
    exact congrArg A.V.pot hy.symm
  exact (levi_congr ho v).trans ((levi_comp (f := A.P.map.symm ∘ f)
    ((hs.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))
    (ha.of_le (by simp)) v).trans (hp _ hz _))

include hg in
theorem agree {x : X} (hx : x ∈ A.frameOn.domain) (hy : x ∈ B.frameOn.domain) :
    Agree E A.V.pot B.V.pot x := by
  intro H _ _ f z he hf v
  subst x
  obtain ⟨hz,ht⟩ := A.parameter hx
  obtain ⟨hw,hu⟩ := B.parameter hy
  have ha := (contMDiffAt_iff_contDiffAt.mp ((A.inverse hx).comp z hf)).analyticAt.differentiableAt
  have hb := (contMDiffAt_iff_contDiffAt.mp ((B.inverse hy).comp_of_eq
    (A.P.analytic _ (ball_subset_closedBall hz)) (A.P.map.right_inv ht))).analyticAt.differentiableAt
  have he : B.P.map.symm ∘ f =ᶠ[𝓝 z] (B.P.map.symm ∘ A.P.map) ∘ (A.P.map.symm ∘ f) := by
    filter_upwards [hf.continuousAt.eventually (A.P.map.eventually_right_inverse ht)] with y hy
    exact congrArg B.P.map.symm hy.symm
  rw [A.test hg hx rfl hf,B.test hg hy rfl hf,he.fderiv_eq,
    fderiv_comp z hb ha]
  exact congrArg (4 * ·) (G.change A.P B.P hz hw
    ((B.P.map.right_inv hu).trans (A.P.map.right_inv ht).symm) _).symm

end Window

variable (S G)

@[expose] def start (hg : G.HasPotentials) : Background E X where
  frames := range (Window.frameOn (S := S))
  strict := by
    rintro _ ⟨A,rfl⟩ _ hx
    exact A.strict hg hx
  agree := by
    rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ _ hx
    exact A.agree B hg hx.1 hx.2

@[expose] def initial (hg : G.HasPotentials) : Ground E X I (n+1) where
  π := S.π
  continuous := S.continuous
  proper := S.proper
  connected := S.connected
  C := S.component
  m := fun _ => 1
  pos _ := Nat.one_pos
  K := start S G hg
  cover x hx := by
    obtain ⟨P,⟨V,hv,hm⟩,rfl⟩ := S.exists_framed hx
    let A : Window S := ⟨P,V,hv,hm⟩
    exact ⟨A.frameOn,⟨A,rfl⟩,mem_image_of_mem P.map (mem_ball_self one_pos)⟩

variable {S G} (hg : G.HasPotentials)

theorem initial_normal : (initial S G hg).Normal :=
  (initial S G hg).normal_of_simple S.ψ (fun _ => rfl) fun x hx => S.simple x hx

theorem initial_normalized {t : ℂ} {u : X → EReal} (hu : S.Normalized t u) :
    (initial S G hg).K.Normalized ((initial S G hg).fibre t) t u := by
  refine ⟨hu.1,hu.2.1,?_⟩
  rintro _ ⟨A,rfl⟩ Ω ho f hf hm
  apply hu.2.2 _ A.frame Ω ho f hf
  intro z hz
  obtain ⟨w,hw,he⟩ := (hm hz).2
  exact ⟨(hm hz).1,he ▸ A.maps (ball_subset_closedBall hw)⟩

end UniformSkoda.Toroidal
