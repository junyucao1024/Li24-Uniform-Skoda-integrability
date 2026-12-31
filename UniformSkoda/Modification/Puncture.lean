module

public import UniformSkoda.Modification.Auxiliary
public import UniformSkoda.Reduction.RamifiedFamilyBranch
public import UniformSkoda.Reduction.Inverse

/-!
# Holomorphic inverses of the toroidal projection off zero

First recover the root of the base parameter through the prescribed
point. The Laurent characters then recover all affine toric coordinates.
The implicit chart turns this expression into a genuine holomorphic
left inverse with values in the new total space.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Frames IsManifold Reduction
open scoped ContDiff Manifold

variable {X B : Type*} [MetricSpace X] {r d M : ℕ} {w : Weight r}
    {F : Frames X B w} {A : Atlas F d} (D : Cells w M) [Fintype B]
    {b : B} {s : D.tops} {q : F.Space D}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {K : Background E X}

theorem Frames.down_inj (F : Frames X B w) {τ : ℂ} (ht : τ ≠ 0) :
    InjOn (F.down D) (F.base D ⁻¹' {τ}) := by
  intro x hx y hy he
  have ex : F.base D x = τ := hx
  have ey : F.base D y = τ := hy
  apply Subtype.ext
  rw [← F.embed_down D (q := x) (ex.trans_ne ht),
    ← F.embed_down D (q := y) (ey.trans_ne ht),he,ex,ey]

theorem Frames.read_torus (h : q.val ∈ F.patch D b s) (ht : F.base D q ≠ 0) :
    D.torus s (input (F.f b (F.down D q)) (F.base D q)) = readChart D b s q.val := by
  let y := readChart D b s q.val
  have he : D.parameter s y = F.base D q :=
    congrArg (fun p => p.2.1) (F.plot_read D q.property h)
  rw [← he,show F.f b (F.down D q) = D.project s y from F.local_eq D q.property h]
  exact D.torus_input s ((D.parameter_ne_iff s y).mp (he.trans_ne ht))

theorem Cells.hol_torus (s : D.tops) {z : Tuple r} (hz : ∀ i, z i ≠ 0) :
    AnalyticAt ℂ (D.torus s) z :=
  analyticAt_pi_iff.mpr fun j => analytic_charVal hz (D.dual s j)

theorem hol_input (z : Tuple r) (τ : ℂ) :
    AnalyticAt ℂ (fun p : Tuple r × ℂ => input p.1 p.2) (z,τ) := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i = 0
  · simpa only [hi,input_zero] using
      (analyticAt_snd : AnalyticAt ℂ Prod.snd (z,τ))
  simp only [input_of_ne _ _ hi]
  exact (analyticAt_pi_iff.mp (analyticAt_fst : AnalyticAt ℂ Prod.fst (z,τ))) i

theorem Link.hol_row (L : Link A K) (hx : F.ρ b (F.down D q) ≠ 0) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Tuple r) ω (F.f b) (F.down D q) := by
  have ha := ((A.normal b _ hx).hol.contDiffAt (n := ω)).contMDiffAt
  refine (ha.comp _ (L.forward _ _ hx)).congr_of_eventuallyEq ?_
  filter_upwards [(A.chart b).eventually_left_inverse (A.source _ _ hx)] with y hy
  exact congrArg (F.f b) hy.symm

theorem Link.recover (L : Link A K) (hπ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ω F.π)
    (h : q.val ∈ F.patch D b s) (ht : F.base D q ≠ 0) :
    ∃ g : X → Disc d × D.Affine s,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Disc d × D.Affine s) ω g (F.down D q) ∧
      ∀ᶠ p in 𝓝 q, g (F.down D p) = A.decode D b s p := by
  let x := F.down D q
  obtain ⟨e,he,heq,hi⟩ := exists_power_branch D.pos ht
  let k := e.symm ∘ F.π
  have hk : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω k x :=
    hi.contDiffAt.contMDiffAt.comp_of_eq (hπ x) (F.commutes D q)
  have hu : ∀ᶠ p in 𝓝 q, k (F.down D p) = F.base D p := by
    filter_upwards [(F.continuous_base D).continuousAt.eventually
      (e.open_source.eventually_mem he)] with p hp
    rw [show k (F.down D p) = e.symm (F.base D p ^ M) from
      congrArg e.symm (F.commutes D p),← congrFun heq (F.base D p),e.left_inv hp]
  have hf : ∀ i, F.f b x i ≠ 0 := w.ne_of_prod (by
    rw [F.equation b x h.1,show F.π x = _ from F.commutes D q]
    exact pow_ne_zero M ht)
  have hne := input_ne hf (show k x ≠ 0 from hu.self_of_nhds.trans_ne ht)
  have hr := L.hol_row D (q := q) h.1
  let u := fun y => input (F.f b y) (k y)
  have ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Tuple r) ω u x :=
    (hol_input (F.f b x) (k x)).contDiffAt.contMDiffAt.comp x (hr.prodMk_space hk)
  have hg := (D.hol_torus s hne).contDiffAt.contMDiffAt.comp x ha
  refine ⟨fun y => (A.chart b y,D.torus s (u y)),(L.forward _ _ h.1).prodMk_space hg,?_⟩
  filter_upwards [hu,(F.continuous_base D).continuousAt.eventually_ne ht,
    continuousAt_subtypeVal.eventually ((F.open_patch D b s).eventually_mem h)] with p hp ht' hp'
  refine Prod.ext rfl ?_
  change D.torus s (input _ (k _)) = _
  rw [hp]
  exact F.read_torus D (q := p) hp' ht'

theorem Link.left_inverse (L : Link A K) (hπ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ω F.π)
    (ht : F.base D q ≠ 0) :
    letI := A.charted D
    HasAnalyticLeftInverseAt (Disc d) E (F.down D) q := by
  let := A.charted D
  let W := A.localAt D q
  obtain ⟨hp,ha⟩ := W.source _ W.mem
  obtain ⟨g,hg,hrec⟩ := L.recover D hπ hp ht
  have he : (W.P.chart ∘ g) (F.down D q) = W.e q := by
    rw [Function.comp_apply,hrec.self_of_nhds,W.forward]
  refine ⟨W.e.symm ∘ W.P.chart ∘ g,?_,?_⟩
  · have hl : W.e ∈ maximalAtlas 𝓘(ℂ,Disc d) ω (F.Space D) := A.local_mem D _
    exact (contMDiffAt_symm_of_mem_maximalAtlas hl (W.e.map_source W.mem)).comp_of_eq
      (ha.contDiffAt.contMDiffAt.comp_of_eq hg hrec.self_of_nhds) he
  · filter_upwards [W.e.open_source.eventually_mem W.mem,hrec] with p hp he
    simp only [Function.comp_apply,he,← W.forward,W.e.left_inv hp]

open TopologicalSpace

theorem left_inverse_open {U : Opens X} (x : U) :
    HasAnalyticLeftInverseAt E E (Subtype.val : U → X) x := by
  let k (z : X) : U := if h : z ∈ U then ⟨z,h⟩ else x
  refine ⟨k,(hol_into_open U k x.val).mp ?_,?_⟩
  · apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    change z ∈ U at hz
    simp only [Function.comp_apply,k,dite_eq_left hz,id_eq]
  · exact Eventually.of_forall fun y => by simp [k,y.property]

end UniformSkoda.Toroidal
