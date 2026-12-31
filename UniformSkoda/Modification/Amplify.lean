module

public import UniformSkoda.Modification.Rows

/-!
# A Kähler background dominating the projection from the resolution
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Frames IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {X B : Type*} [MetricSpace X] {r d M : ℕ} {w : Weight r}
  {F : Frames X B w} {A : Atlas F d} (D : Cells w M) [Fintype B]
  {b c : B} {s t : D.tops} {q : F.Space D}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]

/-- The chart through a used row and its original metric frame. -/
structure Link (A : Atlas F d) (K : Background E X) where
  origin : B → Snc.Frame X
  mem : ∀ b, origin b ∈ K.frames
  active : ∀ b x, F.ρ b x ≠ 0 → x ∈ (origin b).domain
  forward : ∀ b x, F.ρ b x ≠ 0 → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Disc d) ω (A.chart b) x
  inverse : ∀ b x, F.ρ b x ≠ 0 →
    ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,E) ω (A.chart b).symm (A.chart b x)

namespace Link

variable {K : Background E X} (L : Link A K)

include L in
theorem hol_down :
    letI := A.charted D
    ∀ p, ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,E) ω (F.down D) p := by
  let := A.charted D
  intro p
  obtain ⟨b,s,h⟩ := F.cover D p.property
  have hc : ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,Disc d) ω (A.chart b ∘ F.down D) p :=
    contDiffAt_fst.contMDiffAt.comp p (A.hol_decode D p h)
  refine ((L.inverse _ _ h.1).comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [(F.continuous_down D).continuousAt.eventually
    ((A.chart b).eventually_left_inverse (A.source _ _ h.1))] with y hy
  exact hy.symm

@[expose] def pot (b : B) : Disc d → ℝ := (L.origin b).pot ∘ (A.chart b).symm

omit [Fintype B] in
theorem positive {x : X} (hx : F.ρ b x ≠ 0) :
    ContDiffAt ℝ ∞ (L.pot b) (A.chart b x) ∧
    ∀ v, v ≠ 0 → 0 < levi (L.pot b) (A.chart b x) v := by
  let e := A.chart b
  have hh : e.symm (e x) = x := e.left_inv (A.source _ _ hx)
  have hm := K.strict _ (L.mem b) _ (L.active _ _ hx) hh (L.inverse b x hx)
  refine ⟨hm.1,hm.2.2 ⟨e,?_,e.eventually_right_inverse (e.map_source (A.source _ _ hx))⟩⟩
  rw [hh]
  exact L.forward _ _ hx

omit [Fintype B] in
theorem positive_near {x : X} (hx : F.ρ b x ≠ 0) :
    ∀ᶠ u in 𝓝 (A.chart b x), ContDiffAt ℝ 2 (L.pot b) u ∧
      ∀ v, v ≠ 0 → 0 < levi (L.pot b) u v := by
  let e := A.chart b
  have h := A.source _ _ hx
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := e.tendsto_symm h
  filter_upwards [ht.eventually (F.eventually_good hx),e.eventually_right_inverse (e.map_source h)]
    with u hu he
  have hh := L.positive hu
  change e (e.symm u) = u at he
  change ContDiffAt ℝ ∞ _ (e (e.symm u)) ∧ ∀ v, v ≠ 0 → 0 < levi _ (e (e.symm u)) v at hh
  rw [he] at hh
  exact ⟨hh.1.of_le (by simp),hh.2⟩

@[expose] def extension (b : B) (s : D.tops) (z : Disc d × D.Affine s) : ℝ :=
  fsPotential 1 (A.ambient D b s z)

theorem ambient_positive (h : q.val ∈ F.patch D b s) :
    ∃ N : ℝ, ∀ᶠ z in 𝓝 (A.decode D b s q), ∀ c ≥ N, ∀ v, v ≠ 0 →
      0 < levi (fun w => extension (A := A) D b s w + c * L.pot b w.1) z v := by
  have hn : A.ambient D b s (A.decode D b s q) ≠ 0 :=
    (A.ambient_eq D h).trans_ne (F.vector_ne D h)
  exact positive_product
    ((contDiffAt_fsPotential 1 hn).comp _ ((A.smooth_ambient D h.1 s _).of_le (by simp)))
    (L.positive_near h.1) (A.ambient_vertical D h.1 s _)

theorem strict_in_chart (p : F.Space D) {z : F.Space D}
    (hz : z ∈ (A.localAt D p).e.source) (c : ℝ) :
    letI := A.charted D
    let R := A.localAt D p
    (∀ v, v ≠ 0 → 0 < levi (fun w => extension (A := A) D R.b R.s w + c * L.pot R.b w.1)
      (A.decode D R.b R.s z) v) →
    Strict (Disc d) (fun u => F.relative D R.b R.s u +
      c * (L.origin R.b).pot (F.down D u)) z := by
  let := A.charted D
  intro R hp
  obtain ⟨h,hc⟩ := R.source _ hz
  let g := A.decode D R.b R.s
  let k := R.e.symm ∘ R.P.chart
  have hm : R.e ∈ maximalAtlas 𝓘(ℂ,Disc d) ω (F.Space D) := A.local_mem D p
  have hk : ContMDiffAt 𝓘(ℂ,Disc d × D.Affine R.s) 𝓘(ℂ,Disc d) ω k (g z) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm (R.e.map_source hz)).comp_of_eq
      hc.contDiffAt.contMDiffAt (R.forward z).symm
  have hl : k ∘ g =ᶠ[𝓝 z] id := by
    filter_upwards [R.e.open_source.mem_nhds hz] with u hu
    exact (congrArg R.e.symm (R.forward u).symm).trans (R.e.left_inv hu)
  intro H _ _ f u he hf
  refine strict_of_parameters (φ := fun u => F.relative D R.b R.s u +
    c * (L.origin R.b).pot (F.down D u)) (A.hol_decode D _ h) hk hl ?_ ?_ hp he hf
  · filter_upwards [R.e.open_source.mem_nhds hz] with u hu
    have hh := (R.source u hu).1
    simp only [relative,Function.comp_apply,extension,A.ambient_eq D hh,pot]
    rw [Atlas.decode,(A.chart R.b).left_inv (A.source _ _ hh.1)]
    rfl
  have hn := (A.ambient_eq D h).trans_ne (F.vector_ne D h)
  exact ((contDiffAt_fsPotential 1 hn).comp _ (A.smooth_ambient D h.1 R.s _)).add
    (contDiffAt_const.mul ((L.positive h.1).1.comp (g z) (f := Prod.fst) contDiffAt_fst))

/-- The relative part on one open set of the new manifold. -/
@[expose] def patchAt (p : F.Space D) :
    letI := A.charted D
    Patch (Disc d) K (F.down D) :=
  letI := A.charted D
  let R := A.localAt D p
  { region := R.e.source
    isOpen := R.e.open_source
    origin := L.origin R.b
    mem := L.mem R.b
    maps := fun _ hu => L.active _ _ (R.source _ hu).1.1
    rel := F.relative D R.b R.s
    continuous := fun _ hu =>
      let h := (R.source _ hu).1
      (((contDiffAt_fsPotential (n := 2) 1 (F.vector_ne D h)).continuousAt.comp
        (Atlas.continuous_vector D h))).continuousWithinAt
    smooth := by
      intro y hy G _ _ g z e hg
      subst y
      have h := (R.source _ hy).1
      exact (contDiffAt_fsPotential 1 (F.vector_ne D h)).comp z (f := F.vector D R.b R.s ∘ g)
        (A.smooth_vector D h rfl hg)
    ample := by
      intro y hy
      have h := (R.source _ hy).1
      obtain ⟨N,hN⟩ := L.ambient_positive D h
      refine ⟨N,?_⟩
      filter_upwards [R.e.open_source.mem_nhds hy,
        (A.decode_continuous D h).eventually hN] with z hz hu
      intro c hc
      exact L.strict_in_chart D p hz c (hu c hc) }

include L in
/-- The constructed Kähler potential dominates the old metric on
a neighbourhood of any prescribed compact subset. -/
theorem background {T : Set (F.Space D)} (hc : IsCompact T) :
    letI := A.charted D
    ∃ H : Background (Disc d) (F.Space D), T ⊆ H.domain ∧ Dominates K H (F.down D) := by
  let := A.charted D
  refine assemble (L.patchAt D) (F.continuous_down D) (L.hol_down D) ?_ hc ?_
  · intro p q y hy
    exact A.relative_agree D ((A.localAt D p).source y hy.1).1
      ((A.localAt D q).source y hy.2).1
  exact fun y _ => ⟨y,(A.localAt D y).mem⟩

end Link

end UniformSkoda.Toroidal
