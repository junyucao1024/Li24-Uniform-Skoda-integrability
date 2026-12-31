module

public import UniformSkoda.Blowup.Lift

/-!
# Strict positivity after adding a multiple of the background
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
variable {B : Type v} [Fintype B] {S : B → System J π} {b : B}
variable {K : Background E X} {V : Snc.Frame X}

namespace Lift

variable (L : Lift S b y) {z : Y}

omit [Fintype B] in
theorem base_positive (hV : V ∈ K.frames) (hz : z ∈ (S b).region)
    (hm : π z ∈ V.domain) :
    ContDiffAt ℝ ∞ (V.pot ∘ (S b).e.symm) ((S b).e (π z)) ∧
    ∀ v, v ≠ 0 → 0 < levi (V.pot ∘ (S b).e.symm) ((S b).e (π z)) v := by
  let e := (S b).e
  have he := (S b).mem hz
  have hh := K.strict _ hV _ hm (e.left_inv he)
    (contMDiffAt_symm_of_mem_maximalAtlas (S b).chart (e.map_source he))
  refine ⟨hh.1,hh.2.2 ⟨e,?_,e.eventually_right_inverse (e.map_source he)⟩⟩
  rw [e.left_inv he]
  exact contMDiffAt_of_mem_maximalAtlas (S b).chart he

omit [Fintype B] in
theorem base_near (hV : V ∈ K.frames) (hy : y ∈ (S b).region)
    (hm : π y ∈ V.domain) :
    ∀ᶠ u in 𝓝 ((S b).e (π y)), ContDiffAt ℝ 2 (V.pot ∘ (S b).e.symm) u ∧
      ∀ v, v ≠ 0 → 0 < levi (V.pot ∘ (S b).e.symm) u v := by
  let e := (S b).e
  have he := (S b).mem hy
  filter_upwards [e.open_target.eventually_mem (e.map_source he),
    (e.tendsto_symm he).eventually (V.isOpen.eventually_mem hm)] with u hu hv
  have hh := K.strict _ hV _ hv rfl
    (contMDiffAt_symm_of_mem_maximalAtlas (S b).chart hu)
  exact ⟨hh.1.of_le (by simp),hh.2.2 ⟨e,
    contMDiffAt_of_mem_maximalAtlas (S b).chart (e.map_target hu),
    e.eventually_right_inverse hu⟩⟩

structure Good (z : Y) : Prop where
  mem : z ∈ (S b).region
  smooth : ContDiffAt ℝ ∞ L.f ((S b).read z)
  ne : L.vector z ≠ 0
  divides : raw S z = (S b).pivot z • L.vector z

theorem good_near : ∀ᶠ z in 𝓝 y, L.Good z := by
  have ht := ((S b).hol_read L.mem).continuousAt
  filter_upwards [(S b).isOpen.eventually_mem L.mem,ht.eventually L.smooth,
    (L.smooth.self_of_nhds.continuousAt.comp ht).eventually_ne L.ne,L.divides]
    with z hz hs hn he
  exact ⟨hz,hs,hn,he⟩

@[expose] def rel : Y → ℝ := fsPotential 1 ∘ L.vector

theorem smooth_vector (hz : L.Good z) {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : G → Y} {u : G} (h : g u = z) (hg : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω g u) :
    ContDiffAt ℝ ∞ (L.vector ∘ g) u := by
  subst z
  have ha := contMDiffAt_iff_contDiffAt.mp (((S b).hol_read hz.mem).comp u hg)
  exact hz.smooth.comp (f := (S b).read ∘ g) u ((ha.restrict_scalars ℝ).of_le (by simp : (∞ : ℕ∞ω) ≤ ω))

theorem continuous_vector (hz : L.Good z) : ContinuousAt L.vector z :=
  hz.smooth.continuousAt.comp ((S b).hol_read hz.mem).continuousAt

theorem strict (hV : V ∈ K.frames) (hz : L.Good z) (hm : π z ∈ V.domain)
    (t : ℝ) (hp : ∀ v, v ≠ 0 → 0 < levi
      (fun p => L.potential p + t * V.pot ((S b).e.symm p.1)) ((S b).read z) v) :
    Strict E (fun w => L.rel w + t * V.pot (π w)) z := by
  obtain ⟨k,hk,hl⟩ := (S b).inverse _ hz.mem
  refine strict_of_parameters ((S b).hol_read hz.mem) hk hl ?_ ?_ hp
  · filter_upwards [(S b).isOpen.eventually_mem hz.mem] with w hw
    simp only [Function.comp_apply,System.read,(S b).e.left_inv ((S b).mem hw)]
    rfl
  have hn : L.f ((S b).read z) ≠ 0 := hz.ne
  exact ((contDiffAt_fsPotential 1 hn).comp _ hz.smooth).add (contDiffAt_const.mul
    ((base_positive hV hz.mem hm).1.comp ((S b).read z) (f := Prod.fst) contDiffAt_fst))

theorem ample [FiniteDimensional ℂ E] (hV : V ∈ K.frames) (hm : π y ∈ V.domain) :
    ∃ N : ℝ, ∀ᶠ z in 𝓝 y, ∀ t ≥ N, Strict E (fun w => L.rel w + t * V.pot (π w)) z := by
  have hn : L.f ((S b).read y) ≠ 0 := L.ne
  obtain ⟨N,hN⟩ := positive_product (p := L.potential)
    ((contDiffAt_fsPotential 1 hn).comp _ (L.smooth.self_of_nhds.of_le (by simp)))
    (base_near hV L.mem hm) L.positive
  refine ⟨N,?_⟩
  filter_upwards [L.good_near,π.contMDiff.continuous.continuousAt.eventually
    (V.isOpen.eventually_mem hm),((S b).hol_read L.mem).continuousAt.eventually hN]
    with z hz hm' h
  exact fun t ht => L.strict hV hz hm' t (h t ht)

end Lift

end UniformSkoda.Blowup
