module

public import UniformSkoda.Orbifold.Phase

/-!
# Rigidity and local invertibility of holomorphic lifts

Two holomorphic lifts through one fixed quotient chart differ by a
single deck transformation as germs. This applies even to lifts
through points with nontrivial stabilizer. Composing opposite lifts
and cancelling that deck transformation gives a left inverse. The
same argument for the resulting inverse supplies a two-sided inverse.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda.Orbifold

open Reduction Kummer

section Abstract

variable {Y : Type*} [TopologicalSpace Y]

/-- A holomorphic germ between chart domains over the identity of the
common quotient, with prescribed source and target representatives. -/
structure IsLift (c d : Chart Y) (x : Ambient c.p c.q) (y : Ambient d.p d.q)
    (F : Ambient c.p c.q → Ambient d.p d.q) : Prop where
  analytic : AnalyticAt ℂ F x
  center : F x = y
  maps : ∀ᶠ v in 𝓝 x, v ∈ ball 0 1 ∧ F v ∈ ball 0 1 ∧ c.map v = d.map (F v)

namespace IsLift

variable {c d e : Chart Y} {x : Ambient c.p c.q} {y : Ambient d.p d.q} {z : Ambient e.p e.q}
    {F : Ambient c.p c.q → Ambient d.p d.q} {G : Ambient d.p d.q → Ambient e.p e.q}

theorem source (h : IsLift c d x y F) : x ∈ ball 0 1 :=
  h.maps.self_of_nhds.1

theorem target (h : IsLift c d x y F) : y ∈ ball 0 1 :=
  h.center ▸ h.maps.self_of_nhds.2.1

theorem eq (h : IsLift c d x y F) : c.map x = d.map y :=
  h.maps.self_of_nhds.2.2.trans (congrArg d.map h.center)

theorem tendsto (h : IsLift c d x y F) : Tendsto F (𝓝 x) (𝓝 y) :=
  h.center ▸ h.analytic.continuousAt.tendsto

theorem comp (hg : IsLift d e y z G) (hf : IsLift c d x y F) :
    IsLift c e x z (G ∘ F) := by
  refine ⟨hg.analytic.comp_of_eq hf.analytic hf.center,
    (congrArg G hf.center).trans hg.center, ?_⟩
  filter_upwards [hf.maps, hf.tendsto.eventually hg.maps] with v hv hv'
  exact ⟨hv.1, hv'.2.1, hv.2.2.trans hv'.2.2⟩

theorem refl (c : Chart Y) {x : Ambient c.p c.q} (hx : x ∈ ball 0 1) :
    IsLift c c x x id :=
  ⟨analyticAt_id, rfl, (isOpen_ball.eventually_mem hx).mono fun _ h => ⟨h, h, rfl⟩⟩

end IsLift

end Abstract

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
    {π : X → ℂ} (R : Ramification π) {a b : Kummer π R.N}
    {z : Ambient a.d.c.p a.d.c.q} {w : Ambient b.d.c.p b.d.c.q}
    {F : Ambient a.d.c.p a.d.c.q → Ambient b.d.c.p b.d.c.q}

/-- All deck transformations give holomorphic lifts. -/
theorem rotate_isLift (ha : a.d ∈ R.atlas) (ζ : DeckGroup (R.exponents ha))
    (hz : z ∈ ball 0 1) :
    IsLift (R.chart a ha) (R.chart a ha) z (rotate ζ.val z) (rotate ζ.val) := by
  refine ⟨analyticAt_rotate _ _, rfl, ?_⟩
  filter_upwards [isOpen_ball.eventually_mem hz] with v hv
  refine ⟨hv, (rotate_mem_ball _).mpr hv, ?_⟩
  apply R.phaseMap_rotate ha (b := ⟨a.b, a.pow_eq⟩) (b' := ⟨a.b, a.pow_eq⟩) (ζ := ζ.val) _ hv
  rw [MonoidHom.mem_ker.mp ζ.property, mul_one]

/-- A single deck element relates the two lifts throughout a
neighbourhood, even when the centre has a nontrivial stabilizer. -/
theorem lifts_differ_by_rotation (ha : a.d ∈ R.atlas)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : V}
    {f g : V → Ambient a.d.c.p a.d.c.q} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ v in 𝓝 x, f v ∈ ball 0 1 ∧ g v ∈ ball 0 1 ∧
      (R.chart a ha).map (f v) = (R.chart a ha).map (g v)) :
    ∃ ζ : DeckGroup (R.exponents ha), g =ᶠ[𝓝 x] rotate ζ.val ∘ f := by
  have := finite_deckGroup (R.exponents ha)
  refine analytic_choice (ι := DeckGroup (R.exponents ha)) (fun ζ => rotate ζ.val ∘ f)
    (fun ζ => (analyticAt_rotate ζ.val (f x)).comp hf) hg ?_
  filter_upwards [he] with v hv
  obtain ⟨ζ, hζ, heq⟩ := (R.phaseMap_eq_iff ha (b := ⟨a.b, a.pow_eq⟩) (b' := ⟨a.b, a.pow_eq⟩)
    hv.1 hv.2.1).mp hv.2.2
  have hk : ζ ∈ (character (R.exponents ha)).ker :=
    MonoidHom.mem_ker.mpr (mul_left_cancel₀ a.b_ne (hζ.trans (mul_one _).symm))
  exact ⟨⟨ζ, hk⟩, heq.symm⟩

/-- Every self-lift over the identity is a constant rotation as a germ. -/
theorem self_lift (ha : a.d ∈ R.atlas) {f : Ambient a.d.c.p a.d.c.q → Ambient a.d.c.p a.d.c.q}
    (hf : IsLift (R.chart a ha) (R.chart a ha) z z f) :
    ∃ ζ : DeckGroup (R.exponents ha), f =ᶠ[𝓝 z] rotate ζ.val :=
  lifts_differ_by_rotation R (a := a) ha analyticAt_id hf.analytic hf.maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] {n : ℕ}

theorem exists_lift (h : ∀ c ∈ R.atlas, AnalyticChart E n c)
    (ha : a.d ∈ R.atlas) (hb : b.d ∈ R.atlas) (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : (R.chart a ha).map z = (R.chart b hb).map w) :
    ∃ G, IsLift (R.chart a ha) (R.chart b hb) z w G := by
  obtain ⟨G, hG, hGw, hm⟩ := exists_chart_lift R (a := a) (b := b) h ha hb hz hw he
  exact ⟨G, hG, hGw, hm⟩

theorem exists_left_inverse (h : ∀ c ∈ R.atlas, AnalyticChart E n c)
    (ha : a.d ∈ R.atlas) (hb : b.d ∈ R.atlas)
    (hf : IsLift (R.chart a ha) (R.chart b hb) z w F) :
    ∃ G, IsLift (R.chart b hb) (R.chart a ha) w z G ∧ G ∘ F =ᶠ[𝓝 z] id := by
  obtain ⟨G, hg⟩ := exists_lift R (a := b) (b := a) h hb ha hf.target hf.source hf.eq.symm
  obtain ⟨ζ, hζ⟩ := self_lift R (a := a) ha (hg.comp hf)
  have hi (v : Ambient a.d.c.p a.d.c.q) : rotate (ζ⁻¹).val (rotate ζ.val v) = v := by
    change rotate ζ.val⁻¹ (rotate ζ.val v) = v
    rw [← rotate_mul, inv_mul_cancel, rotate_one]
  have hz' : rotate (ζ⁻¹).val z = z := by
    have hz : rotate ζ.val z = z := hζ.self_of_nhds.symm.trans (hg.comp hf).center
    exact (congrArg (rotate (ζ⁻¹).val) hz.symm).trans (hi z)
  have hh := rotate_isLift R (a := a) (z := z) ha ζ⁻¹ hf.source
  have hh' : IsLift (R.chart a ha) (R.chart a ha) z z (rotate (ζ⁻¹).val) :=
    ⟨hh.analytic, hz', hh.maps⟩
  refine ⟨rotate (ζ⁻¹).val ∘ G, hh'.comp hg, ?_⟩
  filter_upwards [hζ] with v hv
  exact (congrArg (rotate (ζ⁻¹).val) hv).trans (hi v)

/-- Every holomorphic lift has a holomorphic inverse germ. Applying
left invertibility a second time eliminates the remaining ambiguity. -/
theorem exists_inverse (h : ∀ c ∈ R.atlas, AnalyticChart E n c)
    (ha : a.d ∈ R.atlas) (hb : b.d ∈ R.atlas)
    (hf : IsLift (R.chart a ha) (R.chart b hb) z w F) :
    ∃ G, IsLift (R.chart b hb) (R.chart a ha) w z G ∧
      G ∘ F =ᶠ[𝓝 z] id ∧ F ∘ G =ᶠ[𝓝 w] id := by
  obtain ⟨G, hg, hgf⟩ := exists_left_inverse R (a := a) (b := b) h ha hb hf
  obtain ⟨H, _, hhg⟩ := exists_left_inverse R (a := b) (b := a) h hb ha hg
  have hfh : F =ᶠ[𝓝 z] H := by
    filter_upwards [hgf, hf.tendsto.eventually hhg] with v hv hv'
    exact hv'.symm.trans (congrArg H hv)
  exact ⟨G, hg, hgf, (hfh.comp_tendsto hg.tendsto).trans hhg⟩

end UniformSkoda.Orbifold
