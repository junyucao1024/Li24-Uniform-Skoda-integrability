module

public import UniformSkoda.Orbifold.Lift

/-!
# Isotropy of the Kummer quotient charts

The deck group acts effectively as germs at every point of its domain.
A local change of charts intertwines the two stabilizers by a group
isomorphism. We prove this for every lift, so the result is independent
of choices of roots made in constructing a lift.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda.Orbifold

open Reduction Kummer

/-- The finite subgroup of vertical rotations fixing a representative. -/
abbrev Isotropy {p q : ℕ} (e : Exponents p) (z : Disc p q) :=
  ↥(MulAction.stabilizer (DeckGroup e) z)

namespace Isotropy

variable {p q r s : ℕ} {e : Exponents p} {e' : Exponents r}
    {x : Disc p q} {y : Disc r s}

theorem finite (e : Exponents p) (x : Disc p q) : Finite (Isotropy e x) := by
  have := finite_deckGroup e
  infer_instance

/-- The action extends linearly to the ambient coordinates. -/
@[expose] def act (ζ : Isotropy e x) : Ambient p q → Ambient p q := rotate ζ.val.val

theorem center (ζ : Isotropy e x) : act ζ x.val = x.val :=
  congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp ζ.property)

theorem act_one (v : Ambient p q) : act (1 : Isotropy e x) v = v := rotate_one v

theorem act_mul (ζ η : Isotropy e x) (v : Ambient p q) :
    act (ζ * η) v = act ζ (act η v) :=
  rotate_mul ζ.val.val η.val.val v

theorem continuous (ζ : Isotropy e x) : Continuous (act ζ) :=
  continuous_rotate _

theorem tendsto (ζ : Isotropy e x) : Tendsto (act ζ) (𝓝 x.val) (𝓝 x.val) := by
  simpa only [center ζ] using ((continuous ζ).continuousAt (x := x.val)).tendsto

/-- Equality of rotation germs can be tested at a single nearby
point where none of the vertical coordinates vanishes. -/
theorem effective {ζ η : Isotropy e x} (h : act ζ =ᶠ[𝓝 x.val] act η) : ζ = η := by
  obtain ⟨v, hv, hn⟩ := mem_closure_iff_nhds.mp
    (Branches.subset_closure_punctured x.property) _ h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply Units.ext
  exact mul_right_cancel₀ (hn.2 i) (congrFun (congrArg Prod.fst hv) i)

variable {F : Ambient p q → Ambient r s} {G : Ambient r s → Ambient p q}

/-- Two-sided inverse germs transport an intertwining relation in
one direction to the corresponding relation in the other direction. -/
theorem inverse_action (hg : Tendsto G (𝓝 y.val) (𝓝 x.val))
    (hgf : G ∘ F =ᶠ[𝓝 x.val] id) (hfg : F ∘ G =ᶠ[𝓝 y.val] id)
    {ζ : Isotropy e x} {η : Isotropy e' y}
    (h : F ∘ act ζ =ᶠ[𝓝 x.val] act η ∘ F) :
    G ∘ act η =ᶠ[𝓝 y.val] act ζ ∘ G := by
  filter_upwards [hg.eventually h, hfg, ((tendsto ζ).comp hg).eventually hgf] with v hv hv' hv''
  change F (act ζ (G v)) = act η (F (G v)) at hv
  change F (G v) = v at hv'
  rw [hv'] at hv
  exact (congrArg G hv.symm).trans hv''

/-- The action on the target of an invertible germ is determined by
its pullback. -/
theorem unique_action (hg : Tendsto G (𝓝 y.val) (𝓝 x.val))
    (hfg : F ∘ G =ᶠ[𝓝 y.val] id) {η η' : Isotropy e' y}
    (h : act η ∘ F =ᶠ[𝓝 x.val] act η' ∘ F) : η = η' := by
  apply effective
  filter_upwards [hg.eventually h, hfg] with v hv hv'
  change act η (F (G v)) = act η' (F (G v)) at hv
  change F (G v) = v at hv'
  rwa [hv'] at hv

/-- Intertwining the actions in both directions gives an isomorphism
of the two stabilizers as groups. -/
theorem exists_equiv (hf : Tendsto F (𝓝 x.val) (𝓝 y.val)) (hg : Tendsto G (𝓝 y.val) (𝓝 x.val))
    (hgf : G ∘ F =ᶠ[𝓝 x.val] id) (hfg : F ∘ G =ᶠ[𝓝 y.val] id)
    (ha : ∀ ζ : Isotropy e x, ∃ η : Isotropy e' y, F ∘ act ζ =ᶠ[𝓝 x.val] act η ∘ F)
    (hb : ∀ η : Isotropy e' y, ∃ ζ : Isotropy e x, G ∘ act η =ᶠ[𝓝 y.val] act ζ ∘ G) :
    ∃ φ : Isotropy e x ≃* Isotropy e' y,
      ∀ ζ, F ∘ act ζ =ᶠ[𝓝 x.val] act (φ ζ) ∘ F := by
  choose φ hφ using ha
  choose ψ hψ using hb
  have hleft (ζ) : ψ (φ ζ) = ζ :=
    unique_action hf hgf ((hψ (φ ζ)).symm.trans (inverse_action hg hgf hfg (hφ ζ)))
  have hright (η) : φ (ψ η) = η :=
    unique_action hg hfg ((hφ (ψ η)).symm.trans (inverse_action hf hfg hgf (hψ η)))
  refine ⟨⟨⟨φ, ψ, hleft, hright⟩, ?_⟩, hφ⟩
  intro ζ η
  apply unique_action hg hfg
  refine (hφ (ζ * η)).symm.trans ?_
  filter_upwards [(tendsto η).eventually (hφ ζ), hφ η] with v hv hv'
  change F (act (ζ * η) v) = act (φ ζ * φ η) (F v)
  rw [act_mul, act_mul]
  exact hv.trans (congrArg (act (φ ζ)) hv')

end Isotropy

open Isotropy

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
    {π : X → ℂ} (R : Ramification π) {a b : Kummer π R.N}
    {z : Disc a.d.c.p a.d.c.q} {w : Disc b.d.c.p b.d.c.q}
    {F : Ambient a.d.c.p a.d.c.q → Ambient b.d.c.p b.d.c.q}

/-- Composition with a stabilizer element is again a lift with the
same centre. Rigidity therefore gives a fixed rotation at the target. -/
theorem lift_action (ha : a.d ∈ R.atlas) (hb : b.d ∈ R.atlas)
    (hf : IsLift (R.chart a ha) (R.chart b hb) z.val w.val F)
    (ζ : Isotropy (R.exponents ha) z) :
    ∃ η : Isotropy (R.exponents hb) w, F ∘ act ζ =ᶠ[𝓝 z.val] act η ∘ F := by
  have hr := rotate_isLift R (a := a) ha ζ.val z.property
  have hr' : IsLift (R.chart a ha) (R.chart a ha) z.val z.val (act ζ) :=
    ⟨hr.analytic, center ζ, hr.maps⟩
  have hfr := hf.comp hr'
  obtain ⟨η, hη⟩ := lifts_differ_by_rotation R (a := b) hb hf.analytic hfr.analytic (by
    filter_upwards [hf.maps, hfr.maps] with v hv hv'
    exact ⟨hv.2.1, hv'.2.1, hv.2.2.symm.trans hv'.2.2⟩)
  have he : rotate η.val w.val = w.val :=
    (congrArg (rotate η.val) hf.center.symm).trans (hη.self_of_nhds.symm.trans hfr.center)
  exact ⟨⟨η, MulAction.mem_stabilizer_iff.mpr (Subtype.ext he)⟩, hη⟩

/-- A pair of inverse lifts conjugates the stabilizers. -/
theorem lift_isotropy_equiv (ha : a.d ∈ R.atlas) (hb : b.d ∈ R.atlas)
    {G : Ambient b.d.c.p b.d.c.q → Ambient a.d.c.p a.d.c.q}
    (hf : IsLift (R.chart a ha) (R.chart b hb) z.val w.val F)
    (hg : IsLift (R.chart b hb) (R.chart a ha) w.val z.val G)
    (hgf : G ∘ F =ᶠ[𝓝 z.val] id) (hfg : F ∘ G =ᶠ[𝓝 w.val] id) :
    ∃ φ : Isotropy (R.exponents ha) z ≃* Isotropy (R.exponents hb) w,
      ∀ ζ, F ∘ act ζ =ᶠ[𝓝 z.val] act (φ ζ) ∘ F :=
  exists_equiv hf.tendsto hg.tendsto hgf hfg
    (lift_action R (a := a) (b := b) ha hb hf)
    (lift_action R (a := b) (b := a) hb ha hg)

end UniformSkoda.Orbifold
