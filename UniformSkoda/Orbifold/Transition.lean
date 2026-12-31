module

public import UniformSkoda.Orbifold.Isotropy

/-!
# Equivariant biholomorphic changes of quotient charts

Shrink the two germ domains to open neighbourhoods invariant under
their stabilizers and disjoint from all other translates. On the
resulting domains the lifts are inverse holomorphic maps, equivariant
for the same stabilizer isomorphism throughout the neighbourhood.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda.Orbifold

open Reduction Kummer Isotropy

section Slice

variable {p q : ℕ} {e : Exponents p} {x : Disc p q}

/-- An invariant neighbourhood that meets its translates only under
elements fixing its centre. -/
structure Slice (e : Exponents p) (x : Disc p q) (U : Set (Ambient p q)) : Prop where
  mem : x.val ∈ U
  isOpen : IsOpen U
  subset : U ⊆ ball 0 1
  invariant : ∀ ζ : Isotropy e x, MapsTo (act ζ) U U
  separated : ∀ ζ : DeckGroup e, ∀ v ∈ U, rotate ζ.val v ∈ U →
    ζ ∈ MulAction.stabilizer (DeckGroup e) x

/-- Each representative has arbitrarily small invariant neighbourhoods
on which only elements of the stabilizer can identify two points. -/
theorem exists_slice (e : Exponents p) (x : Disc p q) {U : Set (Ambient p q)}
    (hu : U ∈ 𝓝 x.val) : ∃ W, Slice e x W ∧ W ⊆ U := by
  have := finite_deckGroup e
  have he : ∀ᶠ v in 𝓝 (x.val, x.val), ∀ ζ : DeckGroup e,
      rotate ζ.val v.1 = v.2 → ζ ∈ MulAction.stabilizer (DeckGroup e) x := by
    refine eventually_all.mpr fun ζ => ?_
    by_cases hζ : ζ ∈ MulAction.stabilizer (DeckGroup e) x
    · exact Eventually.of_forall fun _ _ => hζ
    have ho : IsOpen {v : Ambient p q × Ambient p q | rotate ζ.val v.1 ≠ v.2} :=
      isOpen_ne_fun ((continuous_rotate ζ.val).comp continuous_fst) continuous_snd
    have h : rotate ζ.val x.val ≠ x.val :=
      fun h => hζ (MulAction.mem_stabilizer_iff.mpr (Subtype.ext h))
    filter_upwards [ho.eventually_mem (show (x.val, x.val) ∈ _ from h)] with v hv
    exact fun h => (hv h).elim
  obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨V, hv, ho, hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem hu (isOpen_ball.mem_nhds x.property)) (inter_mem ha hb))
  let W := ⋂ ζ : Isotropy e x, act ζ ⁻¹' V
  have hs : W ⊆ V := fun v hv => by
    have h : act (1 : Isotropy e x) v ∈ V := mem_iInter.mp hv 1
    rwa [act_one] at h
  refine ⟨W, ⟨?_, ?_, fun _ h => (hv (hs h)).1.2, ?_, ?_⟩, fun _ h => (hv (hs h)).1.1⟩
  · apply mem_iInter.mpr
    intro ζ
    change act ζ x.val ∈ V
    rwa [Isotropy.center]
  · have := Isotropy.finite e x
    exact isOpen_iInter_of_finite fun ζ => ho.preimage (Isotropy.continuous ζ)
  · intro ζ v hw
    apply mem_iInter.mpr
    intro η
    change act η (act ζ v) ∈ V
    rw [← act_mul]
    exact mem_iInter.mp hw (η * ζ)
  · intro ζ v hw hw'
    exact hab (show (v, rotate ζ.val v) ∈ A ×ˢ B from
      ⟨(hv (hs hw)).2.1, (hv (hs hw')).2.2⟩) ζ rfl

end Slice

section Abstract

variable {Y : Type*} [TopologicalSpace Y]

/-- An actual local biholomorphism of chart domains commuting with
the two projections to the same space. -/
structure IsTransition (c d : Chart Y) (x : Ambient c.p c.q) (y : Ambient d.p d.q)
    (T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)) : Prop where
  source : x ∈ T.source
  center : T x = y
  subset_source : T.source ⊆ ball 0 1
  subset_target : T.target ⊆ ball 0 1
  analytic : AnalyticOnNhd ℂ (T : _ → _) T.source
  analytic_symm : AnalyticOnNhd ℂ (T.symm : _ → _) T.target
  commutes : ∀ v ∈ T.source, c.map v = d.map (T v)

variable {c d : Chart Y} {x : Disc c.p c.q} {y : Disc d.p d.q}
    {F : Ambient c.p c.q → Ambient d.p d.q} {G : Ambient d.p d.q → Ambient c.p c.q}
    {e : Exponents c.p} {e' : Exponents d.p}

/-- A chart change is a lift in the germ sense. -/
theorem IsTransition.isLift {u : Ambient c.p c.q} {v : Ambient d.p d.q}
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}
    (h : IsTransition c d u v T) : IsLift c d u v T := by
  refine ⟨h.analytic u h.source, h.center, ?_⟩
  filter_upwards [T.open_source.eventually_mem h.source] with t ht
  exact ⟨h.subset_source ht, h.subset_target (T.map_source ht), h.commutes t ht⟩

/-- Convert inverse germs with a stabilizer isomorphism into
biholomorphic changes of actual invariant open domains. -/
theorem transition_of_germs
    (hf : IsLift c d x.val y.val F) (hg : IsLift d c y.val x.val G)
    (hgf : G ∘ F =ᶠ[𝓝 x.val] id) (hfg : F ∘ G =ᶠ[𝓝 y.val] id)
    (φ : Isotropy e x ≃* Isotropy e' y)
    (hφ : ∀ ζ, F ∘ act ζ =ᶠ[𝓝 x.val] act (φ ζ) ∘ F) :
    ∃ T, IsTransition c d x.val y.val T ∧ Slice e x T.source ∧ Slice e' y T.target ∧
      ∀ ζ, ∀ v ∈ T.source, T (act ζ v) = act (φ ζ) (T v) := by
  have := Isotropy.finite e x
  have hall : ∀ᶠ v in 𝓝 x.val, ∀ ζ, F (act ζ v) = act (φ ζ) (F v) :=
    eventually_all.mpr hφ
  obtain ⟨U, hu, hu'⟩ := exists_slice e x
    (hf.analytic.eventually_analyticAt.and (hf.maps.and (hgf.and hall)))
  obtain ⟨V, hv, hv'⟩ := exists_slice e' y (hg.analytic.eventually_analyticAt.and hfg)
  have hfu : ContinuousOn F U := fun _ h => (hu' h).1.continuousAt.continuousWithinAt
  have hgv : ContinuousOn G V := fun _ h => (hv' h).1.continuousAt.continuousWithinAt
  have hleft (u) (h : u ∈ U) : G (F u) = u := (hu' h).2.2.1
  have hright (v) (h : v ∈ V) : F (G v) = v := (hv' h).2
  have hact (ζ) (u) (h : u ∈ U) : F (act ζ u) = act (φ ζ) (F u) := (hu' h).2.2.2 ζ
  have hact' (ζ) (v) (h : v ∈ V) (h' : G v ∈ U) : G (act (φ ζ) v) = act ζ (G v) := by
    have hr := hact ζ (G v) h'
    rw [hright v h] at hr
    rw [← hr, hleft _ (hu.invariant ζ h')]
  let T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q) :=
    { toFun := F
      invFun := G
      source := U ∩ F ⁻¹' V
      target := V ∩ G ⁻¹' U
      map_source' := fun u h => ⟨h.2, show G (F u) ∈ U by rw [hleft u h.1]; exact h.1⟩
      map_target' := fun v h => ⟨h.2, show F (G v) ∈ V by rw [hright v h.1]; exact h.1⟩
      left_inv' := fun u h => hleft u h.1
      right_inv' := fun v h => hright v h.1
      open_source := hfu.isOpen_inter_preimage hu.isOpen hv.isOpen
      open_target := hgv.isOpen_inter_preimage hv.isOpen hu.isOpen
      continuousOn_toFun := hfu.mono inter_subset_left
      continuousOn_invFun := hgv.mono inter_subset_left }
  have hx : x.val ∈ T.source := ⟨hu.mem, show F x.val ∈ V by rw [hf.center]; exact hv.mem⟩
  have hy : y.val ∈ T.target := ⟨hv.mem, show G y.val ∈ U by rw [hg.center]; exact hu.mem⟩
  have hs : T.source ⊆ ball 0 1 := fun _ h => hu.subset h.1
  have ht : T.target ⊆ ball 0 1 := fun _ h => hv.subset h.1
  refine ⟨T, ⟨hx, hf.center, hs, ht, fun _ h => (hu' h.1).1, fun _ h => (hv' h.1).1,
    fun _ h => (hu' h.1).2.1.2.2⟩,
    ⟨hx, T.open_source, hs, ?_, fun ζ v h h' => hu.separated ζ v h.1 h'.1⟩,
    ⟨hy, T.open_target, ht, ?_, fun ζ v h h' => hv.separated ζ v h.1 h'.1⟩,
    fun ζ v h => hact ζ v h.1⟩
  · intro ζ u h
    refine ⟨hu.invariant ζ h.1, show F (act ζ u) ∈ V from ?_⟩
    rw [hact ζ u h.1]
    exact hv.invariant (φ ζ) h.2
  · intro η v h
    obtain ⟨ζ, rfl⟩ := φ.surjective η
    refine ⟨hv.invariant (φ ζ) h.1, show G (act (φ ζ) v) ∈ U from ?_⟩
    rw [hact' ζ v h.1 h.2]
    exact hu.invariant ζ h.2

end Abstract

end UniformSkoda.Orbifold
