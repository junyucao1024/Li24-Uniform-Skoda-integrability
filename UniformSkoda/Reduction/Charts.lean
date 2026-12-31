module

public import UniformSkoda.Reduction.Etale

/-!
# Complex charts on algebraic étale neighbourhoods

Given a holomorphic chart of complex points of the base, the algebraic
étale lifting lemma supplies a chart of complex points of the source.
The defining equation for a degeneration can then be pulled back in
these very coordinates.
-/

public section

open Filter Set
open scoped Topology

namespace UniformSkoda.Reduction

/-- Restrict local inverses to an open partial homeomorphism. The
predicates allow other simultaneous neighbourhood conditions. -/
theorem chart_of_eventual_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {x : X} {y : Y} {P : X → Prop} {Q : Y → Prop}
    (he : f x = y)
    (hf : ∀ᶠ z in 𝓝 x, P z ∧ ContinuousAt f z ∧ g (f z) = z)
    (hg : ∀ᶠ w in 𝓝 y, Q w ∧ ContinuousAt g w ∧ f (g w) = w) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ (e : X → Y) = f ∧
      (e.symm : Y → X) = g ∧ (∀ z ∈ e.source, P z) ∧ ∀ w ∈ e.target, Q w := by
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp hf
  obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.mp hg
  have hcf : ContinuousOn f U := fun _ hz => (hU hz).2.1.continuousWithinAt
  have hcg : ContinuousOn g V := fun _ hw => (hV hw).2.1.continuousWithinAt
  let e : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := U ∩ f ⁻¹' V
      target := V ∩ g ⁻¹' U
      map_source' := fun z hz => ⟨hz.2, show g (f z) ∈ U by rw [(hU hz.1).2.2]; exact hz.1⟩
      map_target' := fun w hw => ⟨hw.2, show f (g w) ∈ V by rw [(hV hw.1).2.2]; exact hw.1⟩
      left_inv' := fun _ hz => (hU hz.1).2.2
      right_inv' := fun _ hw => (hV hw.1).2.2
      continuousOn_toFun := hcf.mono inter_subset_left
      continuousOn_invFun := hcg.mono inter_subset_left
      open_source := hcf.isOpen_inter_preimage hUo hVo
      open_target := hcg.isOpen_inter_preimage hVo hUo }
  exact ⟨e, ⟨hxU, show f x ∈ V by rw [he]; exact hyV⟩, rfl, rfl, fun _ hz => (hU hz.1).1,
    fun _ hw => (hV hw.1).1⟩

namespace ComplexPoint

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra R S] [IsScalarTower ℂ R S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- An étale lift of a holomorphic chart. The inverse is the composition
of the algebraic map with the inverse of the given chart. In particular
the base function in the new chart is the old one, without any changes
of parameter. -/
theorem exists_etale_chart [Algebra.FinitePresentation R S]
    (p : ComplexPoint S) [Algebra.IsEtaleAt R (RingHom.ker p.toRingHom)]
    (a : OpenPartialHomeomorph E (ComplexPoint R)) {x : E}
    (hx : x ∈ a.source) (hp : a x = restrict R p)
    (ha : ∀ z ∈ a.source, HolomorphicAt (a : E → ComplexPoint R) z) :
    ∃ e : OpenPartialHomeomorph E (ComplexPoint S),
      x ∈ e.source ∧ e x = p ∧ e.source ⊆ a.source ∧
      (∀ z ∈ e.source, HolomorphicAt (e : E → ComplexPoint S) z) ∧
      (∀ z ∈ e.source, restrict R (e z) = a z) ∧
      (∀ q ∈ e.target, restrict R q ∈ a.target) ∧
      ∀ q, e.symm q = a.symm (restrict R q) := by
  have hax : ∀ᶠ z in 𝓝 x, HolomorphicAt (a : E → ComplexPoint R) z :=
    (a.open_source.eventually_mem hx).mono ha
  obtain ⟨b, hb, hhol, huniq⟩ := exists_etale_lift p hax hp
  let g : ComplexPoint S → E := fun q => a.symm (restrict R q)
  have hf : ∀ᶠ z in 𝓝 x,
      (z ∈ a.source ∧ HolomorphicAt b z ∧ restrict R (b z) = a z) ∧
      ContinuousAt b z ∧ g (b z) = z := by
    filter_upwards [hhol, a.open_source.eventually_mem hx] with z hz hz'
    exact ⟨⟨hz', hz⟩, hz.1.continuousAt, by simp only [g, hz.2, a.left_inv hz']⟩
  have hpt : restrict R p ∈ a.target := hp ▸ a.map_source hx
  have hgc {q : ComplexPoint S} (hq : restrict R q ∈ a.target) : ContinuousAt g q :=
    (a.symm.continuousAt hq).comp continuous_restrict.continuousAt
  have hgp : g p = x := by simp only [g, ← hp, a.left_inv hx]
  have ht : Tendsto (fun q => (g q, q)) (𝓝 p) (𝓝 (x, p)) := by
    simpa only [hgp, id_eq] using (hgc hpt).tendsto.prodMk_nhds (tendsto_id (x := 𝓝 p))
  have hg : ∀ᶠ q in 𝓝 p, restrict R q ∈ a.target ∧ ContinuousAt g q ∧ b (g q) = q := by
    filter_upwards [ht.eventually huniq,
      (continuous_restrict.tendsto p).eventually (a.open_target.eventually_mem hpt)] with q hq hq'
    exact ⟨hq', hgc hq', hq (a.right_inv hq').symm⟩
  obtain ⟨e, hx', he, he', hsrc, htgt⟩ := chart_of_eventual_inverse hb hf hg
  refine ⟨e, hx', he ▸ hb, fun _ hz => (hsrc _ hz).1, ?_,
    fun z hz => by rw [he]; exact (hsrc z hz).2.2, htgt, fun q => by rw [he']⟩
  rw [he]
  exact fun z hz => (hsrc z hz).2.1

end ComplexPoint

end UniformSkoda.Reduction
