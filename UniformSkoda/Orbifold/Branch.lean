module

public import UniformSkoda.Orbifold.Germ

/-!
# The same branch in two normal crossings charts

On the smooth modification the transition is a local biholomorphism.
The previous division argument identifies the branch corresponding to
a given vanishing coordinate. Move to a nearby point of that branch
off all other components, where the order of the parameter recovers
its multiplicity. This proves equality of the Kummer exponents needed
for the lift across a crossing.
-/

public section
noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace UniformSkoda.Orbifold

open Reduction

variable {X : Type*} [TopologicalSpace X] {π : X → ℂ} {s : Set (MonomialChart π)}
    {a b : MonomialChart π} {x : Ambient a.c.p a.c.q} {y : Ambient b.c.p b.c.q}

section Change

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] {n : ℕ}

/-- Holomorphicity of an ordinary change of monomial coordinates. -/
theorem old_change (h : ∀ c ∈ s, AnalyticChart E n c)
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1)
    (he : a.c.map x = b.c.map y) :
    ∃ f : Ambient a.c.p a.c.q → Ambient b.c.p b.c.q, AnalyticAt ℂ f x ∧ f x = y ∧
      ∀ᶠ w in 𝓝 x, w ∈ ball 0 1 ∧ f w ∈ ball 0 1 ∧ a.c.map w = b.c.map (f w) := by
  obtain ⟨f, hf, hxy, hm⟩ := compatible_of_analytic h a ha b hb x hx y hy he
  have ht : Tendsto f (𝓝 x) (𝓝 y) := hxy ▸ hf.continuousAt.tendsto
  refine ⟨f, ?_, hxy, (isOpen_ball.eventually_mem hx).and
    ((ht.eventually (isOpen_ball.eventually_mem hy)).and hm)⟩
  have hd := (h a ha).2.1.contMDiffAt (isOpen_ball.mem_nhds hx)
  obtain ⟨g, hg, hgf⟩ := (h b hb).2.2 y hy
  apply (hg.comp_of_eq hd he).contDiffAt.analyticAt.congr
  filter_upwards [ht.eventually hgf, hm] with w hw hmw
  rw [Function.comp_apply, hmw, hw]

end Change

private theorem order_single {i : Option (Fin a.c.p)} (hi : x.1 i = 0)
    (hn : ¬ ∃ j k, j ≠ k ∧ x.1 j = 0 ∧ x.1 k = 0) :
    a.order x = a.m i := by
  rw [MonomialChart.order, Finset.sum_eq_single i]
  · simp [hi]
  · exact fun j _ hji => ite_eq_right fun hj => hn ⟨j, i, hji, hj, hi⟩
  · simp

/-- Nearby smooth points on a given branch detect its multiplicity
even at the intersection with the other branches. -/
theorem multiplicity_eq (h : MonomialChart.Compatible s)
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ ball 0 1)
    {i : Option (Fin a.c.p)} {j : Option (Fin b.c.p)} (hi : x.1 i = 0)
    {f : Ambient a.c.p a.c.q → Ambient b.c.p b.c.q}
    (hm : ∀ᶠ w in 𝓝 x, w ∈ ball 0 1 ∧ f w ∈ ball 0 1 ∧ a.c.map w = b.c.map (f w))
    (hj : ∀ᶠ w in 𝓝 x, w.1 i = 0 → (f w).1 j = 0) :
    a.m i = b.m j := by
  have ht : Tendsto (cut i) (𝓝 x) (𝓝 x) := by
    simpa only [cut_self hi] using (analyticAt_cut i x).continuousAt.tendsto
  obtain ⟨z, ⟨⟨hz, hfz, he⟩, hzero⟩, hn⟩ := mem_closure_iff_nhds.mp
    (Branches.subset_closure_punctured hx) _ (ht.eventually (hm.and hj))
  have hi' : (cut i z).1 i = 0 := by simp [cut]
  have hu (l) (hl : (cut i z).1 l = 0) : l = i := by
    by_contra hli
    exact hn.2 l (by simpa only [cut, Function.update_of_ne hli] using hl)
  have hm' := MonomialChart.order_eq h ha hb hz hfz he
  have hs : ¬ ∃ l k, l ≠ k ∧ (cut i z).1 l = 0 ∧ (cut i z).1 k = 0 := by
    rintro ⟨l, k, hlk, hl, hk⟩
    exact hlk ((hu l hl).trans (hu k hk).symm)
  have hs' : a.c.map (cut i z) ∉ MonomialChart.crossings s :=
    (MonomialChart.mem_crossings_iff h ha hz).not.mpr hs
  rw [he, MonomialChart.mem_crossings_iff h hb hfz] at hs'
  exact (order_single (a := a) hi' hs).symm.trans (hm'.trans (order_single (a := b) (hzero hi') hs'))

section Correspondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] {n : ℕ}

/-- Every vanishing target coordinate is a source coordinate of equal
multiplicity times a holomorphic unit. -/
theorem change_branches (h : ∀ c ∈ s, AnalyticChart E n c)
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1)
    (he : a.c.map x = b.c.map y)
    {f : Ambient a.c.p a.c.q → Ambient b.c.p b.c.q} (hf : AnalyticAt ℂ f x)
    (hxy : f x = y)
    (hm : ∀ᶠ w in 𝓝 x, w ∈ ball 0 1 ∧ f w ∈ ball 0 1 ∧ a.c.map w = b.c.map (f w))
    {j : Option (Fin b.c.p)} (hj : y.1 j = 0) :
    ∃ (i : Option (Fin a.c.p)) (u : Ambient a.c.p a.c.q → ℂ),
      a.m i = b.m j ∧ x.1 i = 0 ∧ AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
      ∀ᶠ w in 𝓝 x, (f w).1 j = w.1 i * u w := by
  obtain ⟨g, hg, _, hn⟩ := old_change h hb ha hy hx he.symm
  have ht : Tendsto f (𝓝 x) (𝓝 y) := hxy ▸ hf.continuousAt.tendsto
  have hgf : ∀ᶠ w in 𝓝 x, g (f w) = w := by
    filter_upwards [hm, ht.eventually hn] with w hw hw'
    exact a.inj hw'.2.1 hw.1 (hw'.2.2.symm.trans hw.2.2.symm)
  have h' : ∀ᶠ v in 𝓝 y, v.1 j = 0 → ∃ i, (g v).1 i = 0 := by
    filter_upwards [hn] with v hv h0
    apply (a.central_iff hv.2.1).mp
    rw [← hv.2.2]
    exact (b.central_iff hv.1).mpr ⟨j, h0⟩
  obtain ⟨i, u, hi, hu, hu0, heq⟩ := exists_unit_of_inverse hf hg hxy hgf hj h'
  refine ⟨i, u, multiplicity_eq (compatible_of_analytic h) ha hb hx hi hm ?_, hi, hu, hu0, heq⟩
  filter_upwards [heq] with w hw hw'
  rw [hw, hw', zero_mul]

end Correspondence

end UniformSkoda.Orbifold
