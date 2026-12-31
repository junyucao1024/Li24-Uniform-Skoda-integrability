module

public import UniformSkoda.Reduction.Reindex
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Centred holomorphic unit polydiscs

In §3.2 the proper modification first gives a monomial equation with a
holomorphic unit. Centre the chart, absorb the unit, and rescale. The
resulting chart has target the unit polydisc of §2 and one constant
coefficient. Positive integral multiplicities are retained.
-/

public section

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {t : M → ℂ} {x : M} {p q d : ℕ}

private theorem resize_chart (f : OpenPartialHomeomorph (Ambient p q) M)
    (hf : (0 : Ambient p q) ∈ f.source) (hf0 : f 0 = x) (m : Option (Fin p) → ℕ)
    (h : ∀ᶠ z in 𝓝 (0 : Ambient p q),
      ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω f z ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω f.symm (f z) ∧
      t (f z) = ∏ i, z.1 i ^ m i) :
    ∃ e : OpenPartialHomeomorph M (Ambient p q),
      x ∈ e.source ∧ e x = 0 ∧ e.target = ball 0 1 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω e e.source ∧
      ContMDiffOn 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω e.symm e.target ∧
      ∃ a : ℂ, a ≠ 0 ∧ ∀ z ∈ ball (0 : Ambient p q) 1, t (e.symm z) = a * ∏ i, z.1 i ^ m i := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (h.and (f.open_source.eventually_mem hf))
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let L : Ambient p q ≃L[ℂ] Ambient p q :=
    (LinearEquiv.smulOfUnit (Units.mk0 (r : ℂ) hr')).toContinuousLinearEquiv
  have hL (z : Ambient p q) (hz : z ∈ ball 0 1) : L z ∈ ball 0 r := by
    change (r : ℂ) • z ∈ ball (0 : Ambient p q) r
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr).trans_eq (mul_one r)
  let g := (L.toHomeomorph.toOpenPartialHomeomorph.trans f).restrOpen (ball 0 1) isOpen_ball
  have hg : g.source = ball 0 1 :=
    Set.Subset.antisymm (fun _ hz => hz.2)
      (fun z hz => ⟨⟨trivial, (hball (hL z hz)).2⟩, hz⟩)
  have hg0 : g 0 = x := by
    change f (L 0) = x
    rwa [map_zero]
  have h0 : 0 ∈ g.source := by rw [hg]; exact mem_ball_self zero_lt_one
  refine ⟨g.symm, hg0 ▸ g.map_source h0, ?_, hg, ?_, ?_, ∏ i, (r : ℂ) ^ m i, ?_, ?_⟩
  · rw [← hg0, g.left_inv h0]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := g.surjOn hy
    rw [hg] at hz
    exact ((L.symm.contDiff.contDiffAt.contMDiffAt).comp (f (L z))
      (hball (hL z hz)).1.2.1).contMDiffWithinAt
  · intro z hz
    change z ∈ g.source at hz
    rw [hg] at hz
    exact (((hball (hL z hz)).1.1).comp z L.contDiff.contDiffAt.contMDiffAt).contMDiffWithinAt
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hr'
  · intro z hz
    change t (f (L z)) = _
    rw [(hball (hL z hz)).1.2.2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_pow (r : ℂ) (z.1 i) (m i)

private theorem absorb_in_chart (f : OpenPartialHomeomorph (Ambient p q) M)
    (hf : 0 ∈ f.source) (hf0 : f 0 = x)
    (ha : ∀ z ∈ f.source, ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω f z)
    (hb : ∀ y ∈ f.target, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω f.symm y)
    {m : Option (Fin p) → ℕ} (hm : 0 < m none)
    {u : Ambient p q → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (ht : ∀ᶠ z in 𝓝 (0 : Ambient p q), t (f z) = u z * ∏ i, z.1 i ^ m i) :
    ∃ e : OpenPartialHomeomorph M (Ambient p q),
      x ∈ e.source ∧ e x = 0 ∧ e.target = ball 0 1 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω e e.source ∧
      ContMDiffOn 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω e.symm e.target ∧
      ∃ a : ℂ, a ≠ 0 ∧ ∀ z ∈ ball (0 : Ambient p q) 1, t (e.symm z) = a * ∏ i, z.1 i ^ m i := by
  obtain ⟨g, hg, hg0, hgA, hgB, hgt⟩ := remove_unit (t := t ∘ f) hm hu hu0 ht
  have htend : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hgA.continuousAt.tendsto
  apply resize_chart (g.trans f) ⟨hg, show g 0 ∈ f.source by rwa [hg0]⟩ (by change f (g 0) = x; rwa [hg0]) m
  filter_upwards [hgA.eventually_analyticAt, htend.eventually hgB.eventually_analyticAt,
    htend (f.open_source.mem_nhds hf), hgt] with z hA hB hzf hz
  refine ⟨(ha _ hzf).comp z hA.contDiffAt.contMDiffAt, ?_, hz⟩
  exact hB.contDiffAt.contMDiffAt.comp_of_eq (hb _ (f.map_source hzf)) (f.left_inv hzf)

/-- A centred chart over the unit ball, starting with a monomial equation
in any maximal analytic chart. The exponent at each branch through `x` is
strictly positive, and the constant can depend on the chart. -/
theorem centered_monomial_chart (ψ : E ≃L[ℂ] (Fin d → ℂ))
    (e : OpenPartialHomeomorph M E) (he : e ∈ maximalAtlas 𝓘(ℂ, E) ω M)
    (hx : x ∈ e.source) (ht : t x = 0)
    (β : Fin d → ℕ) (u : M → ℂ)
    (hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u x) (hu0 : u x ≠ 0)
    (hform : ∀ᶠ y in 𝓝 x, t y = u y * ∏ i, ψ (e y) i ^ β i) :
    ∃ p q : ℕ, p + q + 1 = d ∧ ∃ e : OpenPartialHomeomorph M (Ambient p q),
      x ∈ e.source ∧ e x = 0 ∧ e.target = ball 0 1 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω e e.source ∧
      ContMDiffOn 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω e.symm e.target ∧
      ∃ (a : ℂ) (m : Option (Fin p) → ℕ), a ≠ 0 ∧ (∀ i, 0 < m i) ∧
        ∀ z ∈ ball (0 : Ambient p q) 1, t (e.symm z) = a * ∏ i, z.1 i ^ m i := by
  have hz : ∏ i, ψ (e x) i ^ β i = 0 :=
    (mul_eq_zero.mp (hform.self_of_nhds.symm.trans ht)).resolve_left hu0
  obtain ⟨p, q, hpq, L, m, U, hm, hU, hU0, hprod⟩ := reindex_monomial (ψ (e x)) β hz
  let B := L.trans ψ.symm
  let H := B.toHomeomorph.trans (Homeomorph.addRight (e x))
  let f := H.toOpenPartialHomeomorph.trans e.symm
  have hH : H 0 = e x := by
    change B 0 + e x = e x
    rw [map_zero, zero_add]
  have hA : ContDiff ℂ ω H := B.contDiff.add contDiff_const
  have hB : ContDiff ℂ ω H.symm :=
    B.symm.contDiff.comp (contDiff_id.add contDiff_const)
  have hf : 0 ∈ f.source :=
    ⟨trivial, show H 0 ∈ e.target by rw [hH]; exact e.map_source hx⟩
  have hf0 : f 0 = x := by
    change e.symm (H 0) = x
    rw [hH, e.left_inv hx]
  have ha (z : Ambient p q) (hz : z ∈ f.source) :
      ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω f z :=
    (contMDiffAt_symm_of_mem_maximalAtlas he hz.2).comp z hA.contDiffAt.contMDiffAt
  have hb (y : M) (hy : y ∈ f.target) :
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω f.symm y :=
    hB.contDiffAt.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas he hy.1)
  have hunit : AnalyticAt ℂ (fun z => u (f z) * U z) 0 :=
    (hu.comp_of_eq (ha 0 hf) hf0).contDiffAt.analyticAt.fun_mul hU
  have hn : u (f 0) * U 0 ≠ 0 := mul_ne_zero (by rwa [hf0]) hU0
  have hlim : Tendsto f (𝓝 0) (𝓝 x) := hf0 ▸ (ha 0 hf).continuousAt.tendsto
  have hformula : ∀ᶠ z in 𝓝 (0 : Ambient p q),
      t (f z) = (u (f z) * U z) * ∏ i, z.1 i ^ m i := by
    filter_upwards [hlim.eventually hform, f.open_source.eventually_mem hf] with z h hz
    have hez : ψ (e (f z)) = L z + ψ (e x) := by
      change ψ (e (e.symm (H z))) = _
      rw [e.right_inv (show H z ∈ e.target from hz.2)]
      change ψ (ψ.symm (L z) + e x) = _
      rw [map_add, ψ.apply_symm_apply]
    rw [h, hez]
    simp only [Pi.add_apply, hprod, mul_assoc]
  obtain ⟨e', hex, hex0, het, heA, heB, a, ha', ht'⟩ :=
    absorb_in_chart f hf hf0 ha hb (hm none) hunit hn hformula
  exact ⟨p, q, hpq, e', hex, hex0, het, heA, heB, a, m, ha', hm, ht'⟩

end UniformSkoda.Reduction
