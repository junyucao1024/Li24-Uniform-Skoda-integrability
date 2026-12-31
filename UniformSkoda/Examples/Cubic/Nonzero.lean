module

public import UniformSkoda.Examples.Cubic.Flex
public import UniformSkoda.Examples.MongeAmpere

/-!
# A nonconstant solution of Li 1.4

On the plane cubics the normalized solution is nonzero. Otherwise
the Fubini–Study volume itself would have the graph density of (2).
We use the flex where the third homogeneous coordinate vanishes.
-/

public section
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.TestFunction UniformSkoda.MongeAmpere

namespace UniformSkoda.Examples.Cubic

variable {q : ComplexPoint Base} {t : ℂ}

theorem background_not_canonical
    [ChartedSpace (Space 1) (family.fibre q)] [IsManifold 𝓘(ℂ, Space 1) ω (family.fibre q)]
    [CompactSpace (family.fibre q)]
    (hj : Compatible 1 (Subtype.val : family.fibre q → _))
    {Ω : KahlerForm 1 (family.fibre q)} (hΩ : IsFS Subtype.val 1 t Ω)
    (ht : 0 < logLength t) :
    ¬ ∀ x, CanonicalDensity (chartAt (Space 1) x) Ω.volume := by
  intro h
  obtain ⟨P, hP, h0, -, h2⟩ := exists_zero_z q
  let p : family.fibre q := ⟨P, hP⟩
  let e := chartAt (Space 1) p
  let z := e p
  let f : Space 1 → Vec 3 := lift 0 ∘ Subtype.val ∘ e.symm
  have hp : p ∈ e.source := mem_chart_source _ _
  have hz : z ∈ e.target := e.map_source hp
  have hi : e.symm z = p := e.left_inv hp
  have hpatch : (e.symm z).val ∈ patch 0 := by rw [hi]; exact h0
  have hloc : ∀ᶠ w in 𝓝 z, (e.symm w).val ∈ patch 0 :=
    (continuous_subtypeVal.continuousAt.comp (e.symm.continuousAt hz)).eventually
      ((open_patch 0).eventually_mem hpatch)
  have hnorm : ∀ᶠ w in 𝓝 z, f w 0 = 1 := hloc.mono fun _ hw => lift_self hw
  have hf : OnCubic (q T) f z := by
    refine ⟨(hj.2 p).analytic_lift hj.1 hz 0 hpatch, hnorm, ?_⟩
    filter_upwards [hloc, hnorm] with w hw hw'
    have eq : f w 0 ^ 3 + f w 1 ^ 3 = q T * f w 2 ^ 3 :=
      lift_equation (e.symm w).property hw
    rwa [hw', one_pow] at eq
  have hf2 : f z 2 = 0 := by
    apply not_ne_iff.mp
    intro hne
    have hm := (lift_ne_zero_iff hpatch).mp hne
    rw [hi] at hm
    exact h2 hm
  obtain ⟨c, hc, g, hg, he⟩ := (h p).metric_unit
  apply hf.no_unit hf2 ht hc (hg z hz).1 (hg z hz).2
  let U := e.source ∩ (Subtype.val : family.fibre q → _) ⁻¹' patch 0
  have ho : IsOpen U := e.open_source.inter ((open_patch 0).preimage hj.1)
  have hen : U ⊆ e.source := inter_subset_left
  have hw : MapsTo Subtype.val U (patch 0) := fun _ hy => hy.2
  have hm := hΩ.localMetric hj ho hen hw
  filter_upwards [hloc, e.open_target.eventually_mem hz] with w hw' hw''
  have hmem : e.symm w ∈ U := ⟨e.map_target hw'', hw'⟩
  have heq : hessian (weight Subtype.val 1 t 0 ∘ e.symm) (e (e.symm w)) =
      Ω.metricInChart p (e (e.symm w)) := hm.hessian_eq_metric hmem
  rw [e.right_inv hw''] at heq
  exact (congrArg (fun A => (Matrix.det A).re) heq).trans (he w hw'')

theorem zero_not_solution {μ : Measure (family.fibre q)} {C : ℝ}
    (hb : CalabiYauBound 1 Subtype.val 1 t μ C) (ht : 0 < logLength t) :
    ¬ Equation 1 Subtype.val 1 t μ 0 := by
  intro h
  obtain ⟨-, hT, hK, ha, hi, hj, hd, Ω, he, -⟩ := hb
  have hs := h.solves hj he
  have := hs.probability
  have := nonempty_of_isProbabilityMeasure μ
  apply background_not_canonical hj he ht
  intro x
  have hv := hs.volume_eq
  rw [KahlerForm.perturb_zero] at hv
  rw [hv]
  exact (hd x).smul (isOpen_univ.measure_pos Ω.volume univ_nonempty) (measure_ne_top _ _)

/-- A family with a unique normalized solution that takes both zero
and strictly negative values. The same bound works on all small fibres. -/
theorem nonconstant_solution :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      let q := Point.chart.away t
      ∃ (ν : Measure (ℂ × Projective.Point 3)) (μ : Measure (family.fibre q)),
        (∀ ν', Paper.VolumeAt Point.chart volumeForm t q ν' ↔ ν' = ν) ∧
        NoAtoms (Paper.projectVolume ν) ∧ IsProbabilityMeasure μ ∧
        μ.map Subtype.val = Paper.projectVolume ν ∧
        CalabiYauBound 1 Subtype.val 1 t μ C ∧
        ∃! φ, Equation 1 Subtype.val 1 t μ φ ∧ ∃ x y, φ x = 0 ∧ -C ≤ φ y ∧ φ y < 0 := by
  obtain ⟨δ, C, hδ, hC, h⟩ := uniform_solution
  refine ⟨min δ 1, C, lt_min hδ zero_lt_one, hC, ?_⟩
  intro t ht hmin q
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp hmin
  obtain ⟨ν, μ, hv, hn, hp, he, hb⟩ := h t ht htδ
  obtain ⟨φ, hφ, hu⟩ := hb.1.1
  have hne : φ ≠ 0 := fun h0 => zero_not_solution hb (neg_pos.mpr (Real.log_neg ht ht1))
    (h0 ▸ hφ)
  obtain ⟨x, hx⟩ := hφ.2.1.1
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  exact ⟨ν, μ, hv, hn, hp, he, hb, φ, ⟨hφ, x, y, hx, (abs_le.mp ((hb.1.2 φ hφ).2.1 y)).1,
    lt_of_le_of_ne (hφ.2.1.2 (mem_range_self y)) hy⟩, fun _ h' => hu _ h'.1⟩

end UniformSkoda.Examples.Cubic
