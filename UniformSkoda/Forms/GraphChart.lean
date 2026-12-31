module

public import UniformSkoda.Forms.GraphChartData
public import UniformSkoda.WeightedBasePartial

/-!
# Gluing the graph definition of the fibre volume

Li §1, (1)–(2). Straightening the independent coordinates preserves
Lebesgue measure. The chart formula in a fixed model space therefore
agrees with the integral on every graph in `CanonicalForm.IsVolumeAt`.
The covering and transition conditions on these charts then give the
unique unnormalized volume on a compact fibre.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace UniformSkoda

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n : ℕ} {s : ℂ}

namespace GraphChart

variable (D : GraphChart M S t n s)

theorem continuousOn_basePartial :
    ContinuousOn (basePartial (fun y : S => t y) D.f) D.V := by
  let F : Ambient D.p D.q → ℂ := (fun y : S => t y) ∘ D.f
  have hF : ContDiffOn ℂ ω F D.V := D.analytic
  have hd : ContinuousOn (fderiv ℂ F) D.V :=
    (hF.fderiv_of_isOpen D.isOpen_V (m := 0) (by simp)).continuousOn
  refine (hd.clm_apply (continuousOn_const (c := (Pi.single none 1, 0)))).congr ?_
  exact fun w hw => basePartial_eq_fderiv
    ((hF.contDiffAt (D.isOpen_V.mem_nhds hw)).analyticAt.differentiableAt)

variable (Ω : CanonicalForm M S t (n + 1))

theorem continuousOn_relative : ContinuousOn (D.relative Ω) D.U := by
  have hc := Ω.continuousOn_coefficient D.dim_succ D.isOpen_V D.param D.analytic.continuousOn
  exact (hc.comp D.diff.continuousOn D.maps).div
    (D.continuousOn_basePartial.comp D.diff.continuousOn D.maps) D.partial_ne

/-- The common coordinate space of all graphs has complex dimension
`n`. Flattening only reorders independent coordinates. -/
@[expose] def toVolumeChart : VolumeChart S n where
  U := (flatten D.dim).symm ⁻¹' D.U
  isOpen := D.isOpen_U.preimage (flatten D.dim).symm.continuous
  map := D.f ∘ D.σ ∘ (flatten D.dim).symm
  continuous := D.continuousOn_graph.comp (flatten D.dim).symm.continuous.continuousOn
    (mapsTo_preimage _ _)
  inj := D.injOn_graph.comp (flatten D.dim).symm.injective.injOn (mapsTo_preimage _ _)
  g := D.relative Ω ∘ (flatten D.dim).symm
  continuous_g := (D.continuousOn_relative Ω).comp (flatten D.dim).symm.continuous.continuousOn
    (mapsTo_preimage _ _)
  ne := fun _ hz => D.relative_ne Ω hz

theorem toVolumeChart_maps :
    MapsTo (D.toVolumeChart Ω).map (D.toVolumeChart Ω).U ((fun y : S => t y) ⁻¹' {s}) :=
  fun _ hz => D.base _ hz

theorem toVolumeChart_target : (D.toVolumeChart Ω).target = (D.f ∘ D.σ) '' D.U := by
  change ((D.f ∘ D.σ) ∘ (flatten D.dim).symm) '' ((flatten D.dim).symm ⁻¹' D.U) = _
  rw [image_comp, (flatten D.dim).symm.surjective.image_preimage]

/-- Removing the flattening in the graph integral introduces no factor. -/
theorem toVolumeChart_lintegral (h : S → ℝ≥0∞) :
    (∫⁻ z in (D.toVolumeChart Ω).U,
      ENNReal.ofReal (‖(D.toVolumeChart Ω).g z‖ ^ 2) * h ((D.toVolumeChart Ω).map z)) =
    ∫⁻ z in D.U, ENNReal.ofReal (‖D.relative Ω z‖ ^ 2) * h (D.f (D.σ z)) :=
  (measurePreserving_flatten_symm D.dim).setLIntegral_comp_preimage_emb
    (flatten D.dim).symm.toHomeomorph.measurableEmbedding
    (fun z => ENNReal.ofReal (‖D.relative Ω z‖ ^ 2) * h (D.f (D.σ z))) D.U

end GraphChart

namespace CanonicalForm

variable [MeasurableSpace S] [BorelSpace S] (Ω : CanonicalForm M S t (n + 1))

/-- Exact equivalence between the graph tests and the atlas formulation
of the unnormalized measure in (2). -/
theorem isVolumeAt_iff (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) {μ : Measure S} :
    Ω.IsVolumeAt s μ ↔ VolumeChart.IsVolume ((fun y : S => t y) ⁻¹' {s})
      (range fun D : GraphChart M S t n s => D.toVolumeChart Ω) μ := by
  constructor
  · rintro ⟨hs, hvol⟩
    refine ⟨hs, ?_⟩
    rintro _ ⟨D, rfl⟩ V hV hsub f hf
    refine lintegral_image_injective_patch (D.toVolumeChart Ω).isOpen.measurableSet
      (D.toVolumeChart Ω).measurableEmbedding ?_ hV hsub f hf
    intro k hk
    rw [← VolumeChart.target, D.toVolumeChart_target, D.toVolumeChart_lintegral]
    exact hvol D.dim_succ D.f D.V D.isOpen_V D.inj D.param D.U D.isOpen_U D.σ D.diff
      D.maps D.proj D.base D.partial_ne k hk
  · intro hvol
    refine ⟨hvol.support, ?_⟩
    intro p q h f V hV hinj hp U hU σ hd hm hproj hbase hne k hk
    let D : GraphChart M S t n s := ⟨p, q, Nat.succ.inj h, f, V, hV, hinj, hp,
      contDiffOn_parametrized_base ht hp, U, hU, σ, hd, hm, hproj, hbase, hne⟩
    have H := hvol.integral (D.toVolumeChart Ω) ⟨D, rfl⟩ (D.toVolumeChart Ω).U
      (D.toVolumeChart Ω).isOpen.measurableSet (Subset.refl _) k hk
    rw [← VolumeChart.target, D.toVolumeChart_target, D.toVolumeChart_lintegral] at H
    exact H

/-- Existence and uniqueness on a compact fibre, once the graph
parametrizations are shown to be an atlas with compatible transitions. -/
theorem exists_volumeAt (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) {s : ℂ}
    (hK : IsCompact ((fun y : S => t y) ⁻¹' {s}))
    (h : VolumeChart.Atlas ((fun y : S => t y) ⁻¹' {s})
      (range fun D : GraphChart M S t n s => D.toVolumeChart Ω)) :
    ∃! μ : Measure S, Ω.IsVolumeAt s μ := by
  simp_rw [Ω.isVolumeAt_iff ht]
  exact h.existsUnique_volume hK

theorem IsVolumeAt.mass {Ω : CanonicalForm M S t (n + 1)} {μ : Measure S}
    (hμ : Ω.IsVolumeAt s μ) (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hK : IsCompact ((fun y : S => t y) ⁻¹' {s}))
    (h : VolumeChart.Atlas ((fun y : S => t y) ⁻¹' {s})
      (range fun D : GraphChart M S t n s => D.toVolumeChart Ω))
    (hne : ((fun y : S => t y) ⁻¹' {s}).Nonempty) : 0 < μ univ ∧ μ univ < ⊤ :=
  ((Ω.isVolumeAt_iff ht).mp hμ).mass h hK hne

end CanonicalForm
end UniformSkoda
