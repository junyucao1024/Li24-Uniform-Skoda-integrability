module

public import UniformSkoda.Snc.Cover
public import UniformSkoda.Snc.StrataAtlas

/-!
# Li's Theorem 2.9 with the measure tests on the tubular strata

For each central intersection choose finitely many fixed coordinate
patches with exactly its labels. Formula (4) is tested only on the
part of each smaller patch inside that intersection's open region.
The radii and the finite collection of charts are chosen before the
weights, measures and normalized potentials.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ}

namespace Family

variable {S : Family E X I d} {ρ : Finset I → ℝ}

/-- The part of the smaller chart inside its own quantitative stratum. -/
@[expose] def Polydisc.piece (P : S.Polydisc) (ρ : Finset I → ℝ) : Set X :=
  P.small ∩ S.region ρ P.labels

theorem Polydisc.isOpen_piece (P : S.Polydisc) (ρ : Finset I → ℝ) :
    IsOpen (P.piece ρ) := P.isOpen_small.inter (S.isOpen_region _ _)

/-- Collect the finitely many charts for the different intersections.
A chart is used only on its own stratum, even on overlaps. -/
theorem AdaptedRadii.exists_finite (hρ : S.AdaptedRadii ρ) :
    ∃ s : Finset S.Polydisc, (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ := by
  classical
  let F (J : S.strata) := (hρ.2 J.val J.property).choose
  let s := S.strata.attach.biUnion F
  have hs : ∀ P ∈ s, P.Framed := by
    intro P hP
    obtain ⟨J, _, hm⟩ := Finset.mem_biUnion.mp hP
    exact ((hρ.2 J.val J.property).choose_spec.1 P hm).1
  have hc (J : Finset I) (hJ : J ∈ S.strata) :
      S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ := by
    intro x hx
    obtain ⟨P, hP, hpx⟩ := mem_iUnion₂.mp ((hρ.2 J hJ).choose_spec.2 hx)
    have he := ((hρ.2 J hJ).choose_spec.1 P hP).2
    have hm : P ∈ s := Finset.mem_biUnion.mpr ⟨⟨J, hJ⟩, Finset.mem_attach _ _, hP⟩
    exact mem_iUnion₂.mpr ⟨P, hm, mem_iUnion.mpr ⟨he, hpx, by rwa [he]⟩⟩
  refine ⟨s, hs, hc, ?_⟩
  filter_upwards [S.eventually_region_cover hρ.1] with t ht
  intro x hx
  obtain ⟨J, hJ, hjx⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨P, hp, hm⟩ := mem_iUnion₂.mp (hc J hJ hjx)
  obtain ⟨_, h⟩ := mem_iUnion.mp hm
  exact mem_iUnion₂.mpr ⟨P, hp, h⟩

variable [MeasurableSpace X]

/-- Formula (4) on the intersection of the small chart with its
stratum. The right integral uses ordinary independent variables on
that same set and contains no contribution from neighbouring strata. -/
@[expose] def Polydisc.StratumBound (P : S.Polydisc) (ρ : Finset I → ℝ)
    (a : I → ℝ) (μ : ℂ → Measure X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f : X → ℝ≥0∞, Measurable f →
    (∫⁻ x in S.fibre t ∩ P.piece ρ, f x ∂μ t) ≤
      ENNReal.ofReal (C / logLength t ^ S.exponent a) *
        ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / P.a) z‖ < 1 / ↑(2 : ℕ) ∧
            P.map (cartesianFibre (t / P.a) z) ∈ S.region ρ P.labels},
          independentWeight (t / P.a) (a ∘ P.label) z * polarDensity z *
            f (P.map (cartesianFibre (t / P.a) z))

end Family

variable [MeasurableSpace X] [BorelSpace X]

/-- Li §§2.1, 2.6. One can first fix arbitrarily small tubular radii
and finitely many exact charts covering the regions. A measure bound
only on the indicated local pieces then yields uniform integrability. -/
theorem theorem_2_9_strata (S : Family E X I d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ℂ → Measure X,
        (∀ P ∈ s, P.StratumBound ρ a μ) →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          ∀ u : X → EReal, S.Normalized t u →
            (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨ρ, hρ, hle⟩ := S.exists_adapted_radii hε
  obtain ⟨s, hs, hreg, hcov⟩ := hρ.exists_finite
  refine ⟨ρ, s, fun J => ⟨hρ.1 J, hle J⟩, hs, hreg, hcov, ?_⟩
  intro a ha hz μ hμ
  refine theorem_2_9_cover S a ha hz μ s id hs (fun P _ => P.piece ρ) hcov ?_
  intro P hP
  obtain ⟨C, hC, hb⟩ := hμ P hP
  refine ⟨1/2, C, by norm_num, by norm_num, hC, ?_⟩
  filter_upwards [hb] with t ht
  intro f hf
  refine (ht f hf).trans (mul_le_mul_right (lintegral_mono_set ?_) _)
  intro z hz'
  exact ⟨hz'.1, hz'.2.1.le, ⟨_, mem_ball_zero_iff.mpr hz'.2.1, rfl⟩, hz'.2.2⟩

end UniformSkoda.Snc
