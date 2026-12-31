module

public import UniformSkoda.Transport
public import UniformSkoda.IndependentDomain

/-!
# Descent from an explicit comparison of sections

Li, §3.2. Local holomorphic frames give a continuous relative potential
on the nearby fibres. To descend continuity through the possibly many-to-one
charts, we cover a fibre by finitely many images of compact angular boxes.
The pointwise section expansions then bound the potential uniformly in the
logarithmic scale. This form of transport has no continuity or growth
assumption on the relative potential.
-/

public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology

namespace UniformSkoda

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : FSFamily Y} {M : Model X} {τ : ℂ} {F : X → Y} {ψ : X → ℝ}

namespace FSFamily

/-- Local representatives in a common frame for the polarization. The
chart metric is represented by `w`, the original one by `v`. The exponent
`N` and coefficient bound `B` refer to the source parameter `τ`. -/
@[expose] def ComparesBySections (A : FSFamily Y) (M : Model X) (τ : ℂ) (F : X → Y)
    (ψ : X → ℝ) (j n N : ℕ) (B : ℝ) : Prop :=
  ∀ c ∈ M.atlas, ∀ z ∈ tube c.p c.q (c.length τ),
    ∃ U : Set (LogSpace c.p c.q), IsOpen U ∧ z ∈ U ∧ U ⊆ tube c.p c.q (c.length τ) ∧
      ∃ v w, A.HomogeneousLift (F ∘ c.lift τ) U v ∧
        DifferentiableOn ℂ (w : LogSpace c.p c.q → Fin j → ℂ) U ∧
        ∀ a ∈ U, w a ≠ 0 ∧
          c.pot (logParam (τ / c.a) a) = fsPotential n (w a) ∧
          ψ (c.lift τ a) = fsPotential A.m (v a) - fsPotential n (w a) ∧
          SectionComparison τ N B A.m n (v a) (w a)

variable {j n N : ℕ} {B : ℝ}

theorem ComparesBySections.compares (h : A.ComparesBySections M τ F ψ j n N B) :
    A.Compares M τ F ψ := by
  intro c hc z hz
  obtain ⟨U, ho, hu, hs, v, w, hv, _, he⟩ := h c hc z hz
  refine ⟨U, ho, hu, hs, v, hv, ?_⟩
  intro a ha
  rw [(he a ha).2.2.1, (he a ha).2.1, sub_add_cancel]

theorem Compares.continuousOn_chart (h : A.Compares M τ F ψ) (hτ : τ ≠ 0)
    {c : Chart X} (hc : c ∈ M.atlas) :
    ContinuousOn (ψ ∘ c.lift τ) (tube c.p c.q (c.length τ)) := by
  intro z hz
  obtain ⟨U, ho, hu, hs, v, hv, he⟩ := h c hc z hz
  have hf := continuousOn_fsPotential hv.1.continuousOn (fun a ha => (hv.2 a ha).choose) A.m
  have hp : ContinuousOn (fun a => c.pot (logParam (τ / c.a) a)) U :=
    c.pot_cont.comp (continuous_logParam _).continuousOn (fun _ ha =>
      ball_subset_closedBall (logParam_mem_ball (div_ne_zero hτ c.a_ne) (hs ha)))
  have hψ : ContinuousOn (ψ ∘ c.lift τ) U := (hf.sub hp).congr fun a ha => by
    simp only [Function.comp_apply, Pi.sub_apply, he a ha, add_sub_cancel_right]
  exact (hψ.continuousAt (ho.mem_nhds hu)).continuousWithinAt

/-- Continuity descends through the compact chart cover. Choice of an
inverse or of a continuous branch of logarithms is unnecessary. -/
theorem Compares.continuousOn [T2Space X] (h : A.Compares M τ F ψ) (hτ : τ ≠ 0)
    {s : Finset (Chart X)} (hs : ∀ c ∈ s, c ∈ M.atlas)
    (hcov : M.fibre τ ⊆ ⋃ c ∈ s, c.core) : ContinuousOn ψ (M.fibre τ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro V hV
  have hcl : IsClosed (M.fibre τ ∩ ψ ⁻¹' V) := by
    have he : M.fibre τ = ⋃ c ∈ s, M.fibre τ ∩ c.core := by
      rw [← inter_iUnion₂]
      exact (inter_eq_left.mpr hcov).symm
    rw [he, iUnion₂_inter]
    apply isClosed_biUnion_finset
    intro c hc
    have hi := innerBox_subset_tube c.p c.q (c.length τ)
    have hk := isCompact_innerBox c.p c.q (c.length τ)
    have hcomp := (h.continuousOn_chart hτ (hs c hc)).mono hi
    rw [M.core_eq_image (hs c hc) hτ, ← image_inter_preimage]
    exact ((hk.of_isClosed_subset (hcomp.preimage_isClosed_of_isClosed hk.isClosed hV)
      inter_subset_left).image_of_continuousOn
        ((c.continuousOn_lift hτ).mono (inter_subset_left.trans hi))).isClosed
  have he : (M.fibre τ).domRestrict ψ ⁻¹' V =
      (Subtype.val : M.fibre τ → X) ⁻¹' (M.fibre τ ∩ ψ ⁻¹' V) := by
    ext x
    exact (and_iff_right x.property).symm
  rw [he]
  exact hcl.preimage_val

/-- The estimate is obtained from the finite section expansions, uniformly
over every point of the fibre and all choices of local frame. -/
theorem eventually_section_bound {F : ℂ → X → Y} {ψ : ℂ → X → ℝ} (hn : 0 < n)
    (h : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.ComparesBySections M τ (F τ) (ψ τ) j n N B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∀ x ∈ M.fibre τ, |ψ τ x| ≤ K * logLength τ := by
  obtain ⟨K, hK, hb⟩ := fsPotential_comparison (Fin A.n) (Fin j) N B A.m_pos hn
  obtain ⟨s, hs, hcov⟩ := M.finite_cover
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, hcov, self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_ge_atTop 1)] with τ hτ hcovτ hτ₀ hL
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcovτ hx)
  have hxc' : x ∈ M.fibre τ ∩ c.core := ⟨hx, hxc⟩
  rw [M.core_eq_image (hs c hc) hτ₀] at hxc'
  obtain ⟨z, hz, rfl⟩ := hxc'
  obtain ⟨U, _, hu, _, v, w, hv, _, he⟩ :=
    hτ c (hs c hc) z (innerBox_subset_tube _ _ _ hz)
  rw [(he z hu).2.2.1]
  exact hb τ hτ₀ hL (v z) (w z) (hv.2 z hu).choose (he z hu).1 (he z hu).2.2.2

end FSFamily

/-- The section criterion suffices for the metric part of §3.2. The fibre
surjections and measure identities are still explicit geometric inputs. -/
theorem Model.HasSkodaEstimate.transport_sections [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ℂ → Measure X} {ν : ℂ → Measure Y} {F : ℂ → X → Y} {ψ : ℂ → X → ℝ}
    {d j n N : ℕ} {B : ℝ} (h : M.HasSkodaEstimate μ) (hd : 0 < d) (hn : 0 < n)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.FibreMap M τ d (F τ) (μ τ) (ν (τ ^ d)))
    (hs : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.ComparesBySections M τ (F τ) (ψ τ) j n N B) :
    A.HasSkodaEstimate ν := by
  obtain ⟨K, _, hb⟩ := FSFamily.eventually_section_bound hn hs
  obtain ⟨s, hatlas, hcov⟩ := M.finite_cover
  refine h.transport hd hF (hs.mono fun _ ht => ht.compares) ?_ hb
  filter_upwards [hs, hcov, self_mem_nhdsWithin] with τ hτ hcovτ hτ₀
  exact hτ.compares.continuousOn hτ₀ hatlas hcovτ

end UniformSkoda
