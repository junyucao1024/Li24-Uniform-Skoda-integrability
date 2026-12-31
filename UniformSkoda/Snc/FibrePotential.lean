module

public import UniformSkoda.Snc.Potential
import UniformSkoda.Forms.FSPoleLog

/-!
# Normalized singular potentials and integrals on the fibre itself

For Li §2, Theorem 2.9, keep both the test function and the measure
on the original fibre. Restricting an ambient function preserves and
reflects the holomorphic disc tests. The inclusion is a measurable
embedding, so pushing forward a measure gives the same integrals,
even on a nonmeasurable piece in the density hypothesis.
-/

public section
noncomputable section

open Set MeasureTheory Topology
open scoped Manifold ContDiff ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- The normalized class in Theorem 2.9 on the complex fibre. A disc
with values in the fibre is holomorphic if its composition with the
inclusion in the total space is holomorphic. In each frame we use the
local potential divided by the logarithmic length. -/
@[expose] def FibreNormalized (t : ℂ) (u : S.fibre t → EReal) : Prop :=
  UpperSemicontinuous u ∧ sSup (range u) = 0 ∧
    ∀ V ∈ S.frames, ∀ Ω : Set ℂ, IsOpen Ω → ∀ f : ℂ → S.fibre t,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ f) Ω →
      MapsTo (Subtype.val ∘ f) Ω V.domain →
        CircleSubmeanOn (fun z => u (f z) +
          ((V.pot (f z).val / logLength t : ℝ) : EReal)) Ω

variable {S} {t : ℂ} {u : S.fibre t → EReal} {v : X → EReal}

theorem FibreNormalized.nonpos (hu : S.FibreNormalized t u) (x : S.fibre t) : u x ≤ 0 :=
  (le_sSup (mem_range_self x (f := u))).trans_eq hu.2.1

theorem FibreNormalized.nonempty (hu : S.FibreNormalized t u) : Nonempty (S.fibre t) := by
  by_contra h
  have : IsEmpty (S.fibre t) := not_nonempty_iff.mp h
  have hs := hu.2.1
  rw [range_eq_empty, sSup_empty] at hs
  exact EReal.bot_ne_zero hs

/-- Restricting the function to the fibre preserves the upper
semicontinuity, the supremum and every holomorphic disc test. -/
theorem Normalized.fibreNormalized (hv : S.Normalized t v) :
    S.FibreNormalized t (v ∘ Subtype.val) := by
  refine ⟨upperSemicontinuous_restrict_iff.mpr hv.1, ?_, ?_⟩
  · rw [range_comp, Subtype.range_val]
    exact hv.2.1
  · intro V hV Ω hΩ f hf hm
    exact hv.2.2 V hV Ω hΩ (Subtype.val ∘ f) hf fun z hz => ⟨(f z).property, hm hz⟩

/-- The disc test is independent of the extension of a function off
the fibre. A disc in the total space taking its values in the fibre
on its domain lifts to a fibre-valued map on the complex plane. -/
theorem fibreNormalized_iff :
    S.FibreNormalized t (v ∘ Subtype.val) ↔ S.Normalized t v := by
  refine ⟨fun hu => ?_, Normalized.fibreNormalized⟩
  refine ⟨upperSemicontinuous_restrict_iff.mp hu.1, ?_, ?_⟩
  · simpa only [range_comp, Subtype.range_val] using hu.2.1
  · intro V hV Ω hΩ f hf hm
    have := hu.nonempty
    let g := Function.invFun (Subtype.val : S.fibre t → X) ∘ f
    have he (z) (hz : z ∈ Ω) : (g z).val = f z :=
      Function.invFun_eq ⟨⟨f z, (hm hz).1⟩, rfl⟩
    have hg : MapsTo (Subtype.val ∘ g) Ω V.domain := by
      intro z hz
      rw [Function.comp_apply, he z hz]
      exact (hm hz).2
    apply (hu.2.2 V hV Ω hΩ g (hf.congr he) hg).congr
    intro z hz
    simp only [Function.comp_apply, he z hz]

/-- Extend the normalized potential by zero outside the fibre. All
conditions on the extension concern the fibre alone. -/
theorem FibreNormalized.exists_extension (hu : S.FibreNormalized t u) :
    ∃ v : X → EReal, S.Normalized t v ∧ v ∘ Subtype.val = u := by
  refine ⟨Function.extend Subtype.val u (fun _ => 0), ?_,
    Function.extend_comp Subtype.val_injective _ _⟩
  rw [← fibreNormalized_iff, Function.extend_comp Subtype.val_injective]
  exact hu

theorem fibreNormalized_iff_exists_extension :
    S.FibreNormalized t u ↔ ∃ v : X → EReal, S.Normalized t v ∧ v ∘ Subtype.val = u := by
  refine ⟨FibreNormalized.exists_extension, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact hv.fibreNormalized

variable [MeasurableSpace X] [BorelSpace X]

theorem measurableEmbedding_fibre (S : Family E X I d) (t : ℂ) :
    MeasurableEmbedding (Subtype.val : S.fibre t → X) :=
  MeasurableEmbedding.subtypeVal ((isClosed_singleton.preimage S.continuous).measurableSet)

/-- The integral on a local piece in (4) is a fibre integral. No
measurability of the piece or the nonnegative integrand is needed. -/
theorem lintegral_map_fibre_piece (μ : Measure (S.fibre t)) (U : Set X) (f : X → ℝ≥0∞) :
    (∫⁻ x in S.fibre t ∩ U, f x ∂μ.map Subtype.val) =
      ∫⁻ x in Subtype.val ⁻¹' U, f x.val ∂μ := by
  have h := S.measurableEmbedding_fibre t
  have he : (Subtype.val : S.fibre t → X) ⁻¹' S.fibre t = univ :=
    eq_univ_of_forall fun x => x.property
  rw [h.restrict_map, preimage_inter, he, univ_inter, h.lintegral_map]

theorem lintegral_map_fibre (μ : Measure (S.fibre t)) (f : X → ℝ≥0∞) :
    (∫⁻ x in S.fibre t, f x ∂μ.map Subtype.val) = ∫⁻ x, f x.val ∂μ := by
  simpa only [inter_univ, preimage_univ, Measure.restrict_univ] using
    lintegral_map_fibre_piece μ univ f

/-- The two formulations of the exponential bound are equivalent with
the same exponent and constant, for each individual parameter. -/
theorem fibre_estimate_iff (μ : Measure (S.fibre t)) (α A : ℝ) :
    (∀ u : S.fibre t → EReal, S.FibreNormalized t u →
      (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A) ↔
    (∀ v : X → EReal, S.Normalized t v →
      (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (v x) ∂μ.map Subtype.val) ≤
        ENNReal.ofReal A) := by
  constructor
  · intro h v hv
    rw [lintegral_map_fibre]
    exact h _ hv.fibreNormalized
  · intro h u hu
    obtain ⟨v, hv, rfl⟩ := hu.exists_extension
    have hi := h v hv
    rw [lintegral_map_fibre] at hi
    exact hi

end UniformSkoda.Snc.Family
