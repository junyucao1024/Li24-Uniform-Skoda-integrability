module

public import UniformSkoda.Forms.Clearing
public import UniformSkoda.WeightedGraphCore
public import UniformSkoda.WeightedProbability
public import UniformSkoda.TransportCore

/-!
# Uniform integrability of the relative top form

Li, Theorem 1.3, §§3.1–3.2. We descend the estimate in logarithmic
coordinates to the original family. Each image chart is bounded relative
to the total unnormalized volume downstairs, so different power charts do
not have to be given a common degree. The only global power is the finite
change of parameter. The result also gives positivity and finiteness of
the denominator in (2).
-/

public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Reduction.Modification

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d : ℕ}
  {B : Modification M S t d} {L : B.Uniformization} {A : FSFamily S}
  {Ω : CanonicalForm M S t d} [MeasurableSpace S] [BorelSpace S]
  {vol : ℂ → Measure S}

namespace Uniformization

/-- On the ramified chart, the local estimate holds relative to the full
mass on the original fibre, even if the image has several sheets. -/
theorem Subordinate.core_bound (h : L.Subordinate Ω) (hv : Ω.IsVolume vol)
    (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, L.model.Normalized τ u →
        ∀ H : S → ℝ≥0∞, Measurable H →
          (∀ x ∈ L.model.fibre τ, H (L.map x) ≤ Skoda.exponentialWeight α (u x)) →
          (∫⁻ y in L.map '' (L.model.fibre τ ∩ c.core), H y ∂vol (τ ^ L.R.N)) ≤
            ENNReal.ofReal C * vol (τ ^ L.R.N) univ := by
  have hmem := hc
  rw [L.atlas_eq] at hmem
  obtain ⟨k, hk, rfl⟩ := hmem
  obtain ⟨g, G, l, hG, hn, he, hg⟩ := h.graph_data hv hk
  have hf := B.continuous_f.comp_continuousOn
    (k.d.c.continuous.mono Branches.punctured_subset)
  exact L.model.uniform_graph_core (c := L.R.chart k hk) (F := L.map)
    (f := B.f ∘ k.d.c.map) (G := G) (g := g) (k := l) (e := k.e) (m := k.d.m)
    hc k.pos k.e_mul k.pow_eq
    hf (L.injOn k.d hk) (fun _ hw => L.map_chart k hk hw.1) hG hn he hg

/-- The same comparison with the constant function exhibits finite
positive volume of the image patch. -/
theorem Subordinate.core_mass (h : L.Subordinate Ω) (hv : Ω.IsVolume vol)
    (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), 0 < vol (τ ^ L.R.N) (L.map '' (L.model.fibre τ ∩ c.core)) ∧
      vol (τ ^ L.R.N) (L.map '' (L.model.fibre τ ∩ c.core)) < ∞ := by
  have hmem := hc
  rw [L.atlas_eq] at hmem
  obtain ⟨k, hk, rfl⟩ := hmem
  obtain ⟨g, G, l, hG, hn, he, hg⟩ := h.graph_data hv hk
  have hf := B.continuous_f.comp_continuousOn
    (k.d.c.continuous.mono Branches.punctured_subset)
  exact L.model.graph_core_mass (c := L.R.chart k hk) (F := L.map)
    (f := B.f ∘ k.d.c.map) (G := G) (g := g) (k := l) (e := k.e) (m := k.d.m)
    hc k.pos k.e_mul k.pow_eq
    hf (L.injOn k.d hk) (fun _ hw => L.map_chart k hk hw.1) hG hn he hg

/-- The estimate on the original family with the normalization in (2).
The constants are chosen before the base point and the PSH function. -/
theorem transfer (ht : Continuous t) (hA : A.π = fun y : S => t y)
    (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (A.fibre s).Nonempty)
    (hframe : L.Framed A) (h : L.Subordinate Ω) (hv : Ω.IsVolume vol) :
    A.HasSkodaEstimate (fun s => normalizedMeasure (vol s)) ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < vol s univ ∧ vol s univ < ∞ ∧
        IsProbabilityMeasure (normalizedMeasure (vol s)) ∧
        normalizedMeasure (vol s) (A.fibre s)ᶜ = 0 := by
  have hf : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), BijOn L.map (L.model.fibre τ) (A.fibre (τ ^ L.R.N)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [FSFamily.fibre, hA]
    exact L.fibre_bij ht hτ
  have hu := hf.mono fun _ hbij => hbij.surjOn
  have hs : ∀ᶠ s in 𝓝[≠] (0 : ℂ), vol s (A.fibre s)ᶜ = 0 := by
    rw [show A.fibre = fun s => (fun y : S => t y) ⁻¹' {s} by unfold FSFamily.fibre; rw [hA]]
    exact hv.mono fun _ hvol => hvol.1
  refine ⟨A.uniformSkoda_normalized_of_core L.model L.map vol L.R.pos
    (hf.mono fun _ hbij => ⟨L.continuous_map.continuousOn, hbij.mapsTo, hbij.surjOn⟩)
    (show ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.Compares L.model τ L.map (fun _ => 0) from ?_) (h.core_bound hv), ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hframe.compares hτ
  · have ha := A.atlas_nonempty_of_surjOn L.model L.map L.R.pos hne hu
    have hm := A.mass_of_core_mass L.model L.map vol L.R.pos ha hs hu (h.core_mass hv)
    filter_upwards [hm, hs] with s hms hs'
    exact ⟨hms.1, hms.2, normalizedMeasure_probability hms.1 hms.2, normalizedMeasure_null hs'⟩

end Uniformization

/-- Construct the atlas and its frames, then apply the local-to-global
estimate. No comparison or order data on the modification are inputs. -/
theorem uniform_skoda (B : Modification M S t d)
    (ht : Continuous t) (hA : A.π = fun y : S => t y)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected (A.fibre s))
    (hframe : FSFamily.HasFrames M A) (hv : Ω.IsVolume vol) :
    A.HasSkodaEstimate (fun s => normalizedMeasure (vol s)) ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < vol s univ ∧ vol s univ < ∞ ∧
        IsProbabilityMeasure (normalizedMeasure (vol s)) ∧
        normalizedMeasure (vol s) (A.fibre s)ᶜ = 0 := by
  have hc := hconn.mono fun _ hs => hs.isPreconnected
  simp only [FSFamily.fibre, hA] at hc
  obtain ⟨_, hf, h⟩ := B.exists_framed A Ω ht hp hc hframe
  exact Uniformization.transfer ht hA (hconn.mono fun _ hs => hs.nonempty) hf h hv

end UniformSkoda.Reduction.Modification
