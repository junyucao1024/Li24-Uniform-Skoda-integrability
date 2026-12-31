module

public import UniformSkoda.Forms.CoordinatePsh
public import UniformSkoda.ScaleAverageGrid
import UniformSkoda.Skoda.MeasurableWeight

/-!
# Li's Theorem 2.9 with a local cover in ordinary coordinates

The hypothesis (4) of §2.6 need only hold on each part of a fixed
finite family of adapted charts. Each such part may vary with the
parameter and may be contained in an arbitrary fixed relatively compact
polydisc. The regions may overlap, and the same chart may be used for
different regions. The measure can have any mass. The analytic bounds
are deduced from the normalized potential on the whole fibre.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {X I ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {M : Model X}

namespace Model

variable {μ : ℂ → Measure X} {m : ℕ}
  {a : (c : Chart X) → Option (Fin c.p) → ℝ}

/-- Equation (4) on a moving region of a single fixed chart, using
an arbitrary positive radius strictly inside the chart. -/
@[expose] def PieceUpper (M : Model X) (μ : ℂ → Measure X) (m : ℕ) (c : Chart X)
    (a : Option (Fin c.p) → ℝ) (U : ℂ → Set X) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x in M.fibre t ∩ U t, f x ∂μ t) ≤
        ENNReal.ofReal (C / logLength t ^ m) *
          ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / c.a) z‖ ≤ R ∧
            c.map (cartesianFibre (t / c.a) z) ∈ U t},
            independentWeight (t / c.a) a z * polarDensity z *
              f (c.map (cartesianFibre (t / c.a) z))

/-- Local upper bound (4) when the chart margin is fixed independently
of the choice of the orders and the measures. -/
@[expose] def PieceUpperAtRadius (M : Model X) (μ : ℂ → Measure X) (m : ℕ) (c : Chart X)
    (a : Option (Fin c.p) → ℝ) (U : ℂ → Set X) (R : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x in M.fibre t ∩ U t, f x ∂μ t) ≤
        ENNReal.ofReal (C / logLength t ^ m) *
          ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / c.a) z‖ ≤ R ∧
            c.map (cartesianFibre (t / c.a) z) ∈ U t},
            independentWeight (t / c.a) a z * polarDensity z *
              f (c.map (cartesianFibre (t / c.a) z))

section Slices

omit [T2Space X]

variable {N : ℂ → (X → EReal) → Prop}
    (hn : ∀ {t u}, t ≠ 0 → N t u → M.Normalized t u)
    (hslice : ∀ c ∈ M.atlas, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      ∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-H))

include hn

/-- Sum the exponential integrals on scales, weighted by (4).
The common exponent is fixed before the order parameters. -/
theorem uniform_piece_exponent_of_scales {c : Chart X}
    {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    (hs : ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      ∀ β ≤ α, ∀ r, (∀ j, 0 ≤ depth (c.length t) r j) →
        (∫⁻ z in marginScale c.q (c.length t) (-Real.log R) R (c.p+1) r,
          Skoda.exponentialWeight β (u (c.lift t z))) ≤ ENNReal.ofReal A) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m : ℕ) (w : Option (Fin c.p) → ℝ), (∀ i, 0 ≤ w i) →
      (Finset.univ.filter (fun i => w i = 0)).card ≤ m + 1 →
      ∀ (U : ℂ → Set X) (μ : ℂ → Measure X), M.PieceUpperAtRadius μ m c w U R →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
        ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ U t, Skoda.exponentialWeight β (u x) ∂μ t) ≤
          ENNReal.ofReal A := by
  have hε : 0 < -Real.log R := neg_pos.mpr (Real.log_neg hR hR')
  obtain ⟨α, A, hα, hA, hbox⟩ := hs
  refine ⟨α, hα, ?_⟩
  rintro m w ha hm U μ ⟨C, hC, hi⟩
  obtain ⟨B, hB, hw⟩ := weighted_marginBox c.q m w ha hm A hA
  refine ⟨C * B * 2 ^ m, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hbox, hi, c.eventually_length 1, tendsto_logLength.eventually
    (eventually_gt_atTop 0)] with t ht hscale h ht' hL
  intro u hu β hβ
  let f := fun x => Skoda.exponentialWeight β (u x)
  have hfib : MeasurableSet (M.fibre t) := M.continuous.measurable (measurableSet_singleton _)
  have hfm := Skoda.measurable_indicator_exponentialWeight hfib (hn ht hu).1 β
  have he : (∫⁻ x in M.fibre t ∩ U t, f x ∂μ t) =
      ∫⁻ x in M.fibre t ∩ U t, (M.fibre t).indicator f x ∂μ t := by
    have hsub : M.fibre t ∩ U t ⊆ M.fibre t := inter_subset_left
    have hae : ∀ᵐ x ∂(μ t).restrict (M.fibre t ∩ U t), x ∈ M.fibre t :=
      (ae_restrict_mem (μ := μ t) hfib).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    exact lintegral_congr_ae (hae.mono fun x hx => (Set.indicator_of_mem hx f).symm)
  calc
    _ = _ := he
    _ ≤ _ := h _ hfm
    _ ≤ ENNReal.ofReal (C / logLength t ^ m) * ENNReal.ofReal (B * c.length t ^ m) := by
      apply mul_le_mul_right
      have hsub : {z : LogSpace c.p c.q | (∀ j, z.1 j ≠ 0) ∧
          ‖cartesianFibre (t / c.a) z‖ ≤ R ∧ c.map (cartesianFibre (t / c.a) z) ∈ U t} ⊆
          cartesianMargin c.p c.q (t / c.a) R := fun _ hz => ⟨hz.1, hz.2.1⟩
      apply (lintegral_mono_set hsub).trans
      rw [← lintegral_marginBox (div_ne_zero ht c.a_ne) hR w
        (fun w => (M.fibre t).indicator f (c.map w))]
      apply hw _ ht'.1 _ hε.le
      intro r hr
      exact (lintegral_mono fun _ => indicator_le_self _ f _).trans (hscale u hu β hβ r hr)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hT := zero_le_one.trans ht'.1
      calc
        _ ≤ C / logLength t ^ m * (B * (2 * logLength t) ^ m) := by
          have hlen := ht'.2.2
          gcongr
        _ = _ := by rw [mul_pow]; field_simp

include hn hslice

/-- On a fixed chart at a fixed margin one may choose the exponent
before all the weights, the normalization power, the domain and the
measure. The scale estimate is independent of this data. -/
theorem uniform_piece_exponent_of_slices {c : Chart X} (hc : c ∈ M.atlas)
    {R : ℝ} (hR : 0 < R) (hR' : R < 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m : ℕ) (w : Option (Fin c.p) → ℝ), (∀ i, 0 ≤ w i) →
      (Finset.univ.filter (fun i => w i = 0)).card ≤ m + 1 →
      ∀ (U : ℂ → Set X) (μ : ℂ → Measure X), M.PieceUpperAtRadius μ m c w U R →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
        ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ U t, Skoda.exponentialWeight β (u x) ∂μ t) ≤
          ENNReal.ofReal A := by
  have hε : 0 < -Real.log R := neg_pos.mpr (Real.log_neg hR hR')
  obtain ⟨α, A, hα, hA, hbox⟩ := M.uniform_marginScale_of_slices hc hn
    (hslice c hc) hε hR' (by positivity : 0 ≤ (c.p : ℝ) + 1)
  apply M.uniform_piece_exponent_of_scales hn hR hR'
  refine ⟨α,A,hα,hA,?_⟩
  filter_upwards [hbox] with t h
  exact fun u hu β hβ r hr => (h u hu β hβ r hr).2

/-- One moving piece of the cover in (4). A single exponent works on
the whole piece, all the way up to the prescribed chart margin. -/
theorem uniform_cover_piece_of_slices (ha : M.Orders m a) {c : Chart X} (hc : c ∈ M.atlas)
    (U : ℂ → Set X) (hμ : M.PieceUpper μ m c (a c) U) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ U t, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A := by
  obtain ⟨R, C, hR, hR', hC, hi⟩ := hμ
  obtain ⟨α, hα, h⟩ := M.uniform_piece_exponent_of_slices hn hslice hc hR hR'
  obtain ⟨A, hA, h'⟩ := h m (a c) (ha c hc).1 (ha c hc).2 U μ ⟨C, hC, hi⟩
  exact ⟨α, A, hα, hA, h'⟩

/-- Summation over a fixed finite family of chart regions. The sets
can depend on the base point. They need no disjointness condition. -/
theorem uniform_cover_union_of_slices (ha : M.Orders m a)
    (s : Finset ι) (c : ι → Chart X) (hs : ∀ i ∈ s, c i ∈ M.atlas) (U : ι → ℂ → Set X)
    (hμ : ∀ i ∈ s, M.PieceUpper μ m (c i) (a (c i)) (U i)) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, N t u →
      ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ ⋃ i ∈ s, U i t, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun t u _ β _ => ?_⟩
    simp
  | @insert i s _ ih =>
    rw [Finset.forall_mem_insert] at hs hμ
    obtain ⟨α, A, hα, hA, h⟩ := M.uniform_cover_piece_of_slices hn hslice ha
      hs.1 (U i) hμ.1
    obtain ⟨γ, B, hγ, hB, h'⟩ := ih hs.2 hμ.2
    refine ⟨min α γ, A + B, lt_min hα hγ, add_pos hA hB, ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro u hu β hβ
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, ENNReal.ofReal_add hA.le hB.le]
    exact (lintegral_union_le _ _ _).trans (add_le_add
      (ht u hu β (le_min_iff.mp hβ).1) (ht' u hu β (le_min_iff.mp hβ).2))

/-- Li §2.6. Pass from a uniform point on every interior slice to the
global exponential bound for the same class of normalized potentials. -/
theorem uniform_cover_of_slices (ha : M.Orders m a)
    (s : Finset ι) (c : ι → Chart X) (hs : ∀ i ∈ s, c i ∈ M.atlas) (U : ι → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), M.fibre t ⊆ ⋃ i ∈ s, U i t)
    (hμ : ∀ i ∈ s, M.PieceUpper μ m (c i) (a (c i)) (U i)) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, N t u →
        (∫⁻ x in M.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨α, A, hα, hA, h⟩ := M.uniform_cover_union_of_slices hn hslice ha s c hs U hμ
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (h.and hcov))
  refine ⟨δ, α, A, hδ, hα, hA, ?_⟩
  intro t hpos ht u hu
  obtain ⟨hb, hsub⟩ := hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp hpos)
  exact (lintegral_mono_set (subset_inter (Subset.refl _) hsub)).trans
    (hb u hu α le_rfl)

end Slices

/-- The one-piece estimate for all normalized model potentials. -/
theorem uniform_cover_piece (ha : M.Orders m a) {c : Chart X} (hc : c ∈ M.atlas)
    (U : ℂ → Set X)
    (hμ : ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in M.fibre t ∩ U t, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ m) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / c.a) z‖ ≤ R ∧
              c.map (cartesianFibre (t / c.a) z) ∈ U t},
              independentWeight (t / c.a) (a c) z * polarDensity z *
                f (c.map (cartesianFibre (t / c.a) z))) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ U t, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A :=
  M.uniform_cover_piece_of_slices (N := M.Normalized) (fun _ hu => hu)
    (fun _ h => M.uniform_slice_point h) ha hc U hμ

/-- The finite-union estimate for all normalized model potentials. -/
theorem uniform_cover_union (ha : M.Orders m a)
    (s : Finset ι) (c : ι → Chart X) (hs : ∀ i ∈ s, c i ∈ M.atlas) (U : ι → ℂ → Set X)
    (hμ : ∀ i ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in M.fibre t ∩ U i t, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ m) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / (c i).a) z‖ ≤ R ∧
              (c i).map (cartesianFibre (t / (c i).a) z) ∈ U i t},
              independentWeight (t / (c i).a) (a (c i)) z * polarDensity z *
                f ((c i).map (cartesianFibre (t / (c i).a) z))) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ ⋃ i ∈ s, U i t, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A :=
  M.uniform_cover_union_of_slices (N := M.Normalized) (fun _ hu => hu)
    (fun _ h => M.uniform_slice_point h) ha s c hs U hμ

end Model

/-- Li, Theorem 2.9 for an indexed finite collection of moving regions
in fixed adapted charts. Equation (4) and the holomorphic disc tests
are stated in the independent Cartesian coordinates. -/
theorem theorem_2_9_cover_of_finset [Fintype I] (D : M.Components I) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (_hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (s : Finset ι) (c : ι → Chart X) (hs : ∀ i ∈ s, c i ∈ M.atlas) (U : ι → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), M.fibre t ⊆ ⋃ i ∈ s, U i t)
    (hμ : ∀ i ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in M.fibre t ∩ U i t, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ D.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / (c i).a) z‖ ≤ R ∧
              (c i).map (cartesianFibre (t / (c i).a) z) ∈ U i t},
              independentWeight (t / (c i).a) (D.weights a (c i)) z * polarDensity z *
                f ((c i).map (cartesianFibre (t / (c i).a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, M.CoordinateNormalized t u →
        (∫⁻ x in M.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨δ, α, A, hδ, hα, hA, h⟩ := M.uniform_cover_of_slices (N := M.Normalized)
    (fun _ hu => hu) (fun _ hc => M.uniform_slice_point hc) (D.orders ha) s c hs U hcov hμ
  exact ⟨δ, α, A, hδ, hα, hA, fun t ht hlt u hu =>
    h t ht hlt u (hu.normalized (norm_pos_iff.mp ht))⟩

/-- Li, Theorem 2.9 in Cartesian coordinates when (4) is given on
moving pieces of a fixed finite set of charts. -/
theorem theorem_2_9_cover [Fintype I] (D : M.Components I) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) (U : Chart X → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), M.fibre t ⊆ ⋃ c ∈ s, U c t)
    (hμ : ∀ c ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in M.fibre t ∩ U c t, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ D.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / c.a) z‖ ≤ R ∧
              c.map (cartesianFibre (t / c.a) z) ∈ U c t},
              independentWeight (t / c.a) (D.weights a c) z * polarDensity z *
                f (c.map (cartesianFibre (t / c.a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, M.CoordinateNormalized t u →
        (∫⁻ x in M.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A :=
  theorem_2_9_cover_of_finset D a ha hz μ s id hs U hcov hμ

end UniformSkoda
