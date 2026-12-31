module

public import UniformSkoda.WeightedGrowthShift
public import UniformSkoda.WeightedGrowthFamily

/-!
# Equation (4) on the images of the power charts

Li, §§3.1–3.2. Choose a single chart whose local power and logarithmic
order equal those of the total mass. Its least pulled-back order gives
the common shift. Every chart then has nonnegative shifted orders and
at most m+1 zero orders, including charts outside the finite covering.
The graph change of variables and the lower mass bound give (4) in
independent Cartesian coordinates for the original normalized measure.
-/

public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal Manifold ContDiff

namespace UniformSkoda

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y]

/-- Li (4) for the image of one chart of a base-changed family. The
left side uses the actual normalized measure on the original space. The
right side uses the independent variables of the product chart. -/
@[expose] def Chart.ImageClassUpper (c : Chart X) (M : Model X) (F : X → Y)
    (vol : ℂ → Measure Y) (N m : ℕ) (a : Option (Fin c.p) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ f : Y → ℝ≥0∞, Measurable f →
    (∫⁻ y in F '' (M.fibre τ ∩ c.core), f y ∂normalizedMeasure (vol (τ ^ N))) ≤
      ENNReal.ofReal (C / logLength τ ^ m) *
        ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre (τ / c.a) z ∈ c.coreDomain},
          independentWeight (τ / c.a) a z * polarDensity z *
            f (F (c.map (cartesianFibre (τ / c.a) z)))

/-- The local comparison and the global lower bound suffice for the
Cartesian image inequality. The scalar from the base derivative and the
integral shift cancel in the probability measure. -/
theorem Chart.imageClassUpper_of_shift {M : Model X} {F : X → Y} {vol : ℂ → Measure Y}
    {N m : ℕ} {k : ℤ} {c : Chart X} {a : Option (Fin c.p) → ℝ} (hN : 0 < N)
    {b : ℝ} (hb : 0 < b)
    (hlo : ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * logLength τ ^ m) ≤ ramifiedVolume vol N k τ univ)
    (hup : ∃ B : ℝ, 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' (M.fibre τ ∩ c.core), f y ∂ramifiedVolume vol N k τ) ≤
        ENNReal.ofReal B * ∫⁻ z in innerBox c.p c.q (c.length τ),
          logWeight (c.length τ) a z * f (F (c.lift τ z))) :
    c.ImageClassUpper M F vol N m a := by
  obtain ⟨B, hB, h⟩ := hup
  refine ⟨B / b, div_pos hB hb, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlo, h, tendsto_logLength.eventually
    (eventually_gt_atTop 0)] with τ hτ hbase hloc hL
  intro f hf
  have h' := normalizedMeasure_lintegral_le hL hb hbase (hloc f hf)
  rw [ramifiedVolume_normalized vol hN k hτ,
    c.lintegral_lift_innerBox hτ a (fun x => f (F x)), c.independentBox_eq hτ] at h'
  exact h'

/-- A single shift works for all charts once their raw masses and
shifted densities have been computed. Used for the smooth modification
and, independently, for the power atlas. -/
theorem Model.image_estimates (M : Model X) (F : X → Y) (vol : ℂ → Measure Y)
    (fibre : ℂ → Set Y) {N d : ℕ} (hN : 0 < N)
    (hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fibre t).Nonempty)
    (hsupp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (fibre t)ᶜ = 0)
    (hsurj : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), SurjOn F (M.fibre τ) (fibre (τ ^ N)))
    (hcore : ∀ c ∈ M.atlas,
      ∃ l : Option (Fin c.p) → ℤ, logOrder l < d ∧
        (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
          let V := vol (τ ^ N) (F '' (M.fibre τ ∩ c.core))
          let R := massScale (massPower N l) (logOrder l) (τ ^ N)
          ENNReal.ofReal (b * R) ≤ V ∧ V ≤ ENNReal.ofReal (B * R)) ∧
        ∀ k : ℤ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
          ∀ f : Y → ℝ≥0∞, Measurable f →
            (∫⁻ y in F '' (M.fibre τ ∩ c.core), f y ∂ramifiedVolume vol N k τ) ≤
              ENNReal.ofReal B * ∫⁻ z in innerBox c.p c.q (c.length τ),
                logWeight (c.length τ) (shiftedOrders l k) z * f (F (c.lift τ z))) :
    ∃ (l : (c : Chart X) → Option (Fin c.p) → ℤ) (c₀ : Chart X),
      c₀ ∈ M.atlas ∧
      let m := logOrder (l c₀)
      let k := minOrder (l c₀)
      let a := fun c => shiftedOrders (l c) k
      m < d ∧ MassGrowth (fun s => vol s univ) (massPower N (l c₀)) m ∧
        (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
          ENNReal.ofReal (b * logLength τ ^ m) ≤ ramifiedVolume vol N k τ univ ∧
          ramifiedVolume vol N k τ univ ≤ ENNReal.ofReal (B * logLength τ ^ m)) ∧
        M.Orders m a ∧ (Finset.univ.filter (fun i => a c₀ i = 0)).card = m + 1 ∧
        ∀ c ∈ M.atlas, c.ImageClassUpper M F vol N m (a c) := by
  classical
  choose! l hd hpatch hshift using hcore
  obtain ⟨c₀, hc₀, hmass⟩ := M.mass_growth_attained F vol fibre hN hne hsupp hsurj
    (fun c => massPower N (l c)) (fun c => logOrder (l c)) hpatch
  have hram := hmass.ramified hN (l c₀)
  refine ⟨l, c₀, hc₀, hd c₀ hc₀, hmass, hram, ?_, card_minimizers (l c₀), ?_⟩
  · intro c hc
    obtain ⟨b, _, hb, _, hloc⟩ := hpatch c hc
    have hr := hmass.compare_lower (e' := massPower N (l c)) (m' := logOrder (l c))
      hN hb (hloc.mono fun _ hτ => hτ.1.trans (measure_mono (subset_univ _)))
    refine shiftedOrders_bounds (l c₀) (l c) ((massPower_le_iff hN _ _).mp hr.1) ?_
    intro he
    apply hr.2
    simp only [massPower, he]
  · obtain ⟨b, _, hb, _, hlo⟩ := hram
    intro c hc
    exact Chart.imageClassUpper_of_shift hN hb (hlo.mono fun _ hτ => hτ.1)
      (hshift c hc (minOrder (l c₀)))

namespace Reduction.Modification

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d n : ℕ}
  {B : Modification M S t d} {L : B.Uniformization}
  {Ω : CanonicalForm M S t d} [MeasurableSpace S] [BorelSpace S]
  {vol : ℂ → Measure S}

namespace Uniformization

/-- The same orders witness the two-sided growth of an image patch and
the density comparison for every common integral shift. -/
theorem Subordinate.core_growth_and_shift (h : L.Subordinate Ω) (hv : Ω.IsVolume vol)
    (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) :
    ∃ l : Option (Fin c.p) → ℤ, logOrder l < d ∧
      (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
        let V := vol (τ ^ L.R.N) (L.map '' (L.model.fibre τ ∩ c.core))
        let R := massScale (massPower L.R.N l) (logOrder l) (τ ^ L.R.N)
        ENNReal.ofReal (b * R) ≤ V ∧ V ≤ ENNReal.ofReal (B * R)) ∧
      ∀ k : ℤ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
        ∀ f : S → ℝ≥0∞, Measurable f →
          (∫⁻ y in L.map '' (L.model.fibre τ ∩ c.core), f y ∂ramifiedVolume vol L.R.N k τ) ≤
            ENNReal.ofReal B * ∫⁻ z in innerBox c.p c.q (c.length τ),
              logWeight (c.length τ) (shiftedOrders l k) z * f (L.map (c.lift τ z)) := by
  have hmem := hc
  rw [L.atlas_eq] at hmem
  obtain ⟨k, hk, rfl⟩ := hmem
  obtain ⟨g, G, u, hG, hn, he, hg⟩ := h.graph_data hv hk
  have hf := B.continuous_f.comp_continuousOn
    (k.d.c.continuous.mono Branches.punctured_subset)
  obtain ⟨l, φ, hφ, hφ0, hl⟩ :=
    exists_hasOrders_of_cleared k.d.c.a_ne k.d.m u hG hn he
  obtain ⟨ψ, hψ, hψ0, hg'⟩ := hl.pullback_unit k.e_pos hφ hφ0
  have hF : ∀ w ∈ Branches.punctured k.d.c.p k.d.c.q,
      L.map ((L.R.chart k hk).map w) = B.f (k.d.c.map (powerCoordinates k.e w)) :=
    fun _ hw => L.map_chart k hk hw.1
  refine ⟨pullbackOrders k.e l, ?_, ?_, ?_⟩
  · have hd : k.d.c.p + k.d.c.q + 1 = d := (L.analytic k.d hk).1
    exact (logOrder_le _).trans_lt (show k.d.c.p < d by omega)
  · exact L.model.graph_core_growth_of_orders (c := L.R.chart k hk) (F := L.map)
      (f := B.f ∘ k.d.c.map) (e := k.e) (m := k.d.m) hc k.pos k.e_mul k.pow_eq
      hf (L.injOn k.d hk) hF hg' hψ hψ0 hg
  · intro j
    obtain ⟨_, A, _, hA, hloc⟩ := L.model.graph_core_shift_bounds
      (c := L.R.chart k hk) (F := L.map) (f := B.f ∘ k.d.c.map) (e := k.e) (m := k.d.m)
      hc k.pos k.e_mul k.pow_eq hf (L.injOn k.d hk) hF hg' hψ hψ0 hg j
    exact ⟨A, hA, hloc.mono fun _ hτ f hf => (hτ f hf).2⟩

/-- The conclusion of §3.1 above the chosen base change. The common
integer shift, both mass bounds, the numerical order conditions, a chart
attaining the maximal zero count and (4) for every image chart are all
derived from the original graph volume. -/
theorem Subordinate.ramified_classUpper (h : L.Subordinate Ω) (hv : Ω.IsVolume vol)
    (ht : Continuous t) (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ((fun y : S => t y) ⁻¹' {s}).Nonempty) :
    ∃ (l : (c : Chart L.R.Space) → Option (Fin c.p) → ℤ) (c₀ : Chart L.R.Space),
      c₀ ∈ L.model.atlas ∧
      let m := logOrder (l c₀)
      let k := minOrder (l c₀)
      let a := fun c => shiftedOrders (l c) k
      m < d ∧ MassGrowth (fun s => vol s univ) (massPower L.R.N (l c₀)) m ∧
        (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
          ENNReal.ofReal (b * logLength τ ^ m) ≤ ramifiedVolume vol L.R.N k τ univ ∧
          ramifiedVolume vol L.R.N k τ univ ≤ ENNReal.ofReal (B * logLength τ ^ m)) ∧
        L.model.Orders m a ∧ (Finset.univ.filter (fun i => a c₀ i = 0)).card = m + 1 ∧
        ∀ c ∈ L.model.atlas, c.ImageClassUpper L.model L.map vol L.R.N m (a c) := by
  refine L.model.image_estimates L.map vol (fun s => (fun y : S => t y) ⁻¹' {s})
    L.R.pos hne (hv.mono fun _ hvol => hvol.1) ?_ (h.core_growth_and_shift hv)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (L.fibre_bij ht hτ).surjOn

end Uniformization

/-- Li, §§3.1–3.2, equation (4) on every normalized chart. This
statement uses the canonical measure itself and independent Cartesian
variables. It constructs the power atlas and all the order data. -/
theorem ramified_classUpper (B : Modification M S t (n + 1))
    (Ω : CanonicalForm M S t (n + 1)) (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected ((fun y : S => t y) ⁻¹' {s})) :
    ∃ (L : B.Uniformization) (l : (c : Chart L.R.Space) → Option (Fin c.p) → ℤ)
        (c₀ : Chart L.R.Space), c₀ ∈ L.model.atlas ∧
      let m := logOrder (l c₀)
      let k := minOrder (l c₀)
      let a := fun c => shiftedOrders (l c) k
      m ≤ n ∧ MassGrowth (fun s => Ω.volume s univ) (massPower L.R.N (l c₀)) m ∧
        (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
          ENNReal.ofReal (b * logLength τ ^ m) ≤ ramifiedVolume Ω.volume L.R.N k τ univ ∧
          ramifiedVolume Ω.volume L.R.N k τ univ ≤ ENNReal.ofReal (B * logLength τ ^ m)) ∧
        L.model.Orders m a ∧ (Finset.univ.filter (fun i => a c₀ i = 0)).card = m + 1 ∧
        ∀ c ∈ L.model.atlas, ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
          ∀ f : S → ℝ≥0∞, Measurable f →
            (∫⁻ y in L.map '' (L.model.fibre τ ∩ c.core), f y ∂Ω.probability (τ ^ L.R.N)) ≤
              ENNReal.ofReal (C / logLength τ ^ m) *
                ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre (τ / c.a) z ∈ c.coreDomain},
                  independentWeight (τ / c.a) (a c) z * polarDensity z *
                    f (L.map (c.map (cartesianFibre (τ / c.a) z))) := by
  obtain ⟨L, h⟩ := B.exists_subordinate Ω ht.continuous hp
    (hconn.mono fun _ hs => hs.isPreconnected)
  have hv : Ω.IsVolume Ω.volume := (L.volume_unique Ω ht hp).mono fun _ => Ω.isVolumeAt_volume
  obtain ⟨l, c₀, hc₀, hm, hrest⟩ := h.ramified_classUpper hv ht.continuous
    (hconn.mono fun _ hs => hs.nonempty)
  exact ⟨L, l, c₀, hc₀, Nat.lt_succ_iff.mp hm, hrest⟩

end Reduction.Modification

end UniformSkoda
