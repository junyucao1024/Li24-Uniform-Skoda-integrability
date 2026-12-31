module

public import UniformSkoda.WeightedGrowthGlobal
public import UniformSkoda.Forms.Projective

/-!
# Two-sided mass estimates on the original family

Li, §3.1. On a smooth modification allowing multiplicities, the
unnormalized volume of the original fibre form has order
|t|^e |log |t||^m for a rational e and 0 ≤ m ≤ dim Xₜ. This includes
the factor from the base derivative. The two-sided comparison yields
the lower bound required when dividing by the total mass in (2).

We construct the subordinate power charts and the volume using the
given canonical form, without any assumption on a divisor of orders,
a Kähler metric or the existence of a semistable model.
-/

public section
noncomputable section

open Set Metric Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

namespace Modification

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d n : ℕ}
  {B : Modification M S t d} {L : B.Uniformization}
  {Ω : CanonicalForm M S t d} [MeasurableSpace S] [BorelSpace S]
  {vol : ℂ → Measure S}

namespace Uniformization

/-- For each image patch the order comes from the local coefficient
of the original form, including the Jacobian of the power substitution. -/
theorem Subordinate.core_growth (h : L.Subordinate Ω) (hv : Ω.IsVolume vol)
    (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) :
    ∃ (e : ℚ) (m : ℕ), m < d ∧ ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
        let V := vol (τ ^ L.R.N) (L.map '' (L.model.fibre τ ∩ c.core))
        ENNReal.ofReal (b * massScale e m (τ ^ L.R.N)) ≤ V ∧
          V ≤ ENNReal.ofReal (B * massScale e m (τ ^ L.R.N)) := by
  have hmem := hc
  rw [L.atlas_eq] at hmem
  obtain ⟨k, hk, rfl⟩ := hmem
  obtain ⟨g, G, l, hG, hn, he, hg⟩ := h.graph_data hv hk
  have hf := B.continuous_f.comp_continuousOn
    (k.d.c.continuous.mono Branches.punctured_subset)
  obtain ⟨n, hloc⟩ := L.model.graph_core_growth (c := L.R.chart k hk) (F := L.map)
    (f := B.f ∘ k.d.c.map) (G := G) (g := g) (k := l) (e := k.e) (m := k.d.m)
    hc k.pos k.e_mul k.pow_eq
    hf (L.injOn k.d hk) (fun _ hw => L.map_chart k hk hw.1) hG hn he hg
  refine ⟨_, _, ?_, hloc⟩
  have hd : k.d.c.p + k.d.c.q + 1 = d := (L.analytic k.d hk).1
  exact (logOrder_le _).trans_lt (show k.d.c.p < d by omega)

/-- The local comparisons yield the asymptotic order in the original
parameter, with no connectedness or labelling requirement on strata. -/
theorem Subordinate.mass_growth (h : L.Subordinate Ω) (hv : Ω.IsVolume vol)
    (ht : Continuous t) (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ((fun y : S => t y) ⁻¹' {s}).Nonempty) :
    ∃ (e : ℚ) (m : ℕ), m < d ∧ MassGrowth (fun s => vol s univ) e m := by
  refine L.model.mass_growth_of_core_growth L.map vol
    (fun s => (fun y : S => t y) ⁻¹' {s}) L.R.pos hne
    (hv.mono fun _ hvol => hvol.1) ?_ (h.core_growth hv)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (L.fibre_bij ht hτ).surjOn

end Uniformization

omit [MeasurableSpace S] [BorelSpace S] in
/-- The power charts can be made subordinate to the original form alone. -/
theorem exists_subordinate (B : Modification M S t d) (Ω : CanonicalForm M S t d)
    (ht : Continuous t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsPreconnected ((fun y : S => t y) ⁻¹' {s})) :
    ∃ L : B.Uniformization, L.Subordinate Ω := by
  let V := fun x : B.X => (Subtype.val ∘ B.f) ⁻¹' Ω.domain (B.f x)
  have hx (x : B.X) (_ : B.π x = 0) : V x ∈ 𝓝 x ∧ ContinuousOn (fun _ => (0 : ℝ)) (V x) :=
    ⟨B.analytic.continuous.continuousAt.preimage_mem_nhds
      ((Ω.isOpen _).mem_nhds (Ω.mem _)), continuousOn_const⟩
  obtain ⟨L, hL⟩ := B.uniformize ht hp hconn V (fun _ _ => 0) hx
  exact ⟨L, fun a ha => ⟨B.f (a.c.map 0), fun _ hz =>
    (hL a ha).1 (ball_subset_closedBall hz)⟩⟩

/-- Li, §3.1, with multiplicities and with both the upper and the lower
bound. Here the unnormalized volume is specified by the graph formula. -/
theorem mass_growth (B : Modification M S t d)
    (ht : Continuous t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected ((fun y : S => t y) ⁻¹' {s}))
    (hv : Ω.IsVolume vol) :
    ∃ (e : ℚ) (m : ℕ) (b C : ℝ), 0 < b ∧ 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * (‖s‖ ^ (e : ℝ) * logLength s ^ m)) ≤ vol s univ ∧
        vol s univ ≤ ENNReal.ofReal (C * (‖s‖ ^ (e : ℝ) * logLength s ^ m)) := by
  obtain ⟨_, h⟩ := B.exists_subordinate Ω ht hp (hconn.mono fun _ hs => hs.isPreconnected)
  obtain ⟨e, m, -, hmass⟩ := h.mass_growth hv ht (hconn.mono fun _ hs => hs.nonempty)
  exact ⟨e, m, hmass⟩

/-- The comparison holds for the canonical volume constructed by gluing
the actual graph densities in (2), including the dimension bound. -/
theorem volume_growth (B : Modification M S t (n + 1))
    (Ω : CanonicalForm M S t (n + 1)) (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected ((fun y : S => t y) ⁻¹' {s})) :
    ∃ (e : ℚ) (m : ℕ), m ≤ n ∧ MassGrowth (fun s => Ω.volume s univ) e m := by
  obtain ⟨L, h⟩ := B.exists_subordinate Ω ht.continuous hp
    (hconn.mono fun _ hs => hs.isPreconnected)
  have hv : Ω.IsVolume Ω.volume := (L.volume_unique Ω ht hp).mono fun _ => Ω.isVolumeAt_volume
  obtain ⟨e, m, hm, hmass⟩ := h.mass_growth hv ht.continuous (hconn.mono fun _ hs => hs.nonempty)
  exact ⟨e, m, Nat.lt_succ_iff.mp hm, hmass⟩

end Modification

namespace Projective.Equations

variable {U : Opens ℂ} {d k c n : ℕ} (D : Equations U d k)

/-- Two-sided growth of the canonical volume already for projective
equations over a disc. Only the punctured family is required to be smooth. -/
theorem volume_growth [MeasurableSpace D.zeroLocus] [BorelSpace D.zeroLocus]
    (Ω : CanonicalForm (bundle U d) D.zeroLocus parameter (n + 1))
    (h0 : (0 : ℂ) ∈ U) (hd : d - c = n + 1) (h : D.JacobianCondition c)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      IsConnected ((fun y : D.zeroLocus => parameter y.val) ⁻¹' {s})) :
    ∃ (e : ℚ) (m : ℕ), m ≤ n ∧ MassGrowth (fun s => Ω.volume s univ) e m := by
  obtain ⟨B⟩ := D.modification hd h
  exact B.volume_growth Ω (contMDiff_parameter U d) (D.fsFamily_proper 1 zero_lt_one h0) hc

end Projective.Equations
end UniformSkoda.Reduction
