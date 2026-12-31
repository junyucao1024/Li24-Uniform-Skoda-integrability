module

public import UniformSkoda.Forms.Resolved
public import UniformSkoda.TransportKummer

/-!
# Projective frames on the normal crossings modification

Li, §3.2. Shrink the adapted charts to fit a frame for the polarization
and an expression for the top form at the same time. The local potentials
on the model are then the pullbacks of the unscaled Fubini–Study potential.
They are allowed to degenerate along the exceptional set. After ramification
the comparison uses the zero function, uniformly on every nonzero fibre.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace UniformSkoda

theorem isOpen_tube (p q : ℕ) (T : ℝ) : IsOpen (tube p q T) := by
  rw [tube, ofPred_and, ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  cases i <;> simp only [depth, radial] <;> fun_prop

namespace Reduction.Modification

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d : ℕ}

namespace Uniformization

variable {B : Modification M S t d} (L : B.Uniformization)

/-- Every old chart has a holomorphic projective frame with the chosen potential. -/
@[expose] def Framed (A : FSFamily S) : Prop :=
  ∀ a ∈ L.R.atlas, ∃ v : Ambient a.c.p a.c.q → Fin A.n → ℂ,
    DifferentiableOn ℂ v (ball 0 1) ∧ ∀ z ∈ ball 0 1,
      (∃ h : v z ≠ 0, Projectivization.mk ℂ (v z) h = A.point (B.f (a.c.map z))) ∧
      fsPotential A.m (v z) = a.c.pot z

/-- Each old chart fits inside a single frame of the original canonical form. -/
@[expose] def Subordinate (Ω : CanonicalForm M S t d) : Prop :=
  ∀ a ∈ L.R.atlas, ∃ x : S, MapsTo (Subtype.val ∘ B.f ∘ a.c.map) (ball 0 1) (Ω.domain x)

end Uniformization

/-- Simultaneously choose the two types of frames, before the base change. -/
theorem exists_framed (B : Modification M S t d) (A : FSFamily S)
    (Ω : CanonicalForm M S t d) (ht : Continuous t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsPreconnected ((fun y : S => t y) ⁻¹' {s}))
    (hframe : FSFamily.HasFrames M A) :
    ∃ L : B.Uniformization, L.Framed A ∧ L.Subordinate Ω := by
  choose U hU hmem v hv hv0 hpt using hframe
  let V := fun x : B.X => (Subtype.val ∘ B.f) ⁻¹' (U (B.f x) ∩ Ω.domain (B.f x))
  let φ := fun x y : B.X => fsPotential A.m (v (B.f x) (B.f y))
  have hx (x : B.X) (_ : B.π x = 0) : V x ∈ 𝓝 x ∧ ContinuousOn (φ x) (V x) := by
    refine ⟨B.analytic.continuous.continuousAt.preimage_mem_nhds
      (((hU _).inter (Ω.isOpen _)).mem_nhds ⟨hmem _, Ω.mem _⟩), ?_⟩
    exact (continuousOn_fsPotential (hv _).continuousOn (hv0 _) A.m).comp
      B.analytic.continuous.continuousOn (fun _ hy => hy.1)
  obtain ⟨L, hL⟩ := B.uniformize ht hp hconn V φ hx
  refine ⟨L, ?_, fun a ha => ⟨B.f (a.c.map 0), fun _ hz =>
    ((hL a ha).1 (ball_subset_closedBall hz)).2⟩⟩
  intro a ha
  let x := B.f (a.c.map 0)
  have hmap : MapsTo (Subtype.val ∘ B.f ∘ a.c.map) (ball 0 1) (U x) :=
    fun _ hz => ((hL a ha).1 (ball_subset_closedBall hz)).1
  refine ⟨v x ∘ Subtype.val ∘ B.f ∘ a.c.map, ?_, fun z hz => ⟨hpt x _ (hmap hz), ?_⟩⟩
  · exact (contMDiffOn_iff_contDiffOn.mp
      ((hv x).comp (L.analyticOn a ha) hmap)).differentiableOn (by simp)
  · rw [(hL a ha).2]
    rfl

namespace Uniformization

variable {B : Modification M S t d} {L : B.Uniformization} {A : FSFamily S}

/-- Composition with the independent exponentials and the power maps gives
an exact potential comparison, including at all possible phases of the base. -/
theorem Framed.compares (h : L.Framed A) {τ : ℂ} (hτ : τ ≠ 0) :
    A.Compares L.model τ L.map (fun _ => 0) := by
  intro c hc
  rw [L.atlas_eq] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  obtain ⟨v, hv, hp⟩ := h k.d hk
  let s := τ / k.b
  have hs : s ≠ 0 := div_ne_zero hτ k.b_ne
  intro z hz
  refine ⟨tube k.d.c.p k.d.c.q (logLength s), isOpen_tube _ _ _, hz, Subset.rfl,
    v ∘ powerCoordinates k.e ∘ logParam s, ⟨differentiableOn_comp_power_logParam hs k.e_pos
      (hv.mono Branches.punctured_subset), ?_⟩, ?_⟩
  · intro w hw
    have hw' := logParam_mem_ball hs hw
    obtain ⟨h, h'⟩ := (hp _ (mapsTo_powerCoordinates_ball k.e_pos hw')).1
    exact ⟨h, h'.trans (congrArg A.point (L.map_chart k hk hw').symm)⟩
  · intro w hw
    rw [zero_add]
    exact (hp _ (mapsTo_powerCoordinates_ball k.e_pos (logParam_mem_ball hs hw))).2

end Uniformization
end Reduction.Modification
end UniformSkoda
