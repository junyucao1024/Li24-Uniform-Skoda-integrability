module

public import UniformSkoda.WeightedComponents
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Ordinary simple normal crossings data

Li §2, before Lemma 2.1 and in Theorem 2.9. The central divisor has
labelled components. In arbitrary holomorphic coordinates its local
equation is the product of the coordinates defining these components
times a nonvanishing holomorphic function. Neither unit polydiscs nor
choices of logarithms enter the input. The potentials of the fixed
background form are given on open subsets of the total space. Only
their continuity will be used.
-/

public section
noncomputable section

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Snc

/-- A local potential of the fixed form before division by the base
logarithm. Its values outside the frame domain are immaterial. -/
structure Frame (X : Type*) [TopologicalSpace X] where
  domain : Set X
  isOpen : IsOpen domain
  pot : X → ℝ
  continuous : ContinuousOn pot domain

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}

/-- A simple normal crossings equation as a germ. Only the coordinates
in `J` have to vanish at the centre, and the chart may be arbitrarily
small. Each of these coordinates names a distinct global component. -/
@[expose] def SimpleAt (ψ : E ≃L[ℂ] (Fin d → ℂ)) (π : X → ℂ) (D : I → Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X E, e ∈ maximalAtlas 𝓘(ℂ, E) ω X ∧ x ∈ e.source ∧
    ∃ (J : Finset (Fin d)) (label : J ↪ I) (u : X → ℂ),
      (∀ j : J, ψ (e x) j = 0) ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, π y = u y * ∏ j : J, ψ (e y) j ∧
        ∀ i, y ∈ D i ↔ ∃ j : J, label j = i ∧ ψ (e y) j = 0

/-- The family near the central fibre. Properness and connectedness
are only needed near the marked parameter. The dimension `d` counts
the total space, including the base direction. -/
structure Family (E X I : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (d : ℕ) where
  ψ : E ≃L[ℂ] (Fin d → ℂ)
  π : X → ℂ
  continuous : Continuous π
  proper : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ)
  connected : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t})
  component : I → Set X
  nonempty : ∀ i, (component i).Nonempty
  vertical : ∀ i, component i ⊆ π ⁻¹' {0}
  simple : ∀ x, π x = 0 → SimpleAt ψ π component x
  frames : Set (Frame X)
  covered : ∀ x, π x = 0 → ∃ V ∈ frames, x ∈ V.domain

namespace Family

variable (S : Family E X I d)

/-- The actual fibre in the original space. -/
@[expose] def fibre (t : ℂ) : Set X := S.π ⁻¹' {t}

/-- The locus where two distinct global components meet. -/
@[expose] def crossings : Set X :=
  {x | ∃ i j, i ≠ j ∧ x ∈ S.component i ∧ x ∈ S.component j}

/-- The exponent of Li (4), independent of choices of coordinates. -/
@[expose] def exponent [Fintype I] (a : I → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun J : Finset I =>
    J.Nonempty ∧ (∃ x, ∀ i ∈ J, x ∈ S.component i) ∧ ∀ i ∈ J, a i = 0).sup
      fun J => J.card - 1

/-- A normalized adapted chart. Its coordinate map extends to an open
neighbourhood of the closed unit polydisc. The nonzero scale factor
depends on the choice of that neighbourhood. -/
structure Polydisc where
  p : ℕ
  q : ℕ
  dim : p + q + 1 = d
  map : OpenPartialHomeomorph (Ambient p q) X
  source : closedBall 0 1 ⊆ map.source
  analytic : ∀ z ∈ closedBall 0 1, ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω map z
  inverse : ∀ z ∈ closedBall 0 1, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω map.symm (map z)
  a : ℂ
  a_ne : a ≠ 0
  equation : ∀ z ∈ closedBall 0 1, S.π (map z) = a * ∏ i, z.1 i
  label : Option (Fin p) ↪ I
  branches : ∀ z ∈ closedBall 0 1, ∀ i, map z ∈ S.component i ↔
    ∃ j, label j = i ∧ z.1 j = 0

namespace Polydisc

variable {S} (P : S.Polydisc)

theorem centre : S.π (P.map 0) = 0 := by
  rw [P.equation _ (mem_closedBall_self zero_le_one), Fintype.prod_option]
  simp

theorem crossing {z : Ambient P.p P.q} (hz : z ∈ closedBall 0 1) :
    P.map z ∈ S.crossings ↔ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0 := by
  simp only [crossings, mem_ofPred_eq, P.branches z hz]
  constructor
  · rintro ⟨_, _, h, ⟨i, rfl, hi⟩, ⟨j, rfl, hj⟩⟩
    exact ⟨i, j, fun he => h (congrArg P.label he), hi, hj⟩
  · rintro ⟨i, j, h, hi, hj⟩
    exact ⟨_, _, P.label.injective.ne h, ⟨i, rfl, hi⟩, ⟨j, rfl, hj⟩⟩

/-- Restrict a potential in a fixed frame to a compatible polydisc. -/
@[expose] def toChart (V : Frame X) (hm : MapsTo P.map (closedBall 0 1) V.domain) :
    Chart X where
  p := P.p
  q := P.q
  a := P.a
  a_ne := P.a_ne
  map := P.map
  continuous := P.map.continuousOn.mono (ball_subset_closedBall.trans P.source)
  opens _ ho hs := P.map.isOpen_image_of_subset_source ho
    (hs.trans (ball_subset_closedBall.trans P.source))
  pot := V.pot ∘ P.map
  pot_cont := V.continuous.comp (P.map.continuousOn.mono P.source) hm

/-- The small compact coordinate region in (4). -/
@[expose] def coreDomain : Set (Ambient P.p P.q) :=
  {z | (∀ j, ‖z.1 j‖ ≤ Real.exp (-(P.p + 4 : ℝ))) ∧ ‖z.2‖ ≤ 1/4}

/-- The image of the compact coordinate region. -/
@[expose] def core : Set X := P.map '' P.coreDomain

end Polydisc

end Family

end UniformSkoda.Snc
