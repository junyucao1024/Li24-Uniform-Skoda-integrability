module

public import UniformSkoda.Snc.Atlas
public import UniformSkoda.Forms.CoordinatePshLog

/-!
# Singular potentials on a labelled SNC family

Li §2, (1) and Theorem 2.9. The test on the original fibre uses only
holomorphic curves in the total space with constant projection, and
local potentials of the background form. In the independent coordinates
of each adapted polydisc these are precisely the needed circle tests.
The test does not require the potential to be finite everywhere.
-/

public section
noncomputable section

open Set Metric PshLines
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- Normalized potentials in the metric of (1). Every holomorphic disc
in the fibre and in a single frame domain has subharmonic corrected
potential. This definition is independent of the adapted SNC atlas. -/
@[expose] def Normalized (t : ℂ) (u : X → EReal) : Prop :=
  UpperSemicontinuousOn u (S.fibre t) ∧ sSup (u '' S.fibre t) = 0 ∧
    ∀ V ∈ S.frames, ∀ Ω : Set ℂ, IsOpen Ω → ∀ f : ℂ → X,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω f Ω → MapsTo f Ω (S.fibre t ∩ V.domain) →
        CircleSubmeanOn (fun z => u (f z) + ((V.pot (f z) / logLength t : ℝ) : EReal)) Ω

variable {S} {t : ℂ} {u : X → EReal}

namespace Polydisc

variable (P : S.Polydisc)

/-- Holomorphic parametrization by the ordinary independent coordinates. -/
@[expose] def param (t : ℂ) : LogSpace P.p P.q → X := P.map ∘ cartesianFibre (t / P.a)

theorem analytic_param (t : ℂ) :
    ContMDiffOn 𝓘(ℂ, LogSpace P.p P.q) 𝓘(ℂ, E) ω (P.param t)
      (independentDomain P.p P.q (t / P.a)) := by
  intro z hz
  have h : ContDiffAt ℂ ω (cartesianFibre (t / P.a)) z :=
    (analyticAt_cartesianFibre (t / P.a) hz.1).contDiffAt
  exact ((P.analytic _ (ball_subset_closedBall hz.2)).comp z h.contMDiffAt).contMDiffWithinAt

theorem param_mem (t : ℂ) {z : LogSpace P.p P.q}
    (hz : z ∈ independentDomain P.p P.q (t / P.a)) : P.param t z ∈ S.fibre t := by
  change S.π (P.map (cartesianFibre (t / P.a) z)) = t
  rw [P.equation _ (ball_subset_closedBall hz.2), prod_cartesianFibre _ hz.1,
    mul_div_cancel₀ _ P.a_ne]

theorem mapsTo_param {V : Frame X} (hm : MapsTo P.map (closedBall 0 1) V.domain) (t : ℂ) :
    MapsTo (P.param t) (independentDomain P.p P.q (t / P.a)) (S.fibre t ∩ V.domain) :=
  fun _ hz => ⟨P.param_mem t hz, hm (ball_subset_closedBall hz.2)⟩

theorem coordinatePsh {V : Frame X} (hV : V ∈ S.frames)
    (hm : MapsTo P.map (closedBall 0 1) V.domain) (hu : S.Normalized t u) :
    (P.toChart V hm).CoordinatePsh t u := by
  have hd := P.analytic_param t
  have hc := hd.continuousOn
  have hmap := P.mapsTo_param hm t
  have hphi : ContinuousOn (fun z => V.pot (P.param t z) / logLength t)
      (independentDomain P.p P.q (t / P.a)) :=
    (V.continuous.comp hc (fun _ hz => (hmap hz).2)).div_const _
  refine ⟨?_, upperSemicontinuousOn_add_coe (hu.1.comp hc (fun _ hz => (hmap hz).1)) hphi, ?_⟩
  · intro z hz
    have h : u (P.param t z) ≤ 0 :=
      (le_sSup (mem_image_of_mem u (hmap hz).1)).trans_eq hu.2.1
    exact EReal.add_ne_top (h.trans_lt EReal.zero_lt_top).ne (EReal.coe_ne_top _)
  · intro Ω hΩ f hf hf'
    have ha : ContDiffOn ℂ ω f Ω := fun z hz =>
      (hf.analyticAt (hΩ.mem_nhds hz)).contDiffAt.contDiffWithinAt
    exact hu.2.2 V hV Ω hΩ (P.param t ∘ f) (hd.comp ha.contMDiffOn hf') (hmap.comp hf')

end Polydisc

/-- The test on the original space supplies the Cartesian PSH tests
in the constructed model. -/
theorem Normalized.coordinateNormalized (hu : S.Normalized t u) :
    S.model.CoordinateNormalized t u := by
  refine ⟨hu.1, hu.2.1, ?_⟩
  rintro _ ⟨P, V, hV, hm, rfl⟩
  exact P.coordinatePsh hV hm hu

theorem Normalized.model (hu : S.Normalized t u) (ht : t ≠ 0) : S.model.Normalized t u :=
  hu.coordinateNormalized.normalized ht

end UniformSkoda.Snc.Family
