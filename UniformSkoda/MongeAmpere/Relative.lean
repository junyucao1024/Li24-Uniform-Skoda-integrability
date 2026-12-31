module

public import UniformSkoda.MongeAmpere.ChangeAtlas
public import UniformSkoda.MongeAmpere.Corrected
public import UniformSkoda.MongeAmpere.LogUnit
public import UniformSkoda.Polarization.RelativePotential
import Mathlib.Tactic

/-!
# The change of the background form in Li §3.2

In the same intrinsic chart of the fibre, express the scaled relative
potential of the two systems of sections as a difference of weights
plus the log modulus of a holomorphic unit. Differentiation gives the
change of the Kähler form itself.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre
open Stacks.Ample

namespace UniformSkoda.Polarization.Sheaf.Embedding

open MongeAmpere

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
  {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {L : Z.Modules} [IsInvertibleModule Z L]
  {m k n : ℕ} (e : Embedding L (complexBase π) m) (f : Embedding L (complexBase π) k)
  {t : ℂ}

local notation "E" => toProjective (q := q) e.map e.projection_eq
local notation "F" => toProjective (q := q) f.map f.projection_eq

/-- Add this function to a potential relative to the second embedding
to obtain one relative to the first, up to a normalization constant. -/
@[expose] def offset (t : ℂ) (x : ComplexFibre π q) := e.relativePotential f x / logLength t

variable [ChartedSpace (MongeAmpere.Space n) (ComplexFibre π q)]
local notation "χ" => chartAt (MongeAmpere.Space n)

theorem compatible (he : MongeAmpere.Compatible n E) : MongeAmpere.Compatible n F :=
  compatible_change e.map e.projection_eq f.map f.projection_eq he

private theorem local_offset (hm : 0 < m) (hk : 0 < k) (he : MongeAmpere.Compatible n E)
    (t : ℂ) (x : ComplexFibre π q) {i : Fin e.d} {j : Fin f.d} (hi : E x ∈ patch i) (hj : F x ∈ patch j) :
    ContDiffAt ℝ ∞ (e.offset f t ∘ (χ x).symm) (χ x x) ∧
      mddbar n (e.offset f t) x = mddbar n (weight F k t j) x - mddbar n (weight E m t i) x := by
  let a := 2 / ((m : ℝ) * k) / logLength t
  let c := χ x
  let z := c x
  let u := weight E m t i ∘ c.symm
  let v := weight F k t j ∘ c.symm
  let g := fun w => SchemePoint.value (e.relative f i j) (c.symm w).val
  let l := fun w => Real.log ‖g w‖
  have hx : x ∈ c.source := mem_chart_source _ _
  have hz : z ∈ c.target := c.map_source hx
  have hinv : c.symm z = x := c.left_inv hx
  have ha : AnalyticAt ℂ g z := analytic_value e.map e.projection_eq (he.2 x) hz
    (e.relative f i j) (by rw [hinv]; exact e.mem_relative f hk hi)
  have hn : g z ≠ 0 := by
    unfold g
    rw [hinv]
    exact e.relative_ne_zero f hk hi hj
  have hu : ContDiffAt ℝ ∞ u z := he.weight_smooth hi m t
  have hv : ContDiffAt ℝ ∞ v z := (e.compatible f he).weight_smooth hj k t
  have hl : ContDiffAt ℝ ∞ l z := smooth_log_norm ha hn
  have hli : ContDiffAt ℝ ∞ (a • l) z := hl.const_smul a
  have hc := c.symm.continuousAt hz
  have hi' := (he.1.continuousAt.comp hc).eventually
    ((open_patch i).eventually_mem (show E (c.symm z) ∈ patch i by rwa [hinv]))
  have hj' := ((e.compatible f he).1.continuousAt.comp hc).eventually
    ((open_patch j).eventually_mem (show F (c.symm z) ∈ patch j by rwa [hinv]))
  have hloc : e.offset f t ∘ c.symm =ᶠ[𝓝 z] (v - u) + a • l := by
    filter_upwards [hi', hj'] with w hw hw'
    simp only [Function.comp_apply, offset, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, u, v, weight, g, l, a, e.relativePotential_eq f hm hk hw hw']
    ring
  refine ⟨((hv.sub hu).add hli).congr_of_eventuallyEq hloc, ?_⟩
  change ddbar (e.offset f t ∘ c.symm) z = ddbar v z - ddbar u z
  have h2 : 2 ≤ (∞ : ℕ∞ω) := by simp
  have hsub : ContDiffAt ℝ 2 (v - u) z := (hv.sub hu).of_le h2
  have hd : ddbar l z = 0 := ddbar_log_norm ha hn
  rw [ddbar_congr hloc, ddbar_add hsub (hli.of_le h2), ddbar_smul (hl.of_le h2),
    hd, smul_zero, add_zero, ddbar_sub (hv.of_le h2) (hu.of_le h2)]

variable [IsManifold 𝓘(ℂ, MongeAmpere.Space n) ω (ComplexFibre π q)] {Ω Ω' : KahlerForm n (ComplexFibre π q)}

theorem change_background (hm : 0 < m) (hk : 0 < k) (he : MongeAmpere.Compatible n E)
    (hΩ : IsFS E m t Ω) (hΩ' : IsFS F k t Ω') :
    ∃ hr : Ω.IsPotential (e.offset f t), Ω.perturb (e.offset f t) hr = Ω' := by
  have h (x : ComplexFibre π q) : ContMDiffAt 𝓘(ℝ, MongeAmpere.Space n) 𝓘(ℝ) ∞ (e.offset f t) x ∧
      Ω x + mddbar n (e.offset f t) x = Ω' x := by
    obtain ⟨i, hi⟩ := Projective.cover (E x)
    obtain ⟨j, hj⟩ := Projective.cover (F x)
    obtain ⟨hd, heq⟩ := e.local_offset f hm hk he t x hi hj
    exact ⟨smoothAt_iff.mpr hd, by rw [heq, ← hΩ _ i hi, ← hΩ' _ j hj, add_sub_cancel]⟩
  have hr : Ω.IsPotential (e.offset f t) := by
    refine ⟨fun y => (h y).1, fun y => ?_⟩
    change (Ω y + mddbar n (e.offset f t) y).IsPositive
    rw [(h y).2]
    exact Ω'.isPositive y
  exact ⟨hr, KahlerForm.ext fun y => (h y).2⟩

end UniformSkoda.Polarization.Sheaf.Embedding
