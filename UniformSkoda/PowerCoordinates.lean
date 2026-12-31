module

public import UniformSkoda.LogDomain
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Local power coordinates for a divisor with multiplicities

Li, §3.2. In the local finite cover each vertical coordinate is raised
to its own positive integral power. Transverse coordinates stay fixed.
The map is holomorphic and open even above the coordinate hyperplanes,
and maps the unit polydisc onto itself.
-/

public section

noncomputable section

open Set Metric Filter

namespace UniformSkoda

variable {p q : ℕ}

/-- The power map from the reduced chart to the original chart. -/
@[expose] def powerCoordinates (e : Option (Fin p) → ℕ) (z : Ambient p q) : Ambient p q :=
  (fun i => z.1 i ^ e i, z.2)

@[fun_prop] theorem continuous_powerCoordinates (e : Option (Fin p) → ℕ) :
    Continuous (powerCoordinates (q := q) e) := by
  unfold powerCoordinates
  fun_prop

@[fun_prop] theorem differentiable_powerCoordinates (e : Option (Fin p) → ℕ) :
    Differentiable ℂ (powerCoordinates (q := q) e) := by
  unfold powerCoordinates
  fun_prop

theorem differentiableOn_powerCoordinates (e : Option (Fin p) → ℕ)
    {U : Set (Ambient p q)} : DifferentiableOn ℂ (powerCoordinates e) U :=
  (differentiable_powerCoordinates e).differentiableOn

variable {e : Option (Fin p) → ℕ}

theorem powerCoordinates_zero (he : ∀ i, 0 < e i) :
    powerCoordinates e (0 : Ambient p q) = 0 :=
  Prod.ext (funext fun i => zero_pow (he i).ne') rfl

theorem powerCoordinates_mem_ball (he : ∀ i, 0 < e i) {z : Ambient p q} :
    powerCoordinates e z ∈ ball 0 1 ↔ z ∈ ball 0 1 := by
  simp only [powerCoordinates, mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    pi_norm_lt_iff zero_lt_one, norm_pow, fun i => pow_lt_one_iff_of_nonneg
      (norm_nonneg (z.1 i)) (he i).ne']

theorem powerCoordinates_mem_closedBall (he : ∀ i, 0 < e i) {z : Ambient p q} :
    powerCoordinates e z ∈ closedBall 0 1 ↔ z ∈ closedBall 0 1 := by
  simp only [powerCoordinates, mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one, norm_pow, fun i => pow_le_one_iff_of_nonneg
      (norm_nonneg (z.1 i)) (he i).ne']

theorem mapsTo_powerCoordinates_ball (he : ∀ i, 0 < e i) :
    MapsTo (powerCoordinates (q := q) e) (ball 0 1) (ball 0 1) :=
  fun _ => (powerCoordinates_mem_ball he).mpr

theorem mapsTo_powerCoordinates_closedBall (he : ∀ i, 0 < e i) :
    MapsTo (powerCoordinates (q := q) e) (closedBall 0 1) (closedBall 0 1) :=
  fun _ => (powerCoordinates_mem_closedBall he).mpr

theorem surjective_powerCoordinates (he : ∀ i, 0 < e i) :
    Function.Surjective (powerCoordinates (q := q) e) := by
  intro w
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (w.1 i) (he i)
  exact ⟨(z, w.2), Prod.ext (funext hz) rfl⟩

theorem image_powerCoordinates_ball (he : ∀ i, 0 < e i) :
    powerCoordinates (q := q) e '' ball 0 1 = ball 0 1 := by
  refine subset_antisymm (mapsTo_powerCoordinates_ball he).image_subset ?_
  intro w hw
  obtain ⟨z, rfl⟩ := surjective_powerCoordinates he w
  exact ⟨z, (powerCoordinates_mem_ball he).mp hw, rfl⟩

theorem isOpenMap_complex_pow {n : ℕ} (hn : 0 < n) : IsOpenMap (fun z : ℂ => z ^ n) := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => z ^ n) univ := by fun_prop
  refine ha.is_constant_or_isOpenMap.resolve_left ?_
  rintro ⟨c, hc⟩
  have h := (hc 0).trans (hc 1).symm
  rw [zero_pow hn.ne', one_pow] at h
  exact zero_ne_one h

theorem isOpenMap_powerCoordinates (he : ∀ i, 0 < e i) :
    IsOpenMap (powerCoordinates (q := q) e) := by
  have h : IsOpenMap (Pi.map (fun i (z : ℂ) => z ^ e i)) :=
    IsOpenMap.piMap (fun i => isOpenMap_complex_pow (he i))
      (.of_forall fun i w => IsAlgClosed.exists_pow_nat_eq w (he i))
  exact h.prodMap IsOpenMap.id

/-- A common ramification index converts the original product with
multiplicities into the corresponding power of a reduced product. -/
theorem powerCoordinates_equation {m : Option (Fin p) → ℕ} {N : ℕ}
    (h : ∀ i, e i * m i = N) {a b : ℂ} (hab : b ^ N = a) (z : Ambient p q) :
    a * (∏ i, (powerCoordinates e z).1 i ^ m i) = (b * ∏ i, z.1 i) ^ N := by
  simp only [powerCoordinates, ← pow_mul, h, Finset.prod_pow, mul_pow, hab]

end UniformSkoda
