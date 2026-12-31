module

public import UniformSkoda.Kummer.Model
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite diagonal rotations in a Kummer chart

A rotation has an independent root of unity in each vertical
coordinate. Its character is the product of these roots. The kernel
preserves a fixed phase of the reduced product, while other rotations
relate different choices of the phase.
-/

public section
noncomputable section

open Set Metric Topology

namespace UniformSkoda.Kummer

variable {p q : ℕ}

abbrev Exponents (p : ℕ) := Option (Fin p) → ℕ+

/-- The product of the groups of roots of unity attached to the
coordinate powers. -/
abbrev Rotations (e : Exponents p) := ∀ i, rootsOfUnity (e i : ℕ) ℂ

/-- The scalar by which the reduced product changes. -/
@[expose] def character (e : Exponents p) : Rotations e →* ℂ where
  toFun ζ := ∏ i, ((ζ i : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' ζ η := by simp [Finset.prod_mul_distrib]

/-- The root-of-unity tuples with product one. -/
abbrev DeckGroup (e : Exponents p) := ↥(character e).ker

theorem finite_rotations (e : Exponents p) : Finite (Rotations e) := by
  unfold Rotations
  infer_instance

theorem finite_deckGroup (e : Exponents p) : Finite (DeckGroup e) := by
  have := finite_rotations e
  infer_instance

variable {e : Exponents p}

/-- Vertical rotation, with all transverse coordinates fixed. -/
@[expose] def rotate (ζ : Rotations e) (z : Ambient p q) : Ambient p q :=
  (fun i => ((ζ i : ℂˣ) : ℂ) * z.1 i, z.2)

theorem rotate_one (z : Ambient p q) : rotate (1 : Rotations e) z = z := by
  simp [rotate]

theorem rotate_mul (ζ η : Rotations e) (z : Ambient p q) :
    rotate (ζ * η) z = rotate ζ (rotate η z) := by
  simp [rotate, mul_assoc]

theorem continuous_rotate (ζ : Rotations e) : Continuous (rotate (q := q) ζ) := by
  unfold rotate
  fun_prop

theorem rotate_mem_ball (ζ : Rotations e) {z : Ambient p q} :
    rotate ζ z ∈ ball 0 1 ↔ z ∈ ball 0 1 := by
  have h (i) : ‖((ζ i : ℂˣ) : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (ζ i).property
  simp only [rotate, mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    pi_norm_lt_iff zero_lt_one, norm_mul, h, one_mul]

theorem rotate_power (ζ : Rotations e) (z : Ambient p q) :
    powerCoordinates (fun i => (e i : ℕ)) (rotate ζ z) =
      powerCoordinates (fun i => (e i : ℕ)) z := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [powerCoordinates, rotate, mul_pow, (mem_rootsOfUnity' _ _).mp (ζ i).property, one_mul]

theorem prod_rotate (ζ : Rotations e) (z : Ambient p q) :
    (∏ i, (rotate ζ z).1 i) = character e ζ * ∏ i, z.1 i := by
  simp only [rotate, Finset.prod_mul_distrib]
  rfl

/-- The possible identifications between two phases in the same old
chart. The product constraint persists when coordinates vanish. -/
@[expose] def matching (e : Exponents p) (b b' : ℂ) : Set (Ambient p q × Ambient p q) :=
  {w | ∃ ζ : Rotations e, b' * character e ζ = b ∧ rotate ζ w.1 = w.2}

/-- A finite union of closed graphs of rotations. -/
theorem isClosed_matching (e : Exponents p) (b b' : ℂ) :
    IsClosed (matching (q := q) e b b') := by
  have := finite_rotations e
  let G := {ζ : Rotations e // b' * character e ζ = b}
  have h : matching (q := q) e b b' =
      ⋃ ζ : G, {w : Ambient p q × Ambient p q | rotate ζ.val w.1 = w.2} := by
    ext w
    simp only [matching, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨ζ, hζ, h⟩ => ⟨⟨ζ, hζ⟩, h⟩, fun ⟨ζ, h⟩ => ⟨ζ.val, ζ.property, h⟩⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun ζ =>
    isClosed_eq ((continuous_rotate ζ.val).comp continuous_fst) continuous_snd

/-- Away from zero the rotation is given by coordinate ratios. -/
theorem mem_matching_of_nonzero {z z' : Ambient p q} {b b' : ℂ}
    (hz : ∀ i, z.1 i ≠ 0) (hz' : ∀ i, z'.1 i ≠ 0)
    (hp : powerCoordinates (fun i => (e i : ℕ)) z = powerCoordinates (fun i => (e i : ℕ)) z')
    (hb : b * ∏ i, z.1 i = b' * ∏ i, z'.1 i) :
    (z, z') ∈ matching e b b' := by
  let ζ : Rotations e := fun i =>
    ⟨Units.mk0 (z'.1 i / z.1 i) (div_ne_zero (hz' i) (hz i)), by
      apply (mem_rootsOfUnity' _ _).mpr
      change (z'.1 i / z.1 i) ^ (e i : ℕ) = 1
      have h : z.1 i ^ (e i : ℕ) = z'.1 i ^ (e i : ℕ) := congrFun (congrArg Prod.fst hp) i
      rw [div_pow, ← h, div_self (pow_ne_zero _ (hz i))]⟩
  have hs := congrArg Prod.snd hp
  have he : rotate ζ z = z' :=
    Prod.ext (funext fun i => div_mul_cancel₀ _ (hz i)) hs
  refine ⟨ζ, ?_, he⟩
  rw [← he, prod_rotate, ← mul_assoc] at hb
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hz i) hb.symm

end UniformSkoda.Kummer
