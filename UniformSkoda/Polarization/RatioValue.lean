module

public import UniformSkoda.Polarization.SheafEmbedding
public import UniformSkoda.Punctured.ComplexFibre

/-!
# Ratios between two projective linear systems

Li §3.2. If two systems present powers `m` and `n` of the same line
bundle, the functions `fⱼᵐ / eᵢⁿ` are regular where `eᵢ` generates.
Compute their values in a common frame at each complex point. These
computations identify the homogeneous coordinates of each immersion
and compare the Fubini–Study potentials across the two immersions.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre

namespace UniformSkoda.Polarization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {Z : Scheme.{0}} {m n : ℕ}

theorem Bundle.Section.value_mul_ratio {ι : Type} {B : Bundle Z ι}
    (s t : B.Section m) {x : SchemePoint Z} {k : ι}
    (hk : x.base ∈ B.U k) (hs : x.base ∈ s.locus) :
    SchemePoint.value (s.val k) x * SchemePoint.value (s.ratio t) x =
      SchemePoint.value (t.val k) x := by
  have hx : x.base ∈ B.U k ⊓ s.locus := ⟨hk, hs⟩
  have h := congrArg (x.evalAt hx) (s.mul_ratio t k inf_le_left inf_le_right)
  rw [map_mul, ← SchemePoint.value_of_mem hx, ← SchemePoint.value_of_mem hx,
    ← SchemePoint.value_of_mem hx, SchemePoint.value_restrict _ _ hx,
    SchemePoint.value_restrict _ _ hx, SchemePoint.value_restrict _ _ hx] at h
  exact h

namespace Sheaf.Embedding

variable {L : Z.Modules} [IsInvertibleModule Z L] {σ : Z ⟶ ground}
    (e : Embedding L σ m) (f : Embedding L σ n)

/-- The homogeneous coordinate as a section in the frames of `L`. -/
@[expose] def sec (i : Fin e.d) := sectionEquiv L m (e.sections i)

theorem locus_sec (i : Fin e.d) : (e.sec i).locus = e.map ⁻¹ᵁ standard ℂ i :=
  (sectionEquiv_locus L m (e.sections i)).trans (e.nonvanishing i).symm

/-- The numerator and denominator are both sections of `L^(mn)`. -/
@[expose] def relative (i : Fin e.d) (j : Fin f.d) :
    Γ(Z, ((e.sec i).pow n).locus) :=
  ((e.sec i).pow n).ratio (((f.sec j).pow m).cast (Nat.mul_comm n m))

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {π : Z ⟶ (curve p).toScheme}
    (e : Embedding L (complexBase π) m) (f : Embedding L (complexBase π) n)
    {x : ComplexFibre π q} {i : Fin e.d} {j : Fin f.d}

/-- Simultaneously evaluate every coordinate using one frame of `L`
at the point. The frame is also the same for the other embedding. -/
@[expose] def vector (x : ComplexFibre π q) : Vec e.d :=
  fun i => SchemePoint.value ((e.sec i).val x.val.base) x.val

private theorem point_eq (x : ComplexFibre π q) :
    SchemePoint.ofProjective (toProjective e.map e.projection_eq x) =
      SchemePoint.map e.map x.val :=
  SchemePoint.ext (point_toProjective e.map e.projection_eq x)

theorem mem_sec_iff :
    x.val.base ∈ (e.sec i).locus ↔ toProjective e.map e.projection_eq x ∈ patch i := by
  rw [locus_sec, ← SchemePoint.ofProjective_mem, e.point_eq]
  rfl

theorem mem_relative (_f : Embedding L (complexBase π) n) (hn : 0 < n)
    (hi : toProjective e.map e.projection_eq x ∈ patch i) :
    x.val.base ∈ ((e.sec i).pow n).locus := by
  rw [Bundle.Section.locus_pow _ hn]
  exact e.mem_sec_iff.mpr hi

theorem vector_ne_zero_iff :
    e.vector x i ≠ 0 ↔ toProjective e.map e.projection_eq x ∈ patch i := by
  rw [vector, SchemePoint.value_ne_zero_iff, ← Bundle.Section.inf_locus, ← e.mem_sec_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_chartOpen L x.val.base, h⟩⟩

theorem vector_ne_zero (hi : toProjective e.map e.projection_eq x ∈ patch i) :
    e.vector x i ≠ 0 := e.vector_ne_zero_iff.mpr hi

theorem vector_ne_zero' (x : ComplexFibre π q) : e.vector x ≠ 0 := by
  obtain ⟨i, hi⟩ := Projective.cover (toProjective e.map e.projection_eq x)
  exact fun h => e.vector_ne_zero hi (congrFun h i)

theorem value_relative (hn : 0 < n) (hi : toProjective e.map e.projection_eq x ∈ patch i)
    (j : Fin f.d) :
    SchemePoint.value (e.relative f i j) x.val = (f.vector x j) ^ m / (e.vector x i) ^ n := by
  have hk : x.val.base ∈ (bundle L).U x.val.base := mem_chartOpen L _
  apply (eq_div_iff (pow_ne_zero n (e.vector_ne_zero hi))).mpr
  rw [mul_comm]
  have h := ((e.sec i).pow n).value_mul_ratio (((f.sec j).pow m).cast (Nat.mul_comm n m))
    hk (e.mem_relative f hn hi)
  change SchemePoint.value (((e.sec i).val x.val.base)^n) x.val * _ =
    SchemePoint.value (((f.sec j).val x.val.base)^m) x.val at h
  rw [SchemePoint.value_of_mem hk, SchemePoint.value_of_mem hk, map_pow, map_pow] at h
  rw [vector, vector, SchemePoint.value_of_mem hk, SchemePoint.value_of_mem hk]
  exact h

private theorem coordinate (hi : toProjective e.map e.projection_eq x ∈ patch i)
    (j : Fin e.d) :
    SchemePoint.value ((e.sec i).ratio (e.sec j)) x.val =
      lift i (toProjective e.map e.projection_eq x) j := by
  have hw := (e.locus_sec i).ge
  have h := (sectionEquiv_ratio_eq_iff L m (e.sections i) (e.sections j) hw
    (e.map.app _ (sectionMap ℂ i (MvPolynomial.X j)))).mpr (e.coordinates i j)
  have hx : x.val.base ∈ e.map ⁻¹ᵁ standard ℂ i := by
    rw [← e.locus_sec]
    exact e.mem_sec_iff.mpr hi
  rw [← SchemePoint.value_coordinate hi, e.point_eq, SchemePoint.value_map, ← h,
    SchemePoint.value_restrict _ _ hx]
  rfl

theorem lift_eq (hi : toProjective e.map e.projection_eq x ∈ patch i) :
    lift i (toProjective e.map e.projection_eq x) = (e.vector x i)⁻¹ • e.vector x := by
  funext j
  rw [Pi.smul_apply, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ (e.vector_ne_zero hi),
    ← e.coordinate hi j]
  exact ((e.sec i).value_mul_ratio (e.sec j) (mem_chartOpen L _) (e.mem_sec_iff.mpr hi)).symm

theorem exists_small_lift (x : ComplexFibre π q) :
    ∃ i, toProjective e.map e.projection_eq x ∈ patch i ∧
      ‖lift i (toProjective e.map e.projection_eq x)‖ ≤ 1 := by
  obtain ⟨j, hj⟩ := Projective.cover (toProjective e.map e.projection_eq x)
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => ‖e.vector x k‖)
    ⟨j, Finset.mem_univ _⟩
  have hpos : 0 < ‖e.vector x i‖ :=
    (norm_pos_iff.mpr (e.vector_ne_zero hj)).trans_le (hmax j (Finset.mem_univ _))
  have hi := e.vector_ne_zero_iff.mp (norm_pos_iff.mp hpos)
  refine ⟨i, hi, ?_⟩
  rw [e.lift_eq hi, norm_smul, norm_inv]
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact (pi_norm_le_iff_of_nonneg hpos.le).mpr fun k => hmax k (Finset.mem_univ _)

end Sheaf.Embedding
end UniformSkoda.Polarization
