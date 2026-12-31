module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-!
# Fixed complex directions near a positive definite Hermitian matrix

For the distributional integration by parts in Li §2.3, Proposition 2.4,
the coefficient matrix varies but a plurisubharmonicity test uses a
fixed complex direction. We construct finitely many such directions.
The scalar coefficients are smooth on the whole matrix space and
strictly positive on a common neighbourhood. The expansion is exact
on every Hermitian matrix.
-/

public section
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Elementwise ComplexOrder ContDiff Topology

namespace UniformSkoda.Integration

namespace Cone

/-- Four directions built from two columns, evaluated at one row. -/
private def direction (k : Fin 4) (x y : ℂ) : ℂ :=
  ![x + y, x - y, x + Complex.I * y, x - Complex.I * y] k

/-- A common positive offset allows either sign of a perturbation. -/
private def weight (k : Fin 4) (b : ℝ) (z : ℂ) : ℝ :=
  ![b + z.re / 4, b - z.re / 4, b - z.im / 4, b + z.im / 4] k

private theorem weight_zero (k : Fin 4) (b : ℝ) : weight k b 0 = b := by
  fin_cases k <;> simp [weight]

private theorem weight_smooth (k : Fin 4) (b : ℝ) : ContDiff ℝ ∞ (weight k b) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold weight
  fin_cases k <;> simp <;> fun_prop

/-- Complex polarization, including the contribution of the offset. -/
private theorem four_terms (b : ℝ) (z x y u v : ℂ) :
    ∑ k, (weight k b z : ℂ) * direction k x y * star (direction k u v) =
      4 * (b : ℂ) * (x * star u + y * star v) +
        (z * x * star v + star z * y * star u) / 2 := by
  simp [Fin.sum_univ_succ, direction, weight]
  apply Complex.ext <;> simp <;> ring

variable {ι : Type*} [Fintype ι]

private def offset (ι : Type*) [Fintype ι] : ℝ := 1 / (8 * Fintype.card ι)

private theorem offset_pos (i : ι) : 0 < offset ι := by
  let : Nonempty ι := ⟨i⟩
  unfold offset
  positivity

private theorem sum_offset (r : ι) (f : ι → ℂ) :
    ∑ i, ∑ j, 4 * (offset ι : ℂ) * (f i + f j) = ∑ i, f i := by
  let : Nonempty ι := ⟨r⟩
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by positivity
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, offset, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp
  ring

private theorem sum_perturbation (B E : Matrix ι ι ℂ) (hE : E.IsHermitian) (r s : ι) :
    ∑ i, ∑ j, (E i j * B r i * star (B s j) + star (E i j) * B r j * star (B s i)) / 2 =
      (B * E * Bᴴ) r s := by
  have hs : ∑ i, ∑ j, E i j * B r i * star (B s j) = (B * E * Bᴴ) r s := by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hs' : ∑ i, ∑ j, E j i * B r j * star (B s i) = (B * E * Bᴴ) r s := by
    rw [Finset.sum_comm]
    exact hs
  simp only [← Finset.sum_div, Finset.sum_add_distrib, hE.apply, hs, hs']
  ring

private def atom (B : Matrix ι ι ℂ) (k : ι × ι × Fin 4) (r : ι) :=
  direction k.2.2 (B r k.1) (B r k.2.1)

private def coefficient (E : Matrix ι ι ℂ) (k : ι × ι × Fin 4) :=
  weight k.2.2 (offset ι) (E k.1 k.2.1)

/-- The offset contributes the Gram matrix of the columns. The
remaining terms give exactly the Hermitian perturbation. -/
private theorem expansion (B E : Matrix ι ι ℂ) (hE : E.IsHermitian) (r s : ι) :
    ∑ k, (coefficient E k : ℂ) * atom B k r * star (atom B k s) =
      (B * Bᴴ + B * E * Bᴴ) r s := by
  simp only [Fintype.sum_prod_type, coefficient, atom, four_terms, Finset.sum_add_distrib]
  rw [sum_offset r (fun i => B r i * star (B s i)), sum_perturbation B E hE]
  rfl

private def perturb (A R M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  R * (M - A) * Rᴴ

private theorem perturb_smooth (A R : Matrix ι ι ℂ) :
    ContDiff ℝ ∞ (perturb A R) := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun M := R * M * Rᴴ
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  exact L.toContinuousLinearMap.contDiff.comp
    (show ContDiff ℝ ∞ (fun M : Matrix ι ι ℂ => M - A) from contDiff_id.sub contDiff_const)

private theorem coefficient_smooth (A R : Matrix ι ι ℂ) (k : ι × ι × Fin 4) :
    ContDiff ℝ ∞ (fun M => coefficient (perturb A R M) k) :=
  (weight_smooth k.2.2 (offset ι)).comp
    ((entryLinearMap ℝ ℂ k.1 k.2.1).toContinuousLinearMap.contDiff.comp (perturb_smooth A R))

private theorem coefficient_pos (A R : Matrix ι ι ℂ) :
    ∀ᶠ M in 𝓝 A, ∀ k, 0 < coefficient (perturb A R M) k := by
  refine eventually_all.mpr fun k =>
    (coefficient_smooth A R k).continuous.continuousAt.eventually (lt_mem_nhds ?_)
  simpa [coefficient, perturb, weight_zero] using offset_pos k.1

private theorem perturb_hermitian {A M : Matrix ι ι ℂ} (R : Matrix ι ι ℂ)
    (ha : A.IsHermitian) (hm : M.IsHermitian) :
    (perturb A R M).IsHermitian := by
  unfold IsHermitian perturb
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (hm.sub ha).eq, Matrix.mul_assoc]

variable [DecidableEq ι]

private theorem reconstruct {A B R : Matrix ι ι ℂ} (M : Matrix ι ι ℂ)
    (hA : B * Bᴴ = A) (hB : B * R = 1) :
    B * Bᴴ + B * perturb A R M * Bᴴ = M := by
  have hC : Rᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, hB, conjTranspose_one]
  rw [hA, perturb, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B, hB, Matrix.one_mul,
    Matrix.mul_assoc, hC, Matrix.mul_one, add_sub_cancel]

open scoped MatrixOrder in
private theorem factor {A : Matrix ι ι ℂ} (ha : A.PosDef) :
    ∃ B R : Matrix ι ι ℂ, B * Bᴴ = A ∧ B * R = 1 := by
  let B := CFC.sqrt A
  have hs : B * Bᴴ = A := by
    rw [show Bᴴ = B from (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg
  refine ⟨B, Bᴴ * A⁻¹, hs, ?_⟩
  rw [← Matrix.mul_assoc, hs, Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)]

end Cone

open Cone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- A single list of at most four directions per ordered pair of
indices spans the Hermitian matrices. The associated smooth coefficient
functions are strictly positive on a common neighbourhood of `A`. -/
theorem exists_local_cone_strict (h : A.PosDef) :
    ∃ (m : ℕ) (v : Fin m → ι → ℂ) (c : Fin m → Matrix ι ι ℂ → ℝ),
      m = Fintype.card ι * (Fintype.card ι * 4) ∧
      (∀ k, ContDiff ℝ ∞ (c k)) ∧
      (∀ᶠ M in 𝓝 A, ∀ k, 0 < c k M) ∧
      ∀ M : Matrix ι ι ℂ, M.IsHermitian → ∀ i j,
        M i j = ∑ k, (c k M : ℂ) * v k i * star (v k j) := by
  obtain ⟨B, R, hA, hB⟩ := factor h
  let e := (Fintype.equivFin (ι × ι × Fin 4)).symm
  refine ⟨_, fun k => atom B (e k), fun k M => coefficient (perturb A R M) (e k),
    by simp, fun k => coefficient_smooth A R (e k), ?_, ?_⟩
  · exact (coefficient_pos A R).mono fun _ hM k => hM (e k)
  · intro M hM i j
    have hE := perturb_hermitian R h.isHermitian hM
    have he := expansion B _ hE i j
    rw [reconstruct M hA hB] at he
    exact he.symm.trans (e.sum_comp
      (fun k => (coefficient (perturb A R M) k : ℂ) * atom B k i * star (atom B k j))).symm

/-- Local smooth decomposition into fixed complex rank-one directions,
in the form used to pass from line tests to variable coefficients. -/
theorem exists_local_cone (h : A.PosDef) :
    ∃ (m : ℕ) (v : Fin m → ι → ℂ) (c : Fin m → Matrix ι ι ℂ → ℝ),
      (∀ k, ContDiff ℝ ∞ (c k)) ∧
      ∀ᶠ M in 𝓝 A, M.IsHermitian →
        (∀ k, 0 ≤ c k M) ∧
          ∀ i j, M i j = ∑ k, (c k M : ℂ) * v k i * star (v k j) := by
  obtain ⟨m, v, c, -, hc, hp, he⟩ := exists_local_cone_strict h
  exact ⟨m, v, c, hc, hp.mono fun M hM hh => ⟨fun k => (hM k).le, he M hh⟩⟩

/-- Entrywise smooth Hermitian fields admit the decomposition on a
smaller open chart. Only the matrix at the centre has to be positive
definite. The identity continues to hold on the starting chart. -/
theorem exists_local_cone_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {x : E} {M : E → Matrix ι ι ℂ}
    (ho : IsOpen U) (hx : x ∈ U) (hd : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) U)
    (hh : ∀ y ∈ U, (M y).IsHermitian) (hp : (M x).PosDef) :
    ∃ (V : Set E) (m : ℕ) (v : Fin m → ι → ℂ) (c : Fin m → E → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      (∀ k, ContDiffOn ℝ ∞ (c k) U) ∧
      (∀ y ∈ V, ∀ k, 0 < c k y) ∧
      ∀ y ∈ U, ∀ i j, M y i j = ∑ k, (c k y : ℂ) * v k i * star (v k j) := by
  have hM : ContDiffOn ℝ ∞ M U :=
    show ContDiffOn ℝ ∞ (fun y i j => M y i j) U from
      contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hd i)
  obtain ⟨m, v, c, -, hc, hn, he⟩ := exists_local_cone_strict hp
  have hV := (ho.eventually_mem hx).and
    ((hM.continuousOn.continuousAt (ho.mem_nhds hx)).eventually hn)
  obtain ⟨V, hv, hv', hVx⟩ := eventually_nhds_iff.mp hV
  exact ⟨V, m, v, fun k => c k ∘ M, hv', hVx, fun y hy => (hv y hy).1,
    fun k => (hc k).comp_contDiffOn hM, fun y hy => (hv y hy).2, fun y hy => he _ (hh y hy)⟩

end UniformSkoda.Integration
