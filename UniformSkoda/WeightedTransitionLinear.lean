module

public import UniformSkoda.Forms.Coefficient
public import UniformSkoda.WeightedFlatten
public import UniformSkoda.WeightedGraphDensity

/-!
# The normal column in a graph transition

Li, (1)–(2), §3.1. Adjoin the first normal vector to the derivative of a
graph over the independent coordinates. This adds a column of determinant
one. Replacing the first row of the target differential by the base
differential then gives a second expansion of the same determinant.
The argument permits different numbers of vertical divisors on the two
charts and includes fibres of dimension zero.
-/

public section

noncomputable section

namespace UniformSkoda

variable {p q p' q' n : ℕ}

/-- Deleting the first entry of the ambient frame gives precisely the
ordered independent coordinates. -/
theorem ambientBasis_repr_succ (h : p + q = n) (w : Ambient p q) (j : Fin n) :
    (ambientBasis (congrArg (· + 1) h)).repr w j.succ =
      flatten h (independentProjection w) j := by
  obtain ⟨i, rfl⟩ := (independentIndex h).surjective j
  cases i with
  | inl i =>
    have he : (independentIndex h (.inl i)).succ =
        ambientIndex (congrArg (· + 1) h) (.inl (some i)) := by
      ext
      simp [ambientIndex, independentIndex]
    rw [he, flatten_inl]
    simp [ambientBasis, Module.Basis.repr_reindex, independentProjection]
  | inr i =>
    have he : (independentIndex h (.inr i)).succ =
        ambientIndex (congrArg (· + 1) h) (.inr i) := by
      ext
      simp [ambientIndex, independentIndex]
      omega
    rw [he, flatten_inr]
    simp [ambientBasis, Module.Basis.repr_reindex, independentProjection]

private theorem det_first_col (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : ∀ i : Fin n, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h, show Fin.succAbove (0 : Fin (n+1)) = Fin.succ from funext Fin.zero_succAbove]

private theorem det_first_row (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h, show Fin.succAbove (0 : Fin (n+1)) = Fin.succ from funext Fin.zero_succAbove]

private def normalGraph (h : p + q = n) (D : LogSpace p q →ₗ[ℂ] Ambient p q) :
    (Fin (n+1) → ℂ) →ₗ[ℂ] Ambient p q :=
  (Pi.basisFun ℂ (Fin (n+1))).constr ℂ
    (Fin.cons (ambientBasis (congrArg (· + 1) h) 0)
      (fun i => D ((flatten h).symm (Pi.basisFun ℂ (Fin n) i))))

private def normalBase (h : p + q = n) (T : Ambient p q →ₗ[ℂ] ℂ) :
    Ambient p q →ₗ[ℂ] (Fin (n+1) → ℂ) :=
  LinearMap.pi (Fin.cons T (fun i => (ambientBasis (congrArg (· + 1) h)).coord i.succ))

private theorem det_normalGraph (h : p + q = n) (D : LogSpace p q →ₗ[ℂ] Ambient p q)
    (hD : ∀ v, independentProjection (D v) = v) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (n+1))) (ambientBasis (congrArg (· + 1) h))
      (normalGraph h D)).det = 1 := by
  rw [det_first_col _ (by
    intro i
    simp only [LinearMap.toMatrix_apply, normalGraph, Module.Basis.constr_basis,
      Fin.cons_zero, Module.Basis.repr_self, Finsupp.single_apply, Fin.succ_ne_zero, ↓reduceIte])]
  have hm : (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (n+1)))
      (ambientBasis (congrArg (· + 1) h)) (normalGraph h D)).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply, normalGraph,
      Module.Basis.constr_basis, Fin.cons_succ]
    rw [ambientBasis_repr_succ h, hD,
      ContinuousLinearEquiv.apply_symm_apply]
    simp only [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  rw [hm, Matrix.det_one, mul_one]
  simp only [LinearMap.toMatrix_apply, normalGraph, Module.Basis.constr_basis,
    Fin.cons_zero, Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem det_normalBase (h : p + q = n) (T : Ambient p q →ₗ[ℂ] ℂ) :
    (LinearMap.toMatrix (ambientBasis (congrArg (· + 1) h)) (Pi.basisFun ℂ (Fin (n+1)))
      (normalBase h T)).det = T (ambientBasis (congrArg (· + 1) h) 0) := by
  rw [det_first_col _ (by
    intro i
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, normalBase, LinearMap.pi_apply,
      Fin.cons_succ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Fin.succ_ne_zero, ↓reduceIte])]
  have hm : (LinearMap.toMatrix (ambientBasis (congrArg (· + 1) h))
      (Pi.basisFun ℂ (Fin (n+1))) (normalBase h T)).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, normalBase,
      LinearMap.pi_apply, Fin.cons_succ, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Fin.succ_inj, Matrix.one_apply]
  rw [hm, Matrix.det_one, mul_one]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, normalBase, LinearMap.pi_apply,
    Fin.cons_zero]

/-- Comparison of the normal and tangential minors of a coordinate
change preserving a level set. The target base differential is `T`,
the ambient differential `A`, the graph differential `D` and the
independent differential in the common coordinates `J`. -/
theorem det_graph_linear (h : p + q = n) (h' : p' + q' = n)
    (T : Ambient p' q' →ₗ[ℂ] ℂ) (A : Ambient p q →ₗ[ℂ] Ambient p' q')
    (D : LogSpace p q →ₗ[ℂ] Ambient p q) (J : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hD : ∀ v, independentProjection (D v) = v) (hT : ∀ v, T (A (D v)) = 0)
    (hJ : ∀ v, flatten h' (independentProjection (A (D ((flatten h).symm v)))) = J v) :
    (LinearMap.toMatrix (ambientBasis (congrArg (· + 1) h))
      (ambientBasis (congrArg (· + 1) h')) A).det * T (Pi.single none 1, 0) =
      T (A (Pi.single none 1, 0)) * LinearMap.det J := by
  let b := Pi.basisFun ℂ (Fin (n+1))
  let H := (normalBase h' T).comp (A.comp (normalGraph h D))
  have hH : (LinearMap.toMatrix b b H).det =
      T (A (ambientBasis (congrArg (· + 1) h) 0)) * LinearMap.det J := by
    rw [det_first_row _ (by
      intro j
      simp only [H, b, LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearMap.comp_apply,
        normalGraph, Module.Basis.constr_basis, Fin.cons_succ, normalBase, LinearMap.pi_apply,
        Fin.cons_zero, hT])]
    have hm : (LinearMap.toMatrix b b H).submatrix Fin.succ Fin.succ =
        LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) J := by
      ext i j
      simp only [H, b, Matrix.submatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
        LinearMap.comp_apply, normalGraph, Module.Basis.constr_basis, Fin.cons_succ,
        normalBase, LinearMap.pi_apply, Module.Basis.coord_apply]
      rw [ambientBasis_repr_succ h', hJ]
    rw [hm, LinearMap.det_toMatrix]
    simp only [H, b, LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearMap.comp_apply,
      normalGraph, Module.Basis.constr_basis, Fin.cons_zero, normalBase, LinearMap.pi_apply]
  unfold H b at hH
  rw [LinearMap.toMatrix_comp _ (ambientBasis (congrArg (· + 1) h')),
    LinearMap.toMatrix_comp _ (ambientBasis (congrArg (· + 1) h)), Matrix.det_mul,
    Matrix.det_mul, det_normalGraph h D hD, det_normalBase, mul_one, mul_comm] at hH
  simpa only [show (0 : Fin (n+1)) = ⟨0, Nat.zero_lt_succ _⟩ from rfl,
    ambientBasis_zero] using hH

end UniformSkoda
