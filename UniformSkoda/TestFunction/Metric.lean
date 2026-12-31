module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Hermitian frames and uniform metric comparison

For the trace estimate in Li §2.1, a complex tangent plane varies with
the point but the ambient metric is fixed on the total space. We pull
an orthonormal basis back from the Euclidean image of each plane. One
constant on a compact coordinate neighbourhood bounds all the frame
vectors and all the coefficient norms, independently of the choice of
plane and frame.
-/

public section
noncomputable section

open Set Metric

namespace UniformSkoda.TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

/-- A positive definite Hermitian squared length, presented as the
pullback of the Euclidean squared length by a linear embedding. -/
@[expose] def IsHermitian (Q : E → ℝ) : Prop :=
  ∃ (d : ℕ) (L : E →ₗ[ℂ] EuclideanSpace ℂ (Fin d)),
    Function.Injective L ∧ ∀ v, Q v = ‖L v‖ ^ 2

/-- An orthonormal frame for the restriction of `Q` to the plane `T`.
The norm identity is stated for all complex linear combinations. -/
structure IsFrame (Q : E → ℝ) (T : Submodule ℂ E) (e : Fin n → E) : Prop where
  mem : ∀ j, e j ∈ T
  span : ∀ v ∈ T, ∃ c : Fin n → ℂ, ∑ j, c j • e j = v
  norm_sq : ∀ c : Fin n → ℂ, Q (∑ j, c j • e j) = ∑ j, ‖c j‖ ^ 2

variable {Q : E → ℝ} {T : Submodule ℂ E} {e : Fin n → E}

theorem IsHermitian.zero (h : IsHermitian Q) : Q 0 = 0 := by
  obtain ⟨_, _, _, hQ⟩ := h
  simp [hQ]

theorem IsHermitian.nonneg (h : IsHermitian Q) (v : E) : 0 ≤ Q v := by
  obtain ⟨_, _, _, hQ⟩ := h
  rw [hQ]
  exact sq_nonneg _

theorem IsHermitian.pos (h : IsHermitian Q) {v : E} (hv : v ≠ 0) : 0 < Q v := by
  obtain ⟨_, L, hi, hQ⟩ := h
  rw [hQ]
  exact pow_pos (norm_pos_iff.mpr (fun he => hv (hi (he.trans (map_zero L).symm)))) _

theorem IsHermitian.smul (h : IsHermitian Q) (c : ℂ) (v : E) :
    Q (c • v) = ‖c‖ ^ 2 * Q v := by
  obtain ⟨_, _, _, hQ⟩ := h
  rw [hQ, hQ, map_smul, norm_smul, mul_pow]

theorem IsHermitian.continuous [FiniteDimensional ℂ E] (h : IsHermitian Q) : Continuous Q := by
  obtain ⟨_, L, _, hQ⟩ := h
  rw [funext hQ]
  exact L.continuous_of_finiteDimensional.norm.pow _

/-- Restrict a positive Hermitian metric to any plane and pull back an
orthonormal basis of its image in Euclidean space. -/
theorem IsHermitian.exists_frame (h : IsHermitian Q) (T : Submodule ℂ E)
    (hn : Module.finrank ℂ T = n) : ∃ e : Fin n → E, IsFrame Q T e := by
  obtain ⟨d, L, hi, hQ⟩ := h
  let f := L.comp T.subtype
  have hin : Function.Injective f := hi.comp Subtype.val_injective
  let F : T ≃ₗ[ℂ] LinearMap.range f := LinearEquiv.ofInjective f hin
  have hdim : Module.finrank ℂ (LinearMap.range f) = n := F.finrank_eq.symm.trans hn
  let b : OrthonormalBasis (Fin n) ℂ (LinearMap.range f) :=
    (stdOrthonormalBasis ℂ _).reindex (finCongr hdim)
  let g : LinearMap.range f →ₗ[ℂ] E := T.subtype.comp F.symm.toLinearMap
  have hg (v) : L (g v) = v.val := LinearEquiv.ofInjective_symm_apply f (h := hin) v
  let e : Fin n → E := fun i => g (b i)
  have hs (c : Fin n → ℂ) : ∑ i, c i • e i = g (∑ i, c i • b i) := by
    simp only [e, map_sum, map_smul]
  refine ⟨e, fun i => (F.symm (b i)).property, ?_, ?_⟩
  · intro v hv
    let a : T := ⟨v, hv⟩
    refine ⟨fun i => b.repr (F a) i, ?_⟩
    rw [hs, b.sum_repr]
    exact congrArg T.subtype (F.symm_apply_apply a)
  · intro c
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 c
    rw [hs, hQ, hg, Submodule.norm_coe]
    change ‖∑ i, v i • b i‖ ^ 2 = _
    rw [b.sum_repr_symm, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]

theorem IsFrame.unit (he : IsFrame Q T e) (i : Fin n) : Q (e i) = 1 := by
  simpa [apply_ite, ite_pow] using he.norm_sq (fun j => if i = j then (1 : ℂ) else 0)

/-- Compare a frame to the ambient norm using a two-sided comparison
for the metric. This estimate is independent of the plane. -/
theorem IsFrame.bounds (he : IsFrame Q T e) {M : ℝ}
    (h : ∀ v, ‖v‖ ^ 2 ≤ M * Q v ∧ Q v ≤ M * ‖v‖ ^ 2) :
    (∀ j, ‖e j‖ ^ 2 ≤ M) ∧
      ∀ v ∈ T, ∃ c : Fin n → ℂ, ∑ j, c j • e j = v ∧ ∑ j, ‖c j‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  refine ⟨fun j => by simpa only [he.unit j, mul_one] using (h (e j)).1, ?_⟩
  intro v hv
  obtain ⟨c, hc⟩ := he.span v hv
  refine ⟨c, hc, ?_⟩
  rw [← he.norm_sq, hc]
  exact (h v).2

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [FiniteDimensional ℂ E]

/-- On a compact parameter space, the metric and its reciprocal are
bounded on the fixed unit sphere. Homogeneity extends both estimates
to all vectors. The proof also works for a zero-dimensional space. -/
theorem uniform_metric_bounds (Q : K → E → ℝ) (hc : Continuous (Function.uncurry Q))
    (hq : ∀ k, IsHermitian (Q k)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k v, ‖v‖ ^ 2 ≤ M * Q k v ∧ Q k v ≤ M * ‖v‖ ^ 2 := by
  let := FiniteDimensional.proper ℂ E
  let S := (univ : Set K) ×ˢ sphere (0 : E) 1
  have hs : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have hp (p : K × E) (h : p ∈ S) : 0 < Q p.1 p.2 := by
    apply (hq p.1).pos
    have hnorm : ‖p.2‖ = 1 := by simpa [mem_sphere] using h.2
    exact norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn
    (hc.continuousOn.inv₀ (fun p h => (hp p h).ne'))
  let M := max 1 (max A B)
  have ha : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hu (k) (v : E) (hv : ‖v‖ = 1) : 1 ≤ M * Q k v ∧ Q k v ≤ M := by
    have h : (k, v) ∈ S := ⟨trivial, by simpa [mem_sphere] using hv⟩
    have h₁ : Q k v ≤ M := (le_abs_self _).trans ((hA (k, v) h).trans ha)
    have h₂ : (Q k v)⁻¹ ≤ M := (le_abs_self _).trans ((hB (k, v) h).trans hb)
    exact ⟨(div_le_iff₀ (hp (k, v) h)).mp (by simpa only [one_div] using h₂), h₁⟩
  refine ⟨M, le_max_left _ _, fun k v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, (hq k).zero]
  have h0 := norm_pos_iff.mpr hv
  let a := (‖v‖ : ℂ)
  have hna : ‖a‖ = ‖v‖ := Complex.norm_of_nonneg h0.le
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hna.symm ▸ h0)
  have hunit : ‖a⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, hna, inv_mul_cancel₀ h0.ne']
  have hqv : Q k v = ‖v‖ ^ 2 * Q k (a⁻¹ • v) := by
    rw [← hna, ← (hq k).smul, smul_inv_smul₀ ha0]
  obtain ⟨hlo, hhi⟩ := hu k _ hunit
  rw [hqv, mul_left_comm M, mul_comm M (‖v‖ ^ 2)]
  exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlo (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖v‖)⟩

/-- A single constant controls the metric, every unit frame vector
and the coefficients of every expansion in every tangent plane. -/
theorem uniform_frame_bounds (Q : K → E → ℝ) (hc : Continuous (Function.uncurry Q))
    (hq : ∀ k, IsHermitian (Q k)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k,
      (∀ v, ‖v‖ ^ 2 ≤ M * Q k v ∧ Q k v ≤ M * ‖v‖ ^ 2) ∧
      ∀ {n : ℕ} {T : Submodule ℂ E} {e : Fin n → E}, IsFrame (Q k) T e →
        (∀ j, ‖e j‖ ^ 2 ≤ M) ∧
        ∀ v ∈ T, ∃ c : Fin n → ℂ, ∑ j, c j • e j = v ∧ ∑ j, ‖c j‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨M, hM, h⟩ := uniform_metric_bounds Q hc hq
  exact ⟨M, hM, fun k => ⟨h k, fun {_ _ _} he => he.bounds (h k)⟩⟩

end UniformSkoda.TestFunction
