module

public import UniformSkoda.Integration.Cofactor
public import UniformSkoda.Integration.Cone
public import UniformSkoda.Integration.Directional
public import UniformSkoda.Integration.RankOne
import Mathlib.Tactic

/-!
# Local weak trace inequality for a Kähler metric

Li §2.3. A real potential for the metric supplies the divergence
identities. On smaller neighbourhoods its positive adjugate splits into
constant directions with smooth positive coefficients. Thus testing a
PSH distribution in fixed directions suffices for the variable metric.
-/

public section
noncomputable section

open Set Filter MeasureTheory TopologicalSpace PshLines UniformSkoda.TestFunction
open scoped Topology Distributions ContDiff ComplexOrder

namespace UniformSkoda.Integration

variable {n : ℕ}


/-- Fixed directions for the cofactor matrix. Only the coefficients
on the small open set `V` must be positive. -/
@[expose] def ConeOn (H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (U V : Set (Fin n → ℂ)) : Prop :=
  ∃ (m : ℕ) (v : Fin m → Fin n → ℂ) (c : Fin m → (Fin n → ℂ) → ℝ),
    (∀ k, ContDiffOn ℝ ∞ (c k) U) ∧ (∀ y ∈ V, ∀ k, 0 < c k y) ∧
    ∀ y ∈ U, ∀ i j, (H y).adjugate i j =
      ∑ k, (c k y : ℂ) * v k i * star (v k j)

/-- Kähler metric in graph coordinates, with a real-valued local
potential. The row index is the conjugate argument. -/
structure PotentialOn (H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (φ : (Fin n → ℂ) → ℝ) (U : Set (Fin n → ℂ)) : Prop where
  smooth : ContDiffOn ℝ ∞ φ U
  positive : ∀ x ∈ U, (H x).PosDef
  gram : ∀ x ∈ U, ∀ i j, H x j i = dd i j (fun y => (φ y : ℂ)) x / 4

variable {H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {φ : (Fin n → ℂ) → ℝ}

theorem PotentialOn.exists_cone {U : Set (Fin n → ℂ)} (hφ : PotentialOn H φ U) (ho : IsOpen U)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ConeOn H U V := by
  have hc := contDiffOn_adjugate_entry (contDiffOn_entry_of_potential ho hφ.smooth hφ.gram)
  obtain ⟨V, m, v, c, hv, hxv, hvu, hd, hp, he⟩ :=
    exists_local_cone_family (M := fun x => (H x).adjugate) ho hx hc
      (fun y hy => (adjugate_pos (hφ.positive y hy)).isHermitian)
      (adjugate_pos (hφ.positive x hx))
  exact ⟨V, hv, hxv, hvu, m, v, c, hd, hp, he⟩

variable {U : Opens (Fin n → ℂ)} {V : Set (Fin n → ℂ)} {w : (Fin n → ℂ) → EReal} {u : (Fin n → ℂ) → ℝ} {β : ℝ}

/-- The regular part of the complex trace is `4n` times the density
of the chosen potential. -/
theorem PotentialOn.contract_self (hφ : PotentialOn H φ U) {x : Fin n → ℂ} (hx : x ∈ U) :
    contract (H x).adjugate φ x = 4 * n * (H x).det.re := by
  apply contract_potential
  intro i j
  rw [hφ.gram _ hx]
  ring

private theorem split_laplacians {m : ℕ} {v : Fin m → (Fin n → ℂ)} {c : Fin m → (Fin n → ℂ) → ℝ}
    (hφ : PotentialOn H φ U) (hc : ∀ k, ContDiffOn ℝ ∞ (c k) U)
    (he : ∀ y ∈ U, ∀ i j, (H y).adjugate i j =
      ∑ k, (c k y : ℂ) * v k i * star (v k j))
    (ψ : 𝓓(U, ℝ)) {x : Fin n → ℂ} (hx : x ∈ U) :
    contract (H x).adjugate ψ x = ∑ k, levi (fun y => ψ y * c k y) x (v k) := by
  have hψ : ContDiffAt ℝ 2 ψ x := (ψ.contDiff.of_le (by simp)).contDiffAt
  have hd : ContDiffAt ℝ 2 (fun y => (ψ y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hψ
  have hh := U.isOpen.mem_nhds hx
  rw [contract, ← sum_dd_adjugate_mul_of_potential U.isOpen hφ.smooth hφ.gram hd hx]
  exact differentiate_cone (M := fun y => (H y).adjugate) (c := c) (v := v)
    (Filter.eventually_of_mem hh he)
    (fun k => ((hc k).contDiffAt hh).of_le (by simp)) hψ

/-- The integrand of the weak lower bound, expressed against coordinate
Lebesgue measure without the constant `2^n n!`. -/
@[expose] def localPairing (H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (β : ℝ) (u ψ : (Fin n → ℂ) → ℝ) (x : Fin n → ℂ) : ℝ :=
  u x * contract (H x).adjugate ψ x +
    β * (ψ x * (4 * n * (H x).det.re))

private theorem split_pairing {m : ℕ} {v : Fin m → (Fin n → ℂ)} {c : Fin m → (Fin n → ℂ) → ℝ}
    (hφ : PotentialOn H φ U) (hc : ∀ k, ContDiffOn ℝ ∞ (c k) U)
    (he : ∀ y ∈ U, ∀ i j, (H y).adjugate i j =
      ∑ k, (c k y : ℂ) * v k i * star (v k j))
    (ψ : 𝓓(U, ℝ)) (u : (Fin n → ℂ) → ℝ) (β : ℝ) (x : Fin n → ℂ) :
    (U : Set (Fin n → ℂ)).indicator (localPairing H β u ψ) x = ∑ k,
      (u x * levi (mulTest ψ (c k) (hc k)) x (v k) +
        β * (mulTest ψ (c k) (hc k) x * levi φ x (v k))) := by
  by_cases hx : x ∈ U
  · have hf : ContDiffAt ℝ 2 φ x :=
      (hφ.smooth.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)
    rw [indicator_of_mem hx, localPairing, split_laplacians hφ hc he ψ hx,
      ← hφ.contract_self hx, contract_eq_sum (c := fun k => c k x) (he x hx) hf]
    simp only [mulTest, _root_.TestFunction.coe_mk, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  · rw [indicator_of_notMem hx]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have h : x ∉ tsupport (mulTest ψ (c k) (hc k)) :=
      fun h => hx ((mulTest ψ (c k) (hc k)).tsupport_subset h)
    rw [levi_eq_four_mul, leviForm_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h]
    ring

/-- The chartwise signed lower bound, valid for arbitrary singularities
of a locally integrable PSH function. -/
theorem local_pairing {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure]
    (hφ : PotentialOn H φ U) (hv : ConeOn H U V)
    (hw : PlurisubharmonicOn w U)
    (hi : LocallyIntegrableOn (fun x => (w x).toReal) U μ)
    (hfin : ∀ᵐ x ∂μ.restrict U, w x ≠ ⊤ ∧ w x ≠ ⊥)
    (he : ∀ᵐ x ∂μ.restrict U, (w x).toReal = u x + β * φ x)
    (ψ : 𝓓(U, ℝ)) (hψ : ∀ x, 0 ≤ ψ x) (hs : tsupport ψ ⊆ V) :
    IntegrableOn (localPairing H β u ψ) U μ ∧
      0 ≤ ∫ x in U, localPairing H β u ψ x ∂μ := by
  obtain ⟨m, v, c, hc, hp, hM⟩ := hv
  let F := fun k x => u x * levi (mulTest ψ (c k) (hc k)) x (v k) +
    β * (mulTest ψ (c k) (hc k) x * levi φ x (v k))
  have hF (k) : Integrable (F k) μ ∧ 0 ≤ ∫ x, F k x ∂μ := by
    refine directional_pair hw hi hfin he (hφ.smooth.of_le (by simp))
      (mulTest ψ (c k) (hc k)) ?_ (v k)
    intro x
    change 0 ≤ ψ x * c k x
    by_cases hx : x ∈ tsupport ψ
    · exact mul_nonneg (hψ x) (hp _ (hs hx) k).le
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hm := U.isOpen.measurableSet
  have eq : (U : Set (Fin n → ℂ)).indicator (localPairing H β u ψ) = fun x => ∑ k, F k x :=
    funext (split_pairing hφ hc hM ψ u β)
  rw [← integrable_indicator_iff hm, ← integral_indicator hm, eq,
    integral_finsetSum _ (fun k _ => (hF k).1)]
  exact ⟨integrable_finsetSum _ (fun k _ => (hF k).1),
    Finset.sum_nonneg (fun k _ => (hF k).2)⟩

end UniformSkoda.Integration
