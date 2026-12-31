module

public import UniformSkoda.Integration.TransferReal
public import Mathlib.Data.EReal.Basic
import Mathlib.Tactic

/-!
# Selecting a finite potential value after transfer

Li §2.3 allows singular potentials. Passing from the real representative
to a value of the original potential is justified by an almost-everywhere
finiteness statement on the target patch.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Integration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S T : Set X} {u : X → EReal} {A : X → ℝ} {B C D H b m ε : ℝ}

/-- A finite point can be selected on the target by excluding the
exceptional set where the real representative loses information. -/
theorem transfer_finite_point (hb : 0 < b) (hm : 0 < m) (hε : 0 < ε)
    (hT : MeasurableSet T) (hμ : ENNReal.ofReal m ≤ μ T) (ht : ∀ x ∈ T, b ≤ A x)
    (hfin : ∀ᵐ x ∂μ.restrict T, ((u x).toReal : EReal) = u x)
    (hi : Integrable (fun x => (u x).toReal * A x) μ)
    (hn : (∫ x, max (-((u x).toReal * A x)) 0 ∂μ) ≤ H) :
    ∃ x ∈ T, ((u x).toReal : EReal) = u x ∧
      ((-(H + ε) / (m * b) : ℝ) : EReal) ≤ u x := by
  let V := {x | x ∈ T ∧ -(H + ε) / (m * b) ≤ (u x).toReal}
  have hV : 0 < μ V := transfer_measure_pos hb hm hε hT hμ ht hi hn
  have hs : V ⊆ T := fun _ hx => hx.1
  obtain ⟨x, hx, hux⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hV.ne'
    (hfin.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)))
  exact ⟨x, hx.1, hux, (EReal.coe_le_coe hx.2).trans_eq hux⟩

/-- The integral estimate and the lower bound are stated respectively
for the real representative and the original extended real potential. -/
theorem transfer_ereal (hB : 0 ≤ B) (hb : 0 < b) (hm : 0 < m)
    (hu : ∀ᵐ x ∂μ, u x ≤ 0) (ha : ∀ᵐ x ∂μ, -B ≤ A x)
    (hs : ∀ᵐ x ∂μ, x ∉ S → 0 ≤ A x)
    (hT : MeasurableSet T) (hμ : ENNReal.ofReal m ≤ μ T) (ht : ∀ x ∈ T, b ≤ A x)
    (hfin : ∀ᵐ x ∂μ.restrict T, ((u x).toReal : EReal) = u x)
    (hi : Integrable (fun x => (u x).toReal * A x) μ)
    (hd : -D ≤ ∫ x, (u x).toReal * A x ∂μ)
    (hl : IntegrableOn (fun x => (u x).toReal) S μ)
    (hc : -C ≤ ∫ x in S, (u x).toReal ∂μ) :
    (∫ x, |(u x).toReal * A x| ∂μ) ≤ D + 2 * B * C ∧
      ∃ x ∈ T, ((u x).toReal : EReal) = u x ∧
        ((-(D + B * C + 1) / (m * b) : ℝ) : EReal) ≤ u x := by
  obtain ⟨hn, habs⟩ := transfer_integrals hB (hu.mono fun _ h => EReal.toReal_nonpos h)
    ha hs hi hd hl hc
  exact ⟨habs, transfer_finite_point hb hm zero_lt_one hT hμ ht hfin hi hn⟩

end UniformSkoda.Integration
