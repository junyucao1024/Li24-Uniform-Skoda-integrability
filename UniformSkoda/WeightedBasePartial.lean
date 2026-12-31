module

public import UniformSkoda.WeightedGraphDensity

/-!
# The first partial derivative of a base map

Li, §3.1. In a relative form solved for the first coordinate the
denominator is the differential in the first coordinate direction.
The formula depends only on the germ of the pulled-back base map.
-/

public section

noncomputable section

open Filter Topology

namespace UniformSkoda

variable {p q : ℕ} {Y : Type*}

/-- The continuous linear map deleting the dependent variable. -/
@[expose] def independentProjectionCLM (p q : ℕ) : Ambient p q →L[ℂ] LogSpace p q where
  toFun := independentProjection
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  cont := by unfold independentProjection; fun_prop

@[simp] theorem independentProjectionCLM_apply (w : Ambient p q) :
    independentProjectionCLM p q w = independentProjection w := rfl

theorem basePartial_eq_fderiv {t : Y → ℂ} {f : Ambient p q → Y} {w : Ambient p q}
    (hd : DifferentiableAt ℂ (t ∘ f) w) :
    basePartial t f w = fderiv ℂ (t ∘ f) w (Pi.single none 1, 0) := by
  let e : Ambient p q := (Pi.single none 1, 0)
  let L (u : ℂ) : Ambient p q := (Function.update w.1 none u, w.2)
  have he : L = fun u => w + (u - w.1 none) • e := by
    funext u
    apply Prod.ext
    · funext i
      cases i <;> simp [L, e]
    · simp [L, e]
  have hL : HasDerivAt L e (w.1 none) := by
    rw [he]
    simpa using (((hasDerivAt_id' (w.1 none)).sub_const (w.1 none)).smul_const e).const_add w
  have h0 : L (w.1 none) = w := Prod.ext (Function.update_eq_self _ _) rfl
  have h : HasFDerivAt (t ∘ f) (fderiv ℂ (t ∘ f) w) (L (w.1 none)) := by
    rw [h0]
    exact hd.hasFDerivAt
  exact (h.comp_hasDerivAt _ hL).deriv

theorem basePartial_congr {t : Y → ℂ} {f g : Ambient p q → Y} {w : Ambient p q}
    (heq : f =ᶠ[𝓝 w] g) : basePartial t f w = basePartial t g w := by
  let L (u : ℂ) : Ambient p q := (Function.update w.1 none u, w.2)
  have hL : Continuous L := by
    unfold L
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    cases i <;> simp <;> fun_prop
  have h0 : L (w.1 none) = w := Prod.ext (Function.update_eq_self _ _) rfl
  have ht : Tendsto L (𝓝 (w.1 none)) (𝓝 w) := h0 ▸ hL.tendsto _
  exact ((heq.comp_tendsto ht).fun_comp t).deriv_eq

end UniformSkoda
