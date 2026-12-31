module

public import UniformSkoda.Examples.ConicGeometry
public import Mathlib.Geometry.Manifold.Submersion

/-!
# Analytic submersion away from the node

The total space charts over either nonvanishing coordinate at infinity
identify the projection with the projection from ℂ × ℂ to ℂ. Thus the
relative dimension on the punctured base is exactly one.
-/

public section
noncomputable section

open Set Filter IsManifold Manifold
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

private theorem away_patch {x : X} (hx : x ≠ node) :
    ∃ i : Fin 3, i ≠ 2 ∧ project x ∈ patch i := by
  by_cases h₀ : project x ∈ patch 0
  · exact ⟨0, by decide, h₀⟩
  by_cases h₁ : project x ∈ patch 1
  · exact ⟨1, by decide, h₁⟩
  exact (hx (eq_node h₀ h₁)).elim

/-- Projection to the parameter has a one-dimensional complex complement
at every point of the total space except possibly the node. -/
theorem submersion_away_node {x : X} (hx : x ≠ node) :
    IsSubmersionAtOfComplement ℂ 𝓘(ℂ, E) 𝓘(ℂ) ω π x := by
  obtain ⟨i, hi, hm⟩ := away_patch hx
  refine IsSubmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)
    (chart i) (chartAt ℂ (π x)) hm (mem_chart_source _ _) (chart_mem i)
    (subset_maximalAtlas (chart_mem_atlas _ _)) (fun _ _ => trivial) ?_
  intro w _
  change base i w = w 0
  simp [base, hi]

theorem submersion {x : X} (hx : π x ≠ 0) :
    IsSubmersionAtOfComplement ℂ 𝓘(ℂ, E) 𝓘(ℂ) ω π x :=
  submersion_away_node fun he => hx (he ▸ node_base)

/-- Both factors in the product chart vanish at the node. -/
theorem mfderiv_node : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π node = 0 := by
  have hx : node ∈ (chart 2).source := param_mem 2 0
  have hc := contMDiffAt_of_mem_maximalAtlas (chart_mem 2) hx
  let u (i : Fin 2) (x : X) := coords 2 x i
  have hu (i : Fin 2) : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (u i) node := by
    have hf : ContDiff ℂ ω (fun w : E => w i) := contDiff_apply ℂ _ _
    exact (hf.contDiffAt.contMDiffAt.comp node hc).mdifferentiableAt (by simp)
  have hz (i) : u i node = 0 := (component_z hx i).mp (node_mem i)
  have he : π =ᶠ[𝓝 node] u 0 * u 1 :=
    eventuallyEq_of_mem ((chart 2).open_source.mem_nhds hx) fun _ hy => base_z hy
  have hd := ((hu 0).hasMFDerivAt.mul (hu 1).hasMFDerivAt).congr_of_eventuallyEq he
  rw [hd.mfderiv]
  ext v
  let a : ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (u 1) node v
  let b : ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (u 0) node v
  change u 0 node * a + u 1 node * b = (0 : ℂ)
  simp [hz]

/-- Through every other point there is a holomorphic section of the
projection, obtained by keeping the second chart coordinate fixed. -/
theorem section_through {x : X} (hx : x ≠ node) :
    ∃ f : ℂ → X, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω f ∧ π ∘ f = id ∧ f (π x) = x := by
  obtain ⟨i, hi, hm⟩ := away_patch hx
  obtain ⟨w, hw⟩ := mem_line hi rfl hm
  refine ⟨fun t => line i t w, ?_, funext (fun t => line_time hi t w), hw⟩
  have hf : ContDiff ℂ ω (fun t : ℂ => (![t, w] : E)) := by
    rw [contDiff_pi]
    intro j
    fin_cases j <;> simp <;> fun_prop
  exact (contMDiff_param i).comp hf.contMDiff

/-- Equivalently, the differential drops rank precisely at the node. -/
theorem mfderiv_surjective_iff (x : X) :
    Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x) ↔ x ≠ node := by
  constructor
  · rintro h rfl
    rw [mfderiv_node] at h
    obtain ⟨_, he⟩ := h (1 : ℂ)
    exact (zero_ne_one : (0 : ℂ) ≠ 1) he
  · intro hx
    obtain ⟨f, hf, he, hfx⟩ := section_through hx
    have hd := mfderiv_comp (π x) ((contMDiff_π _).mdifferentiableAt (by simp))
      ((hf _).mdifferentiableAt (by simp))
    rw [he, mfderiv_id] at hd
    suffices h : Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π (f (π x))) by rwa [hfx] at h
    intro v
    exact ⟨mfderiv 𝓘(ℂ) 𝓘(ℂ, E) f (π x) v, DFunLike.congr_fun hd.symm v⟩

end UniformSkoda.Examples.Conic
