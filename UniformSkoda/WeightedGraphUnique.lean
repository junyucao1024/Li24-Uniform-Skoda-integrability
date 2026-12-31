module

public import UniformSkoda.Forms.GraphChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Uniqueness and relative openness of a fibre graph

Li, (1)–(2), §3.1. The base parameter and the independent coordinates
give a local coordinate system wherever the first partial is nonzero.
Consequently a graph over the independent coordinates contains an open
neighbourhood in the fibre. A local inverse to the ambient parametrization
transfers this statement to the original family.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace UniformSkoda

variable {p q : ℕ}

private theorem injective_base_coordinates (T : Ambient p q →L[ℂ] ℂ)
    (hne : T (Pi.single none 1, 0) ≠ 0) :
    Function.Injective (T.prod (independentProjectionCLM p q)) := by
  apply (LinearMap.ker_eq_bot (f := (T.prod (independentProjectionCLM p q)).toLinearMap)).mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  have h0 : T w = 0 := congrArg Prod.fst hw
  have h1 : independentProjection w = 0 := congrArg Prod.snd hw
  have he : w = w.1 none • (Pi.single none 1, 0) := by
    apply Prod.ext
    · funext i
      cases i with
      | none => simp
      | some i => simpa [independentProjection] using congrFun (congrArg Prod.fst h1) i
    · simpa [independentProjection] using congrArg Prod.snd h1
  rw [he, map_smul, smul_eq_mul] at h0
  rw [he, (mul_eq_zero.mp h0).resolve_right hne, zero_smul]

/-- The base coordinate together with the independent coordinates
gives a chart with analytic inverse. -/
theorem base_coordinates_inverse {Y : Type*} {t : Y → ℂ} {f : Ambient p q → Y}
    {w : Ambient p q} (ha : AnalyticAt ℂ (t ∘ f) w) (hne : basePartial t f w ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Ambient p q) (ℂ × LogSpace p q), w ∈ e.source ∧
      (e : _ → _) = (fun v => (t (f v), independentProjection v)) ∧
      AnalyticAt ℂ e.symm (e w) := by
  rw [basePartial_eq_fderiv ha.differentiableAt] at hne
  let L := (fderiv ℂ (t ∘ f) w).prod (independentProjectionCLM p q)
  have hi : Function.Injective L.toLinearMap := injective_base_coordinates _ hne
  have hdim : Module.finrank ℂ (Ambient p q) = Module.finrank ℂ (ℂ × LogSpace p q) := by
    simp [Ambient, LogSpace, Module.finrank_prod]
    omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (fun v => (t (f v), independentProjection v))
      (A : Ambient p q →L[ℂ] ℂ × LogSpace p q) w :=
    ha.hasStrictFDerivAt.prodMk (independentProjectionCLM p q).hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph _
  have hw : w ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have he : AnalyticAt ℂ e w := ha.prod ((independentProjectionCLM p q).analyticAt w)
  exact ⟨e, hw, rfl, e.analyticAt_symm' hw he hd.hasFDerivAt.fderiv⟩

/-- The base value and the independent coordinates distinguish points
in a neighbourhood of any point with nonvanishing first partial. -/
theorem injOn_base_coordinates {Y : Type*} {t : Y → ℂ} {f : Ambient p q → Y}
    {w : Ambient p q} (ha : AnalyticAt ℂ (t ∘ f) w) (hne : basePartial t f w ≠ 0) :
    ∃ W ∈ 𝓝 w, InjOn (fun v => (t (f v), independentProjection v)) W := by
  obtain ⟨e, hw, he, -⟩ := base_coordinates_inverse ha hne
  rw [← he]
  exact ⟨e.source, e.open_source.mem_nhds hw, e.injOn⟩

namespace GraphChart

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n : ℕ} {s : ℂ}
    (D : GraphChart M S t n s)

theorem tendsto_independentProjection {z : LogSpace D.p D.q} (hz : z ∈ D.U) :
    Tendsto independentProjection (𝓝 (D.σ z)) (𝓝 z) := by
  have hc : ContinuousAt independentProjection (D.σ z) :=
    (independentProjectionCLM D.p D.q).continuous.continuousAt
  simpa only [D.proj z hz] using hc.tendsto

/-- Near a point of the graph, every point on the same level set is
the point of the given graph at its independent coordinates. -/
theorem eventually_eq_graph {z : LogSpace D.p D.q} (hz : z ∈ D.U) :
    ∀ᶠ w in 𝓝 (D.σ z), independentProjection w ∈ D.U ∧
      (t (D.f w) = s → D.σ (independentProjection w) = w) := by
  have ha : AnalyticAt ℂ ((fun y : S => t y) ∘ D.f) (D.σ z) :=
    (D.analytic.contDiffAt (D.isOpen_V.mem_nhds (D.maps hz))).analyticAt
  obtain ⟨W, hW, hi⟩ := injOn_base_coordinates ha (D.partial_ne z hz)
  have hp := D.tendsto_independentProjection hz
  have hσ : ContinuousAt D.σ z :=
    (D.diff.differentiableAt (D.isOpen_U.mem_nhds hz)).continuousAt
  filter_upwards [hW, hp (D.isOpen_U.mem_nhds hz), (hσ.tendsto.comp hp) hW] with w hw hU hσw
  refine ⟨hU, fun hs => hi hσw hw (Prod.ext ?_ ?_)⟩
  · exact (D.base _ hU).trans hs.symm
  · exact D.proj _ hU

/-- Every open part of the graph has relatively open image in the fibre.
The inverse of the ambient parametrization only needs to be defined
as a germ at each point of the chart. -/
theorem toVolumeChart_opens (Ω : CanonicalForm M S t (n+1))
    (hD : ∀ w ∈ D.V, ∃ g : M → Ambient D.p D.q,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient D.p D.q) ω g (D.f w) ∧
      g (D.f w) = w ∧ ∀ᶠ x : S in 𝓝 (D.f w), g x ∈ D.V ∧ D.f (g x) = x)
    (V : Set (Fin n → ℂ)) (hV : IsOpen V) (hsub : V ⊆ (D.toVolumeChart Ω).U) :
    ∃ W, IsOpen W ∧ (D.toVolumeChart Ω).map '' V = ((fun y : S => t y) ⁻¹' {s}) ∩ W := by
  let K := (fun y : S => t y) ⁻¹' {s}
  let A := (D.toVolumeChart Ω).map '' V
  refine ⟨interior (Kᶜ ∪ A), isOpen_interior, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨D.toVolumeChart_maps Ω (hsub hx), mem_interior_iff_mem_nhds.mpr ?_⟩
    let z := (flatten D.dim).symm x
    have hz : z ∈ D.U := hsub hx
    obtain ⟨g, hg, hgz, hgf⟩ := hD _ (D.maps hz)
    have hc : Tendsto (fun y : S => g y) (𝓝 (D.f (D.σ z))) (𝓝 (D.σ z)) := by
      have hd : ContinuousAt (fun y : S => g y) (D.f (D.σ z)) :=
        hg.continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
      simpa only [hgz] using hd.tendsto
    have hp := D.tendsto_independentProjection hz
    have hv : ∀ᶠ y : S in 𝓝 (D.f (D.σ z)), flatten D.dim (independentProjection (g y)) ∈ V :=
      ((flatten D.dim).continuous.continuousAt.tendsto.comp (hp.comp hc)).eventually
        (hV.eventually_mem (by simpa [z] using hx))
    change Kᶜ ∪ A ∈ 𝓝 (D.f (D.σ z))
    filter_upwards [hc.eventually (D.eventually_eq_graph hz), hgf, hv] with y hy hg' hV'
    by_cases hyK : y ∈ K
    · have he : D.σ (independentProjection (g y)) = g y := hy.2 (by rw [hg'.2]; exact hyK)
      refine Or.inr ⟨_, hV', ?_⟩
      change D.f (D.σ ((flatten D.dim).symm (flatten D.dim (independentProjection (g y))))) = y
      rw [ContinuousLinearEquiv.symm_apply_apply, he, hg'.2]
    · exact Or.inl hyK
  · rintro y ⟨hK, hy⟩
    exact (interior_subset hy : y ∈ Kᶜ ∪ A).resolve_left (fun hn => hn hK)

end GraphChart
end UniformSkoda
