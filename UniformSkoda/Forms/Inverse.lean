module

public import UniformSkoda.Forms.GraphChartData
public import UniformSkoda.Reduction.Modification

/-!
# Inverse germs for the original family

The graph tests in (2) range over all full-dimensional analytic
parametrizations. We show that their images are relatively open over
the puncture. Lift a parametrization to the modification using its
ambient inverse. The lift has a left inverse, so its derivative between
spaces of equal complex dimension is onto. The inverse function theorem
then makes the original left inverse a right inverse on the family.
-/

public section
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

private theorem map_nhds_eq_of_left_inverse
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (hd : Module.finrank ℂ F = Module.finrank ℂ G)
    {f : F → G} {x : F} (hf : ContDiffAt ℂ ω f x)
    {g : G → F} (hg : ContDiffAt ℂ ω g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  have he : g ∘ f =ᶠ[𝓝 x] id := h
  have hD := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hg.analyticAt.differentiableAt hf.analyticAt.differentiableAt,
    fderiv_id] at hD
  have hi : Function.LeftInverse (fderiv ℂ g (f x)) (fderiv ℂ f x) := by
    intro z
    exact DFunLike.congr_fun hD z
  exact hf.analyticAt.hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi.injective))

/-- A full-dimensional parametrization admitting a holomorphic left inverse
maps the neighbourhood filter onto the target neighbourhood filter. -/
theorem HasAnalyticLeftInverseAt.map_nhds_eq
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold 𝓘(ℂ, G) ω X]
    {f : F → X} {x : F} (h : HasAnalyticLeftInverseAt F G f x)
    (hf : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, G) ω f x)
    (hd : Module.finrank ℂ F = Module.finrank ℂ G) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g, hg, he⟩ := h
  let e := chartAt G (f x)
  have hx : f x ∈ e.source := mem_chart_source G (f x)
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, G) ω X :=
    IsManifold.chart_mem_maximalAtlas (f x)
  have h1 : ContDiffAt ℂ ω (e ∘ f) x :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hm hx).comp _ hf)
  have h2 : ContDiffAt ℂ ω (g ∘ e.symm) (e (f x)) :=
    contMDiffAt_iff_contDiffAt.mp (hg.comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas hm (e.map_source hx)) (e.left_inv hx))
  have h3 : ∀ᶠ y in 𝓝 x, (g ∘ e.symm) ((e ∘ f) y) = y := by
    filter_upwards [he, hf.continuousAt.eventually (e.eventually_left_inverse hx)] with y hy hye
    simp only [Function.comp_apply, hye, hy]
  have hmap := map_nhds_eq_of_left_inverse hd h1 h2 h3
  have hi : e.symm ∘ e ∘ f =ᶠ[𝓝 x] f :=
    hf.continuousAt.eventually (e.eventually_left_inverse hx)
  rw [← Filter.map_congr hi, ← Filter.map_map, hmap, Function.comp_apply,
    e.symm.map_nhds_eq (e.map_source hx), e.left_inv hx]

namespace Modification

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d p q n : ℕ}

/-- The ambient inverse is an actual inverse on a relative neighbourhood.
Properness prevents other branches from entering that neighbourhood. -/
theorem inverse_on_support (B : Modification M S t d) (ht : Continuous t)
    (y : S) (hy : t y ≠ 0) :
    ∃ g : M → B.X, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin d → ℂ) ω g y ∧
      ∀ᶠ z : S in 𝓝 y, B.f (g z) = z := by
  obtain ⟨x, hx, rfl⟩ := B.bijective.surjOn (show y ∈ {y : S | t y ≠ 0} from hy)
  have hi : ∀ x', (Subtype.val ∘ B.f) x' = (Subtype.val ∘ B.f) x → x' = x := by
    intro x' h
    have he : B.f x' = B.f x := Subtype.ext h
    exact B.bijective.injOn (show t (B.f x') ≠ 0 by rwa [he]) hx he
  obtain ⟨g, hg, he⟩ := (B.inverse x hx).inverse_near_image B.proper hi
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (Subtype.val : S → M) (B.f x) := continuous_subtypeVal.continuousAt
  filter_upwards [hc.eventually he, (ht.continuousAt.comp hc).eventually_ne hy] with z hz hn
  obtain ⟨w, _, hw⟩ := B.bijective.surjOn (show z ∈ {y : S | t y ≠ 0} from hn)
  rw [hz w (congrArg Subtype.val hw), hw]

/-- A full-dimensional analytic parametrization of the punctured family
has a local right inverse in the ambient space. -/
theorem parameter_inverse (B : Modification M S t d) (ht : Continuous t)
    (hd : p + q + 1 = d) {f : Ambient p q → S} {w : Ambient p q}
    (hf : ParametrizesAt M f w) (hn : t (f w) ≠ 0) :
    ∃ g : M → Ambient p q, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω g (f w) ∧
      g (f w) = w ∧ ∀ᶠ z : S in 𝓝 (f w), f (g z) = z := by
  obtain ⟨g, hg, hg'⟩ := hf.2
  obtain ⟨u, hu, hu'⟩ := B.inverse_on_support ht (f w) hn
  let F := u ∘ Subtype.val ∘ f
  have hF : ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, Fin d → ℂ) ω F w := hu.comp (f := Subtype.val ∘ f) w hf.1
  have hB : ∀ᶠ y in 𝓝 w, B.f (F y) = f y := hf.continuousAt.eventually hu'
  have hleft : HasAnalyticLeftInverseAt (Ambient p q) (Fin d → ℂ) F w := by
    refine ⟨g ∘ Subtype.val ∘ B.f, hg.comp_of_eq (B.analytic _) (congrArg Subtype.val
      hB.self_of_nhds), ?_⟩
    filter_upwards [hB, hg'] with y hy hy'
    simp only [Function.comp_apply, hy]
    exact hy'
  have hdim : Module.finrank ℂ (Ambient p q) = Module.finrank ℂ (Fin d → ℂ) := by
    rw [Module.finrank_eq_card_basis (ambientBasis hd), Module.finrank_pi]
  have hr : ∀ᶠ x in 𝓝 (F w), f (g (B.f x)) = B.f x := by
    rw [← hleft.map_nhds_eq hF hdim, eventually_map]
    filter_upwards [hB, hg'] with y hy hy'
    rw [hy]
    exact congrArg f hy'
  refine ⟨g, hg, hg'.self_of_nhds, ?_⟩
  have hun : ContinuousAt (u ∘ (Subtype.val : S → M)) (f w) :=
    hu.continuousAt.comp continuous_subtypeVal.continuousAt
  filter_upwards [hu', hun.eventually hr] with z hz hz'
  simpa only [Function.comp_apply, hz] using hz'

/-- The inverse germ stays inside the open domain of the graph chart. -/
theorem graph_inverse (B : Modification M S t (n + 1)) (ht : Continuous t)
    {s : ℂ} (D : GraphChart M S t n s) (w : Ambient D.p D.q) (hw : w ∈ D.V) :
    ∃ g : M → Ambient D.p D.q,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient D.p D.q) ω g (D.f w) ∧ g (D.f w) = w ∧
        ∀ᶠ x : S in 𝓝 (D.f w), g x ∈ D.V ∧ D.f (g x) = x := by
  obtain ⟨g, hg, he, hi⟩ := B.parameter_inverse ht D.dim_succ (D.param w hw).1 (D.param w hw).2
  have hgc : ContinuousAt (g ∘ (Subtype.val : S → M)) (D.f w) :=
    hg.continuousAt.comp continuous_subtypeVal.continuousAt
  have hgV : g (D.f w) ∈ D.V := he.symm ▸ hw
  exact ⟨g, hg, he, (hgc.eventually (D.isOpen_V.eventually_mem hgV)).and hi⟩

end Modification
end UniformSkoda.Reduction
