module

public import UniformSkoda.IndependentDomain
public import UniformSkoda.PowerCoordinates
public import UniformSkoda.TransportMultiplicity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Multiplicity of a power chart on a punctured fibre

Li, §3.2. Solving the reduced product equation first leaves just the
independent complex powers and the unchanged transverse coordinates.
Those powers are locally invertible off the axes. For each point in
the target the choices of independent roots bound the number of lifts
by `∏ j, e (some j)`. The dependent coordinate can restrict the choices
further. All results concern a fixed nonzero parameter.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory Topology
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {s : ℂ} {e : Option (Fin p) → ℕ}
    {X : Type*} {f : Ambient p q → X}

/-- Solving the reduced fibre equation and then applying the componentwise
powers gives a point off the original coordinate hyperplanes. -/
theorem mapsTo_powerFibre (hs : s ≠ 0) (he : ∀ i, 0 < e i) :
    MapsTo (powerCoordinates e ∘ cartesianFibre s)
      (independentDomain p q s) (Branches.punctured p q) := by
  intro z hz
  have h := mapsTo_cartesianFibre hs hz
  exact ⟨(powerCoordinates_mem_ball he).mpr h.1, fun i => pow_ne_zero _ (h.2 i)⟩

/-- The same core is reached by the ordinary independent coordinates and
by the logarithmic cover, also after applying the power chart. -/
theorem powerFibre_image_independentBox (f : Ambient p q → X) (e : Option (Fin p) → ℕ)
    (s : ℂ) (T : ℝ) :
    (f ∘ powerCoordinates e ∘ cartesianFibre s) '' independentBox p q T =
      (f ∘ powerCoordinates e ∘ logParam s) '' innerBox p q T := by
  simp only [Set.image_comp, cartesianFibre_image_independentBox]

theorem differentiableOn_powerFibre (p q : ℕ) (s : ℂ) (e : Option (Fin p) → ℕ) :
    DifferentiableOn ℂ (powerCoordinates e ∘ cartesianFibre s) (independentDomain p q s) :=
  (differentiable_powerCoordinates e).comp_differentiableOn
    (differentiableOn_cartesianFibre p q s)

theorem differentiableOn_comp_powerFibre {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {g : Ambient p q → Z} (hs : s ≠ 0) (he : ∀ i, 0 < e i)
    (hg : DifferentiableOn ℂ g (Branches.punctured p q)) :
    DifferentiableOn ℂ (g ∘ powerCoordinates e ∘ cartesianFibre s)
      (independentDomain p q s) :=
  hg.comp (differentiableOn_powerFibre p q s e) (mapsTo_powerFibre hs he)

theorem differentiableOn_comp_power_logParam {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] {g : Ambient p q → Z} (hs : s ≠ 0) (he : ∀ i, 0 < e i)
    (hg : DifferentiableOn ℂ g (Branches.punctured p q)) :
    DifferentiableOn ℂ (g ∘ powerCoordinates e ∘ logParam s) (tube p q (logLength s)) := by
  rw [← cartesianFibre_comp_polarProjection, ← Function.comp_assoc, ← Function.comp_assoc]
  refine (differentiableOn_comp_powerFibre hs he hg).comp
    differentiable_polarProjection.differentiableOn ?_
  exact mapsTo_iff_subset_preimage.mpr (polarProjection_preimage_independentDomain p q hs).symm.le

/-- The complex derivative of the full chart in logarithms factors through
the power map, the solved fibre equation and the independent exponentials. -/
theorem fderiv_power_logParam (e : Option (Fin p) → ℕ) (s : ℂ) (z : LogSpace p q) :
    fderiv ℂ (powerCoordinates e ∘ logParam s) z =
      (fderiv ℂ (powerCoordinates e) (logParam s z)).comp
        ((fderiv ℂ (cartesianFibre s) (polarProjection z)).comp (fderiv ℂ polarProjection z)) := by
  rw [fderiv_comp z (differentiable_powerCoordinates e _) (differentiable_logParam s _),
    fderiv_logParam]

private theorem injOn_near_pow {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ U, a ∈ U ∧ IsOpen U ∧ InjOn (fun w : ℂ => w ^ n) U := by
  let g := fun w : ℂ => w ^ n
  have h : AnalyticAt ℂ g a := analyticAt_id.fun_pow _
  have hd : deriv g a ≠ 0 := by
    rw [show deriv g a = (n : ℂ) * a ^ (n - 1) from deriv_pow_field n]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ha)
  obtain ⟨U, hU, ho, haU⟩ := _root_.mem_nhds_iff.mp (h.hasStrictDerivAt.eventually_left_inverse hd)
  refine ⟨U, haU, ho, fun z hz w hw he => ?_⟩
  exact (hU hz).symm.trans ((congrArg (h.hasStrictDerivAt.localInverse g _ _ hd) he).trans (hU hw))

/-- Every independent point has an open neighbourhood on which the full
fibre parametrization is one-to-one. -/
theorem local_injective_powerFibre (hs : s ≠ 0) (he : ∀ i, 0 < e i)
    (hinj : InjOn f (Branches.punctured p q)) (z : LogSpace p q)
    (hz : z ∈ independentDomain p q s) :
    ∃ V, z ∈ V ∧ IsOpen V ∧ V ⊆ independentDomain p q s ∧
      InjOn (f ∘ powerCoordinates e ∘ cartesianFibre s) V := by
  choose U hu ho hi using fun i => injOn_near_pow (hz.1 i) (he (some i))
  let V := {w : LogSpace p q | ∀ i, w.1 i ∈ U i}
  have hV : IsOpen V := by
    unfold V
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (ho i).preimage ((continuous_apply i).comp continuous_fst)
  refine ⟨V ∩ independentDomain p q s, ⟨hu, hz⟩,
    hV.inter (isOpen_independentDomain _ _ _), inter_subset_right, ?_⟩
  intro w hw y hy h
  have hxy := hinj (mapsTo_powerFibre hs he hw.2) (mapsTo_powerFibre hs he hy.2) h
  refine Prod.ext (funext fun i => hi i (hw.1 i) (hy.1 i) ?_) ?_
  · exact congrFun (congrArg Prod.fst hxy) (some i)
  · exact congrArg (fun x : Ambient p q => x.2) hxy

/-- Bound a fibre by a product of finite sets of polynomial roots. This
bound is independent of the chart parameter and the target point. -/
theorem encard_powerFibre_le (hs : s ≠ 0) (he : ∀ i, 0 < e i)
    (hinj : InjOn f (Branches.punctured p q)) (x : X) :
    (independentDomain p q s ∩ (f ∘ powerCoordinates e ∘ cartesianFibre s) ⁻¹' {x}).encard ≤
      (↑(∏ j, e (some j)) : ℕ∞) := by
  classical
  let S := independentDomain p q s ∩ (f ∘ powerCoordinates e ∘ cartesianFibre s) ⁻¹' {x}
  rcases S.eq_empty_or_nonempty with hS | ⟨w, hw⟩
  · change S.encard ≤ _
    simp [hS]
  let R : Fin p → Finset ℂ := fun i =>
    (Polynomial.nthRoots (e (some i)) (w.1 i ^ e (some i))).toFinset
  have h (z : LogSpace p q) (hz : z ∈ S) :
      powerCoordinates e (cartesianFibre s z) = powerCoordinates e (cartesianFibre s w) :=
    hinj (mapsTo_powerFibre hs he hz.1) (mapsTo_powerFibre hs he hw.1)
      ((show f (powerCoordinates e (cartesianFibre s z)) = x from hz.2).trans
        (Eq.symm (show f (powerCoordinates e (cartesianFibre s w)) = x from hw.2)))
  have hm : MapsTo Prod.fst S (Fintype.piFinset R : Set (Fin p → ℂ)) := by
    intro z hz
    refine Fintype.mem_piFinset.mpr fun i => ?_
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (he (some i))).mpr
      (congrFun (congrArg Prod.fst (h z hz)) (some i)))
  have hi : InjOn Prod.fst S := by
    intro z hz y hy heq
    exact Prod.ext heq (congrArg (fun u : Ambient p q => u.2) ((h z hz).trans (h y hy).symm))
  have hub := encard_le_encard_of_injOn hm hi
  rw [encard_coe_eq_coe_finsetCard, Fintype.card_piFinset] at hub
  have hprod : ∏ i, (R i).card ≤ ∏ i, e (some i) :=
    Finset.prod_le_prod fun i _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  exact hub.trans (by exact_mod_cast hprod)

variable [TopologicalSpace X]

theorem continuousOn_powerFibre (hs : s ≠ 0) (he : ∀ i, 0 < e i)
    (hf : ContinuousOn f (Branches.punctured p q)) :
    ContinuousOn (f ∘ powerCoordinates e ∘ cartesianFibre s) (independentDomain p q s) :=
  hf.comp (differentiableOn_powerFibre p q s e).continuousOn (mapsTo_powerFibre hs he)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- An open subdomain of the coordinate space is Polish. The continuous
injection into the Hausdorff total space therefore gives a measurable
embedding even when its image has empty interior in the total space. -/
theorem local_measurableEmbedding_powerFibre (hs : s ≠ 0) (he : ∀ i, 0 < e i)
    (hf : ContinuousOn f (Branches.punctured p q)) (hinj : InjOn f (Branches.punctured p q))
    (z : LogSpace p q) (hz : z ∈ independentDomain p q s) :
    ∃ V, z ∈ V ∧ IsOpen V ∧ V ⊆ independentDomain p q s ∧
      MeasurableEmbedding (V.domRestrict (f ∘ powerCoordinates e ∘ cartesianFibre s)) := by
  obtain ⟨V, hv, ho, hsub, hi⟩ := local_injective_powerFibre hs he hinj z hz
  let := ho.polishSpace
  have hc := continuousOn_iff_continuous_domRestrict.mp ((continuousOn_powerFibre hs he hf).mono hsub)
  exact ⟨V, hv, ho, hsub, hc.measurableEmbedding (injOn_iff_injective.mp hi)⟩

/-- Two-sided integral comparison in the independent variables from the
local definition of the volume form on each injective power chart. -/
theorem lintegral_powerFibre (hs : s ≠ 0) (he : ∀ i, 0 < e i)
    (hf : ContinuousOn f (Branches.punctured p q)) (hinj : InjOn f (Branches.punctured p q))
    {ν : Measure X} {g : LogSpace p q → ℝ≥0∞}
    (hvol : ∀ V, IsOpen V → V ⊆ independentDomain p q s →
      InjOn (f ∘ powerCoordinates e ∘ cartesianFibre s) V → ∀ h : X → ℝ≥0∞, Measurable h →
        (∫⁻ x in (f ∘ powerCoordinates e ∘ cartesianFibre s) '' V, h x ∂ν) =
          ∫⁻ z in V, g z * h (f (powerCoordinates e (cartesianFibre s z))))
    {K : Set (LogSpace p q)} (hK : MeasurableSet K) (hKS : K ⊆ independentDomain p q s) :
    let F := f ∘ powerCoordinates e ∘ cartesianFibre s
    MeasurableSet (F '' K) ∧ ∀ h : X → ℝ≥0∞, Measurable h →
      (∫⁻ x in F '' K, h x ∂ν) ≤ (∫⁻ z in K, g z * h (F z)) ∧
      (∫⁻ z in K, g z * h (F z)) ≤ (↑(∏ j, e (some j)) : ℝ≥0∞) * ∫⁻ x in F '' K, h x ∂ν :=
  lintegral_image_of_bounded_multiplicity_measurable
    (local_measurableEmbedding_powerFibre hs he hf hinj) hvol (encard_powerFibre_le hs he hinj) hK hKS

end UniformSkoda
