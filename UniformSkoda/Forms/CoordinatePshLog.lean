module

public import UniformSkoda.Forms.CoordinatePshPullback
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Equivalence of the Cartesian and logarithmic PSH conditions

Li §2, (4) and Theorem 2.9. Around each punctured coordinate choose a
local logarithm by dividing by the value at the centre. This also works
on the usual branch cut. The exponential map thus has holomorphic local
sections, and holomorphic pullback identifies the same singular PSH
potentials in the two coordinate systems.
-/

public section
noncomputable section

open Set Filter Topology PshLines

namespace UniformSkoda

variable {p q : ℕ} {U : Set (LogSpace p q)}

/-- A holomorphic choice of all independent logarithms on a neighbourhood
of a given point, with the transverse coordinates unchanged. -/
theorem exists_log_section (hU : IsOpen U) {x : LogSpace p q} (hx : x ∈ U)
    (hn : ∀ i, x.1 i ≠ 0) :
    ∃ V : Set (LogSpace p q), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ L : LogSpace p q → LogSpace p q, DifferentiableOn ℂ L V ∧
        ∀ z ∈ V, polarProjection (L z) = z := by
  have h : ∀ᶠ z : LogSpace p q in 𝓝 x, ∀ i, z.1 i / x.1 i ∈ Complex.slitPlane := by
    refine eventually_all.mpr fun i => ?_
    have hdiv : Continuous (fun z : LogSpace p q => z.1 i / x.1 i) := by fun_prop
    exact hdiv.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem
      (by dsimp only; rw [div_self (hn i)]; exact Complex.one_mem_slitPlane))
  obtain ⟨V, hv, ho, hxV⟩ := eventually_nhds_iff.mp ((hU.eventually_mem hx).and h)
  let L (z : LogSpace p q) : LogSpace p q :=
    (fun i => -(Complex.log (z.1 i / x.1 i) + Complex.log (x.1 i)), z.2)
  refine ⟨V, ho, hxV, fun z hz => (hv z hz).1, L, ?_, ?_⟩
  · refine DifferentiableOn.prodMk (differentiableOn_pi.mpr ?_) (by fun_prop)
    intro i
    have hd : DifferentiableOn ℂ (fun z : LogSpace p q => z.1 i / x.1 i) V := by fun_prop
    exact ((hd.clog (fun z hz => (hv z hz).2 i)).add_const _).neg
  · intro z hz
    refine Prod.ext (funext fun i => ?_) rfl
    change Complex.exp (- -(Complex.log (z.1 i / x.1 i) + Complex.log (x.1 i))) = z.1 i
    rw [neg_neg, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero ((hv z hz).2 i)),
      Complex.exp_log (hn i), div_mul_cancel₀ _ (hn i)]

/-- Pullback along the independent exponentials both preserves and
detects plurisubharmonicity. -/
theorem psh_polarProjection_iff (hU : IsOpen U) (hn : ∀ z ∈ U, ∀ i, z.1 i ≠ 0)
    {φ : LogSpace p q → EReal} :
    PlurisubharmonicOn (φ ∘ polarProjection) (polarProjection ⁻¹' U) ↔
      PlurisubharmonicOn φ U := by
  have hpre := hU.preimage continuous_polarProjection
  constructor
  · intro h x hx
    obtain ⟨V, ho, hxV, hVU, L, hd, he⟩ := exists_log_section hU hx (hn x hx)
    have hm : MapsTo L V (polarProjection ⁻¹' U) := by
      intro z hz
      rw [mem_preimage, he z hz]
      exact hVU hz
    apply (psh_comp_holomorphic hpre ho h hd hm x hxV).congr
    filter_upwards [ho.eventually_mem hxV] with z hz
    exact congrArg φ (he z hz)
  · exact fun h => psh_comp_holomorphic hU hpre h
      differentiable_polarProjection.differentiableOn (fun _ hz => hz)

variable {X : Type*} [TopologicalSpace X] {t : ℂ} {u : X → EReal}

theorem Chart.coordinatePsh_iff_psh {c : Chart X} :
    c.CoordinatePsh t u ↔ PlurisubharmonicOn (c.coordinatePotential t u)
      (independentDomain c.p c.q (t / c.a)) :=
  holomorphicDiscPshOn_iff_psh (isOpen_independentDomain _ _ _)

/-- The PSH condition used in the proof of Theorem 2.9 is equivalent
to the affine-line PSH condition in the ordinary fibre coordinates. -/
theorem Chart.isPsh_iff_coordinate {c : Chart X} (ht : t ≠ 0) :
    c.IsPsh t u ↔ PlurisubharmonicOn (c.coordinatePotential t u)
      (independentDomain c.p c.q (t / c.a)) := by
  rw [← psh_polarProjection_iff (isOpen_independentDomain _ _ _) (fun _ hz => hz.1),
    polarProjection_preimage_independentDomain _ _ (div_ne_zero ht c.a_ne)]
  simp only [IsPsh, length, lift, Function.comp_def, coordinatePotential,
    cartesianFibre_polarProjection]

theorem Model.coordinateNormalized_iff {M : Model X} (ht : t ≠ 0) :
    M.CoordinateNormalized t u ↔ M.Normalized t u := by
  simp only [CoordinateNormalized, Normalized, Chart.coordinatePsh_iff_psh,
    Chart.isPsh_iff_coordinate ht]

/-- An explicit characterization of the normalized potentials using
only the semistable chart and the ordinary independent variables. -/
theorem Model.normalized_iff_coordinate_psh {M : Model X} (ht : t ≠ 0) :
    M.Normalized t u ↔ UpperSemicontinuousOn u (M.fibre t) ∧ sSup (u '' M.fibre t) = 0 ∧
      ∀ c ∈ M.atlas, PlurisubharmonicOn
        (fun z => u (c.map (cartesianFibre (t / c.a) z)) +
          ((c.pot (cartesianFibre (t / c.a) z) / logLength t : ℝ) : EReal))
        (independentDomain c.p c.q (t / c.a)) := by
  simp only [Normalized, Chart.isPsh_iff_coordinate ht]
  rfl

end UniformSkoda
