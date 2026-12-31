module

public import UniformSkoda.Intrinsic.Nonvanishing
public import UniformSkoda.Intrinsic.Volume

/-!
# Full support of the intrinsic Calabi–Yau probability

Li §1, formula (2). A point missed by every graph test would allow
a Dirac mass to be added to the raw volume. Uniqueness thus forces
the tested charts to cover the fibre. On these charts the top form
has continuous positive squared norm, so every nonempty relatively
open set has positive mass. These facts follow from the intrinsic
formulation alone, independently of the reduction and Skoda estimate.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology Set MeasureTheory
open scoped ENNReal
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction

namespace UniformSkoda.Punctured

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {n : ℕ}

namespace SchemePoint

/-- Regular functions in an affine neighbourhood distinguish two points
which lie in it. This suffices to separate any point from a singleton. -/
theorem t1Space (Z : Scheme.{0}) : T1Space (SchemePoint Z) := by
  refine t1Space_iff_exists_open.mpr ?_
  intro x y hne
  obtain ⟨_, ⟨U, ha, rfl⟩, hx, _⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x.base) isOpen_univ
  by_cases hy : y.base ∈ U
  · obtain ⟨f, hxy⟩ : ∃ f : Γ(Z, U), value f x ≠ value f y := by
      by_contra! h
      have he : x.evalAt hx = y.evalAt hy := by
        apply RingHom.ext
        intro f
        exact (value_of_mem hx f).symm.trans ((h f).trans (value_of_mem hy f))
      apply hne
      apply SchemePoint.ext
      rw [← x.spec_evalAt hx ha, ← y.spec_evalAt hy ha, he]
    exact ⟨_, isOpen_test f (isClosed_singleton (x := value f y)).isOpen_compl,
      ⟨hx, hxy⟩, fun h => h.2 rfl⟩
  exact ⟨_, isOpen_locus U, hx, hy⟩

end SchemePoint

namespace ComplexFibre

/-- Data of one graph tested in the definition of `RawVolume`.
No integral identity or existence assertion is included in this data. -/
structure VolumeGraph (A : CurveChart s) (η : GlobalGenerator (complexBase π) (n + 1))
    (t : ℂ) where
  a : ℕ
  b : ℕ
  dim : a + b + 1 = n + 1
  r : Ambient a b → ℂ
  x : Ambient a b → SchemePoint Z
  V : Set (Ambient a b)
  c : Ambient a b → ℂ
  open_V : IsOpen V
  inj : InjOn (fun w => (r w, x w)) V
  over_chart : OverChart π A r x V
  param : ∀ w ∈ V, SchemePoint.ParamAt r x w ∧
    SchemePoint.Evaluates η x w (ambientBasis dim) (c w)
  U : Set (LogSpace a b)
  open_U : IsOpen U
  σ : LogSpace a b → Ambient a b
  diff : DifferentiableOn ℂ σ U
  maps : MapsTo σ U V
  proj : ∀ z ∈ U, independentProjection (σ z) = z
  base : ∀ z ∈ U, r (σ z) = t
  partial_ne : ∀ z ∈ U, basePartial Prod.fst (fun w => (r w, x w)) (σ z) ≠ 0

variable {A : CurveChart s} {η : GlobalGenerator (complexBase π) (n + 1)}
    {t : ℂ} {μ ν : Measure (ComplexFibre π (A.chart t))}

namespace VolumeGraph

variable (D : VolumeGraph A η t)

/-- The graph in the parameter line times the original scheme points. -/
@[expose] def graph (z : LogSpace D.a D.b) : ℂ × SchemePoint Z :=
  (D.r (D.σ z), D.x (D.σ z))

/-- The squared absolute value of the relative coefficient in (2). -/
@[expose] def density (z : LogSpace D.a D.b) : ℝ :=
  ‖D.c (D.σ z) / basePartial Prod.fst (fun w => (D.r w, D.x w)) (D.σ z)‖ ^ 2

theorem continuousAt_graph {z : LogSpace D.a D.b} (hz : z ∈ D.U) :
    ContinuousAt D.graph z := by
  have hx := (D.param _ (D.maps hz)).1
  exact (hx.analyticAt.continuousAt.prodMk hx.continuousAt).comp
    (D.diff.differentiableAt (D.open_U.mem_nhds hz)).continuousAt

theorem density_regular {z : LogSpace D.a D.b} (hz : z ∈ D.U) :
    ContinuousAt D.density z ∧ 0 < D.density z := by
  let f := fun w => (D.r w, D.x w)
  have hσ := (D.diff.differentiableAt (D.open_U.mem_nhds hz)).continuousAt
  have hx := (D.param _ (D.maps hz)).1
  obtain ⟨hc, hn⟩ := D.over_chart.regular_coefficient D.open_V (D.maps hz) hx D.dim
    (fun w hw => (D.param w hw).2)
  have hd : ContinuousAt (basePartial Prod.fst f) (D.σ z) := by
    refine (hx.analyticAt.fderiv.continuousAt.clm_apply
      (continuousAt_const (y := (Pi.single none 1, 0)))).congr ?_
    filter_upwards [D.open_V.eventually_mem (D.maps hz)] with w hw
    exact (basePartial_eq_fderiv (t := Prod.fst) (f := f)
      (D.param w hw).1.analyticAt.differentiableAt).symm
  exact ⟨((hc.div hd (D.partial_ne z hz)).comp hσ).norm.pow 2,
    pow_pos (norm_pos_iff.mpr (div_ne_zero hn (D.partial_ne z hz))) _⟩

/-- Integrating on a smaller open portion of the graph. -/
theorem measure_image (hv : RawVolume A η t ν)
    {W : Set (LogSpace D.a D.b)} (ho : IsOpen W) (hsub : W ⊆ D.U) :
    (ν.map (inclusion A t)) (D.graph '' W) =
      ∫⁻ z in W, ENNReal.ofReal (D.density z) := by
  have h := hv D.dim D.r D.x D.V D.c D.open_V D.inj D.over_chart D.param W ho D.σ
    (D.diff.mono hsub) (D.maps.mono_left hsub) (fun z hz => D.proj z (hsub hz))
    (fun z hz => D.base z (hsub hz)) (fun z hz => D.partial_ne z (hsub hz))
    (fun _ => 1) measurable_const
  simp only [setLIntegral_one, mul_one] at h
  exact h

/-- A graph point has positive mass in every neighbourhood. -/
theorem measure_pos (hv : RawVolume A η t ν)
    {W : Set (SchemePoint Z)} (ho : IsOpen W) {z : LogSpace D.a D.b} (hz : z ∈ D.U)
    (hw : (D.graph z).2 ∈ W) : 0 < ν (Subtype.val ⁻¹' W) := by
  obtain ⟨hc, hpos⟩ := D.density_regular hz
  obtain ⟨b, hb, hlt⟩ := exists_between hpos
  have h : ∀ᶠ y in 𝓝 z, y ∈ D.U ∧ (D.graph y).2 ∈ W ∧ b < D.density y :=
    (D.open_U.eventually_mem hz).and (((D.continuousAt_graph hz).snd.eventually
      (ho.eventually_mem hw)).and (hc.eventually (lt_mem_nhds hlt)))
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.mp h
  calc
    0 < ENNReal.ofReal b * volume U :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hb).ne' (hUo.measure_pos volume ⟨z, hzU⟩).ne'
    _ ≤ (ν.map (inclusion A t)) (D.graph '' U) := by
      rw [D.measure_image hv hUo (fun _ hy => (hU _ hy).1), ← setLIntegral_const]
      exact setLIntegral_mono' hUo.measurableSet fun y hy =>
        ENNReal.ofReal_le_ofReal (hU y hy).2.2.le
    _ ≤ ν (Subtype.val ⁻¹' W) := by
      rw [(measurableEmbedding_inclusion A t).map_apply]
      apply measure_mono
      rintro y ⟨v, hv, he⟩
      change (inclusion A t y).2 ∈ W
      rw [← he]
      exact (hU v hv).2.1

end VolumeGraph

/-- The graphs tested by a uniquely determined finite raw volume cover
the entire original fibre. Otherwise a mass at a missed point would
pass the very same graph tests. -/
theorem RawVolume.graph_cover (hv : RawVolume A η t ν)
    (hu : ∀ ν', RawVolume A η t ν' → ν' = ν) (hf : ν univ < ∞)
    (y : ComplexFibre π (A.chart t)) :
    ∃ D : VolumeGraph A η t, inclusion A t y ∈ D.graph '' D.U := by
  have := SchemePoint.t1Space Z
  by_contra hn
  have hv' : RawVolume A η t (ν + Measure.dirac y) := by
    intro a b h r x V c ho hi hb hp U hU σ hd hm hj ht hne g hg
    let D : VolumeGraph A η t :=
      ⟨a, b, h, r, x, V, c, ho, hi, hb, hp, U, hU, σ, hd, hm, hj, ht, hne⟩
    have hmiss : inclusion A t y ∉ D.graph '' U := fun hy => hn ⟨D, hy⟩
    have hz : (Measure.dirac (inclusion A t y)).restrict (D.graph '' U) = 0 := by
      rw [Measure.restrict_eq_zero, Measure.dirac_apply, indicator_of_notMem hmiss]
    rw [Measure.map_add _ _ (measurableEmbedding_inclusion A t).measurable,
      Measure.map_dirac, Measure.restrict_add]
    change (∫⁻ u, g u ∂((ν.map (inclusion A t)).restrict (D.graph '' U) +
      (Measure.dirac (inclusion A t y)).restrict (D.graph '' U))) = _
    rw [hz, add_zero]
    exact hv h r x V c ho hi hb hp U hU σ hd hm hj ht hne g hg
  have h := congrArg (fun m => m univ) (hu _ hv')
  change (ν + Measure.dirac y) univ = ν univ at h
  rw [add_apply, Measure.dirac_apply_of_mem (mem_univ _)] at h
  exact (ENNReal.lt_add_right hf.ne one_ne_zero).ne' h

theorem RawVolume.isOpenPosMeasure (hv : RawVolume A η t ν)
    (hu : ∀ ν', RawVolume A η t ν' → ν' = ν) (hf : ν univ < ∞) :
    ν.IsOpenPosMeasure := by
  constructor
  intro W ho hne
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨y, hy⟩ := hne
  obtain ⟨D, z, hz, he⟩ := hv.graph_cover hu hf y
  refine (D.measure_pos hv hU hz ?_).ne'
  rw [he]
  exact hy

theorem RawVolume.normalized_isOpenPosMeasure (hv : RawVolume A η t ν)
    (hu : ∀ ν', RawVolume A η t ν' → ν' = ν) (hf : ν univ < ∞) :
    (normalizedMeasure ν).IsOpenPosMeasure := by
  have := hv.isOpenPosMeasure hu hf
  refine ⟨fun W ho hne => ?_⟩
  rw [normalizedMeasure, smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hf.ne) (ho.measure_pos _ hne).ne'

/-- The intrinsic probability in (2) has full support. This requires
only (2), with no projectivity or smoothness hypotheses. -/
theorem CalabiYau.isOpenPosMeasure (hμ : CalabiYau π A n t μ) : μ.IsOpenPosMeasure := by
  obtain ⟨η⟩ := hμ.2.1
  obtain ⟨ν, hu, _, hf, rfl⟩ := hμ.2.2 η
  have hv : RawVolume A η t ν := (hu ν).mpr rfl
  exact hv.normalized_isOpenPosMeasure (fun ρ => (hu ρ).mp) hf

end ComplexFibre

end UniformSkoda.Punctured
