module

public import UniformSkoda.TransportFS
public import UniformSkoda.TransportPsh
public import UniformSkoda.Coordinates
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Local potentials in a projective embedding

Li, §3.2. The target family is given by its base map and the projective
coordinates of a power of the polarization. The PSH test uses continuous
maps to a fibre having holomorphic homogeneous coordinates, on arbitrary
open patches of complex coordinate spaces. In particular no smooth
approximation of the potential is part of the definition.

The comparison on the model is a local equality of ordinary functions.
The positivity of the pulled back, rescaled and normalized potential is
deduced from the projective PSH tests. Existence of the model, of its
fibre maps and of the comparison of local frames is a separate geometric
question.
-/

public section
noncomputable section
open Set Metric Filter MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda

theorem logLength_pow (τ : ℂ) (d : ℕ) : logLength (τ ^ d) = (d : ℝ) * logLength τ := by
  rw [logLength, logLength, norm_pow, Real.log_pow, mul_neg]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The data of a family used in the analytic transport argument. For
an embedding given by sections of `L^m`, `n` is the number of sections
and `point` records their projective class. -/
structure FSFamily (Y : Type*) [TopologicalSpace Y] where
  /-- Local parameter on the base. -/
  π : Y → ℂ
  continuous : Continuous π
  /-- Number of homogeneous coordinates. -/
  n : ℕ
  /-- Tensor power of the polarization. -/
  m : ℕ
  m_pos : 0 < m
  /-- Projective coordinate of a point. -/
  point : Y → Projectivization ℂ (Fin n → ℂ)

namespace FSFamily
variable (A : FSFamily Y)

/-- Fibre at the indicated base parameter. -/
@[expose] def fibre (t : ℂ) : Set Y := A.π ⁻¹' {t}

theorem isClosed_fibre (t : ℂ) : IsClosed (A.fibre t) :=
  isClosed_singleton.preimage A.continuous

/-- A holomorphic nonzero local lift of the projective coordinates
along the parametrization `g`. -/
@[expose] def HomogeneousLift {p q : ℕ} (g : LogSpace p q → Y)
    (U : Set (LogSpace p q)) (v : LogSpace p q → Fin A.n → ℂ) : Prop :=
  DifferentiableOn ℂ v U ∧ ∀ z ∈ U, ∃ h : v z ≠ 0,
    Projectivization.mk ℂ (v z) h = A.point (g z)

/-- Normalization and the local PSH tests in the rescaled Fubini–Study
metric. The logarithm is evaluated on a nonzero holomorphic lift. -/
@[expose] def Normalized (t : ℂ) (u : Y → EReal) : Prop :=
  UpperSemicontinuousOn u (A.fibre t) ∧ sSup (u '' A.fibre t) = 0 ∧
    ∀ p q : ℕ, ∀ U : Set (LogSpace p q), IsOpen U → ∀ g : LogSpace p q → Y,
      ContinuousOn g U → MapsTo g U (A.fibre t) → ∀ v, A.HomogeneousLift g U v →
        PlurisubharmonicOn
          (fun z => u (g z) + ((fsPotential A.m (v z) / logLength t : ℝ) : EReal)) U

/-- Analytic conclusion for a given family of measures, including
arbitrary negative-infinite poles of a potential. -/
@[expose] def HasSkodaEstimate [MeasurableSpace Y] (ν : ℂ → Measure Y) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
    ∀ u : Y → EReal, A.Normalized t u →
      (∫⁻ y in A.fibre t, Skoda.exponentialWeight α (u y) ∂ν t) ≤ ENNReal.ofReal C

/-- Equality of local unscaled potentials in compatible frames on the
model. The same function `ψ` on the fibre compares all local expressions.
All the lift and chart identities are local on the tube. -/
@[expose] def Compares (M : Model X) (τ : ℂ) (F : X → Y) (ψ : X → ℝ) : Prop :=
  ∀ c ∈ M.atlas, ∀ z ∈ tube c.p c.q (c.length τ),
    ∃ U : Set (LogSpace c.p c.q), IsOpen U ∧ z ∈ U ∧ U ⊆ tube c.p c.q (c.length τ) ∧
      ∃ v, A.HomogeneousLift (F ∘ c.lift τ) U v ∧ ∀ w ∈ U,
        fsPotential A.m (v w) = ψ (c.lift τ w) + c.pot (logParam (τ / c.a) w)

end FSFamily

@[fun_prop] theorem continuous_logParam {p q : ℕ} (s : ℂ) :
    Continuous (logParam (p := p) (q := q) s) := by
  refine Continuous.prodMk (continuous_pi ?_) continuous_snd
  intro i
  cases i <;> simp only [Option.elim_some, Option.elim_none] <;> fun_prop

theorem Chart.continuousOn_lift (c : Chart X) {τ : ℂ} (hτ : τ ≠ 0) :
    ContinuousOn (c.lift τ) (tube c.p c.q (c.length τ)) :=
  c.continuous.comp (continuous_logParam _).continuousOn
    (fun _ hz => logParam_mem_ball (div_ne_zero hτ c.a_ne) hz)

namespace FSFamily

variable {M : Model X} {A : FSFamily Y} {τ : ℂ} {d : ℕ} {F : X → Y}
    {ψ : X → ℝ} {u : Y → EReal}

private theorem scaled_local_identity (hd : 0 < d) (τ : ℂ) (a : EReal) (r P C : ℝ) :
    ((d : ℝ) : EReal) * (a + (((r + P) / logLength (τ ^ d) : ℝ) : EReal)) +
      ((-C : ℝ) : EReal) =
    ((d : ℝ) : EReal) * a + ((r / logLength τ - C : ℝ) : EReal) +
      ((P / logLength τ : ℝ) : EReal) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [logLength_pow, EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr hd'.le) (EReal.coe_ne_top _), ← EReal.coe_mul,
    ← mul_div_assoc, mul_div_mul_left _ _ hd'.ne', add_assoc,
    add_assoc (((d : ℝ) : EReal) * a), ← EReal.coe_add, ← EReal.coe_add]
  congr 2
  ring

/-- The Fubini–Study test gives the precise corrected model PSH germ
after multiplication by the ramification degree and a finite shift. -/
theorem Normalized.pullback_psh (hu : A.Normalized (τ ^ d) u) (hd : 0 < d) (hτ : τ ≠ 0)
    (hF : ContinuousOn F (M.fibre τ)) (hm : MapsTo F (M.fibre τ) (A.fibre (τ ^ d)))
    (hcmp : A.Compares M τ F ψ) (C : ℝ) {c : Chart X} (hc : c ∈ M.atlas) :
    c.IsPsh τ (fun x => ((d : ℝ) : EReal) * u (F x) + ((ψ x / logLength τ - C : ℝ) : EReal)) := by
  intro z hz
  obtain ⟨U, hU, hzU, hsub, v, hv, he⟩ := hcmp c hc z hz
  have hl : MapsTo (c.lift τ) U (M.fibre τ) := fun _ hw => M.lift_mem_fibre hc hτ (hsub hw)
  have hp := hu.2.2 _ _ U hU (F ∘ c.lift τ)
    (hF.comp ((c.continuousOn_lift hτ).mono hsub) hl) (hm.comp hl) v hv
  have hscale := plurisubharmonicOn_pos_mul hp (Nat.cast_pos.mpr hd : 0 < (d : ℝ))
  apply ((plurisubharmonicOn_add_const hscale (-C)) z hzU).congr
  filter_upwards [hU.mem_nhds hzU] with w hw
  rw [he w hw]
  exact scaled_local_identity hd τ _ _ _ _

/-- The relative potential is divided by the source logarithm. Its linear
growth therefore costs a bounded normalization constant independent of the
potential. -/
theorem Normalized.pullback (hu : A.Normalized (τ ^ d) u) (hd : 0 < d) (hτ : τ ≠ 0)
    (hL : 0 < logLength τ) (hk : IsCompact (M.fibre τ))
    (hF : ContinuousOn F (M.fibre τ)) (him : F '' M.fibre τ = A.fibre (τ ^ d))
    (hcmp : A.Compares M τ F ψ) (hψ : ContinuousOn ψ (M.fibre τ))
    {K : ℝ} (hK : ∀ x ∈ M.fibre τ, |ψ x| ≤ K * logLength τ) :
    ∃ C : ℝ, |C| ≤ K ∧
      M.Normalized τ (fun x => ((d : ℝ) : EReal) * u (F x) +
        ((ψ x / logLength τ - C : ℝ) : EReal)) := by
  have hm : MapsTo F (M.fibre τ) (A.fibre (τ ^ d)) := mapsTo_iff_image_subset.mpr him.le
  have hus := hu.1.comp hF hm
  have hsup : sSup ((u ∘ F) '' M.fibre τ) = 0 := by rw [image_comp, him, hu.2.1]
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb (x) (hx : x ∈ M.fibre τ) : |ψ x / logLength τ| ≤ K := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    exact hK x hx
  obtain ⟨C, hC, he⟩ := exists_normalizing_constant hk hus hsup hd' (hψ.div_const _) hb
  exact ⟨C, hC, upperSemicontinuousOn_add_coe (upperSemicontinuousOn_pos_mul hus hd')
    ((hψ.div_const _).sub continuousOn_const), he, fun _ hc =>
      hu.pullback_psh hd hτ hF hm hcmp C hc⟩

/-- When the model potentials are pulled back from the original embedding,
the rescaled potential is already normalized. No strict positivity of
a model form is used. -/
theorem Normalized.pullback_direct (hu : A.Normalized (τ ^ d) u) (hd : 0 < d) (hτ : τ ≠ 0)
    (hL : 0 < logLength τ) (hk : IsCompact (M.fibre τ))
    (hF : ContinuousOn F (M.fibre τ)) (him : F '' M.fibre τ = A.fibre (τ ^ d))
    (hcmp : A.Compares M τ F (fun _ => 0)) :
    M.Normalized τ (fun x => ((d : ℝ) : EReal) * u (F x)) := by
  obtain ⟨C, hC, h⟩ := hu.pullback hd hτ hL hk hF him hcmp continuousOn_const
    (K := 0) (fun _ _ => by simp)
  have hzero : C = 0 := abs_nonpos_iff.mp hC
  simpa only [hzero, zero_div, sub_zero, EReal.coe_zero, add_zero] using h

end FSFamily
end UniformSkoda
