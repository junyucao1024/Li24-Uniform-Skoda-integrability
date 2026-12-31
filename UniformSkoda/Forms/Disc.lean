module

public import UniformSkoda.TransportFamily
public import PshLines.FirstPass.PshDiscLocalGlobal
public import PshLines.FirstPass.HarmonicDiscPsh

/-!
# Holomorphic disc tests for a Fubini–Study potential

Li §1, (1) and Theorem 1.3. On each affine projective patch, test the
potential on holomorphic discs in the fibre using homogeneous coordinates
with one fixed coordinate equal to one. The ordinary circle submean is
written for the nonnegative deficit from a real upper bound, so poles
and discs contained in the pole set are allowed.

These tests are equivalent to the local PSH tests in arbitrary complex
coordinate spaces. The change between two frames on a disc adds a
multiple of the logarithm of the norm of a nowhere-zero holomorphic
function. Harmonicity and the local-to-global disc theorem then apply.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory PshLines InnerProductSpace
open scoped Topology ENNReal

namespace UniformSkoda

/-- Circle submeans for an extended-real function on a planar open set.
The deficit form avoids taking a real integral of a function which may
be identically negative infinity along the curve. -/
@[expose] def CircleSubmeanOn (φ : ℂ → EReal) (U : Set ℂ) : Prop :=
  ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ U →
    ∀ C : ℝ, (∀ z ∈ closedBall c r, φ z ≤ (C : EReal)) →
      (∫⁻ θ in Ioc 0 (↑(2 : ℕ) * Real.pi), ((C : EReal) - φ (circleMap c r θ)).toENNReal) ≤
        ENNReal.ofReal (↑(2 : ℕ) * Real.pi) * ((C : EReal) - φ c).toENNReal

theorem circleSubmeanOn_of_psh {φ : ℂ → EReal} {U : Set ℂ} (hφ : PlurisubharmonicOn φ U) :
    CircleSubmeanOn φ U := by
  intro c r hr hU C hC
  have h : affineClosedDisc c 1 r ⊆ closedBall c r := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [mem_closedBall, dist_eq_norm] using hz
  simpa [circleDeficit, circleMap] using
    hφ.discPshOn.submean c 1 r hr (h.trans hU) C (fun z hz => hC z (h hz))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Only circle submeans of the one-variable restrictions are needed
once upper semicontinuity is known. -/
theorem psh_of_circleSubmeanOn_lines {φ : E → EReal} {U : Set E} (hU : IsOpen U)
    (ht : ∀ x ∈ U, φ x ≠ ⊤) (hu : UpperSemicontinuousOn φ U)
    (hc : ∀ x y : E, CircleSubmeanOn (fun z : ℂ => φ (x + z • y))
      ((fun z : ℂ => x + z • y) ⁻¹' U)) : PlurisubharmonicOn φ U := by
  refine DiscPshOn.plurisubharmonicOn ⟨ht, hu, ?_⟩ hU
  intro x y r hr hD C hC
  have h := hc x y 0 r hr (fun z hz => hD ⟨z, hz, rfl⟩) C
    (fun z hz => hC _ ⟨z, hz, rfl⟩)
  simpa only [circleDeficit, zero_smul, add_zero, Nat.cast_ofNat] using h

namespace FSFamily

variable {Y : Type*} [TopologicalSpace Y] (A : FSFamily Y)

/-- A holomorphic disc in a projective fibre is given by a continuous
map and a holomorphic lift of its projective coordinates. The constant
component used in the affine test is specified separately. -/
@[expose] def DiscLift (g : ℂ → Y) (U : Set ℂ) (v : ℂ → Fin A.n → ℂ) : Prop :=
  DifferentiableOn ℂ v U ∧ ∀ z ∈ U, ∃ h : v z ≠ 0,
    Projectivization.mk ℂ (v z) h = A.point (g z)

/-- The normalized singular potentials on a fibre, tested only on plane
domains with one homogeneous coordinate fixed to be one. -/
@[expose] def DiscNormalized (t : ℂ) (u : Y → EReal) : Prop :=
  UpperSemicontinuousOn u (A.fibre t) ∧ sSup (u '' A.fibre t) = 0 ∧
    ∀ U : Set ℂ, IsOpen U → ∀ g : ℂ → Y, ContinuousOn g U → MapsTo g U (A.fibre t) →
      ∀ v, A.DiscLift g U v → ∀ i : Fin A.n, (∀ z ∈ U, v z i = 1) →
        CircleSubmeanOn (fun z => u (g z) +
          ((fsPotential A.m (v z) / logLength t : ℝ) : EReal)) U

variable {A} {t : ℂ} {u : Y → EReal}

private theorem psh_of_discLift_tests (hu : A.DiscNormalized t u)
    {U : Set E} (hU : IsOpen U) {g : E → Y} (hg : ContinuousOn g U)
    (hm : MapsTo g U (A.fibre t)) {v : E → Fin A.n → ℂ} (hv : DifferentiableOn ℂ v U)
    (he : ∀ z ∈ U, ∃ h : v z ≠ 0, Projectivization.mk ℂ (v z) h = A.point (g z))
    (htest : ∀ (L : ℂ → E), Differentiable ℂ L →
      CircleSubmeanOn (fun z => u (g (L z)) +
        ((fsPotential A.m (v (L z)) / logLength t : ℝ) : EReal)) (L ⁻¹' U)) :
    PlurisubharmonicOn (fun z => u (g z) +
      ((fsPotential A.m (v z) / logLength t : ℝ) : EReal)) U := by
  apply psh_of_circleSubmeanOn_lines hU
  · intro x hx
    have h : u (g x) ≤ 0 := (le_sSup (mem_image_of_mem u (hm hx))).trans_eq hu.2.1
    exact ((add_le_add_left h _).trans_lt (by simp [EReal.coe_lt_top])).ne
  · exact upperSemicontinuousOn_add_coe (hu.1.comp hg hm)
      ((continuousOn_fsPotential hv.continuousOn (fun z hz => (he z hz).choose) A.m).div_const _)
  · exact fun x y => htest (fun z => x + z • y) (by fun_prop)

variable {U : Set ℂ} {g : ℂ → Y} {v : ℂ → Fin A.n → ℂ}

/-- A disc with a constant coordinate satisfies the one-dimensional
PSH criterion, by precomposing with holomorphic changes of parameter. -/
theorem DiscNormalized.psh_of_component (hu : A.DiscNormalized t u) (hU : IsOpen U)
    (hg : ContinuousOn g U) (hm : MapsTo g U (A.fibre t)) (hv : A.DiscLift g U v)
    (i : Fin A.n) (hi : ∀ z ∈ U, v z i = 1) :
    PlurisubharmonicOn (fun z => u (g z) +
      ((fsPotential A.m (v z) / logLength t : ℝ) : EReal)) U := by
  refine psh_of_discLift_tests hu hU hg hm hv.1 hv.2 ?_
  intro L hL
  have hmap : MapsTo L (L ⁻¹' U) U := fun _ hz => hz
  exact hu.2.2 _ (hU.preimage hL.continuous) (g ∘ L)
    (hg.comp hL.continuous.continuousOn hmap) (hm.comp hmap) (v ∘ L)
    ⟨hv.1.comp hL.differentiableOn hmap, fun z hz => hv.2 _ hz⟩ i (fun z hz => hi _ hz)

/-- The logarithmic change of frame between a nonvanishing lift and its
normalization is harmonic on the domain of a single component. -/
theorem DiscNormalized.psh (hu : A.DiscNormalized t u) (hU : IsOpen U)
    (hg : ContinuousOn g U) (hm : MapsTo g U (A.fibre t)) (hv : A.DiscLift g U v) :
    PlurisubharmonicOn (fun z => u (g z) +
      ((fsPotential A.m (v z) / logLength t : ℝ) : EReal)) U := by
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hv.2 x hx).choose
  have hd := differentiableOn_pi.mp hv.1 i
  have hne : ∀ᶠ z in 𝓝 x, z ∈ U ∧ v z i ≠ 0 :=
    (hU.eventually_mem hx).and
      ((hd.continuousOn.continuousAt (hU.mem_nhds hx)).eventually (eventually_ne_nhds hi))
  obtain ⟨W, hW, ho, hxW⟩ := _root_.eventually_nhds_iff.mp hne
  have hsub : W ⊆ U := fun z hz => (hW z hz).1
  have hn : ∀ z ∈ W, v z i ≠ 0 := fun z hz => (hW z hz).2
  let w : ℂ → Fin A.n → ℂ := fun z => (v z i)⁻¹ • v z
  have hw : A.DiscLift g W w := by
    refine ⟨((hd.mono hsub).inv hn).smul (hv.1.mono hsub), ?_⟩
    intro z hz
    obtain ⟨hvn, he⟩ := hv.2 z (hsub hz)
    refine ⟨smul_ne_zero (inv_ne_zero (hn z hz)) hvn, Eq.trans ?_ he⟩
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(v z i)⁻¹, rfl⟩
  have hiw : ∀ z ∈ W, w z i = 1 := fun z hz => inv_mul_cancel₀ (hn z hz)
  have hpsh := hu.psh_of_component ho (hg.mono hsub) (hm.mono_left hsub) hw i hiw
  let ψ : ℂ → ℝ := (2 / (A.m : ℝ) / logLength t) • (fun z => Real.log ‖v z i‖)
  have hh : HarmonicOnNhd ψ W := fun z hz =>
    ((hd.analyticAt (hU.mem_nhds (hsub hz))).harmonicAt_log_norm (hn z hz)).const_smul
  apply (hpsh.add_harmonic hh x hxW).congr
  filter_upwards [ho.eventually_mem hxW] with z hz
  have he : fsPotential A.m (v z) =
      fsPotential A.m (w z) + 2 * Real.log ‖v z i‖ / A.m := by
    have h := fsPotential_smul (hn z hz) (hw.2 z hz).choose A.m
    rwa [show v z i • w z = v z from smul_inv_smul₀ (hn z hz) _] at h
  dsimp only [ψ, Pi.smul_apply, smul_eq_mul]
  rw [he, add_assoc, ← EReal.coe_add, add_div]
  congr 3
  ring

/-- The ordinary holomorphic disc test implies every PSH test used in
the log-coordinate and transport arguments. -/
theorem DiscNormalized.normalized (hu : A.DiscNormalized t u) : A.Normalized t u := by
  refine ⟨hu.1, hu.2.1, ?_⟩
  intro p q V hV f hf hm w hw
  refine psh_of_discLift_tests hu hV hf hm hw.1 hw.2 ?_
  intro L hL
  have hmap : MapsTo L (L ⁻¹' V) V := fun _ hz => hz
  exact circleSubmeanOn_of_psh (hu.psh (hV.preimage hL.continuous)
    (hf.comp hL.continuous.continuousOn hmap) (hm.comp hmap) (v := w ∘ L)
    ⟨hw.1.comp hL.differentiableOn hmap, fun z hz => hw.2 _ hz⟩)

/-- One-dimensional discs are included in the arbitrary-dimensional
tests by using the first coordinate of a one-dimensional product. -/
theorem Normalized.discNormalized (hu : A.Normalized t u) : A.DiscNormalized t u := by
  refine ⟨hu.1, hu.2.1, ?_⟩
  intro V hV f hf hm w hw _ _
  let L : LogSpace 1 0 →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) (Fin 0 → ℂ))
  let I : ℂ →L[ℂ] LogSpace 1 0 := (ContinuousLinearMap.id ℂ ℂ).smulRight (1, 0)
  have hLI (z : ℂ) : L (I z) = z := by simp [L, I]
  have hmap : MapsTo L (L ⁻¹' V) V := fun _ hz => hz
  have hpsh := hu.2.2 1 0 _ (hV.preimage L.continuous) (f ∘ L)
    (hf.comp L.continuous.continuousOn hmap) (hm.comp hmap) (w ∘ L)
    ⟨hw.1.comp L.differentiable.differentiableOn hmap, fun z hz => hw.2 _ hz⟩
  apply circleSubmeanOn_of_psh
  have he : I ⁻¹' (L ⁻¹' V) = V := by ext z; simp [hLI]
  simpa only [he, Function.comp_apply, hLI] using hpsh.comp_continuousLinearMap I

theorem discNormalized_iff_normalized : A.DiscNormalized t u ↔ A.Normalized t u :=
  ⟨DiscNormalized.normalized, Normalized.discNormalized⟩

end FSFamily
end UniformSkoda
