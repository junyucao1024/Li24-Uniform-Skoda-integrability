module

public import UniformSkoda.Intrinsic.Chart
import UniformSkoda.Forms.FullRank
import UniformSkoda.Forms.AlgebraEvaluation

/-!
# Nonvanishing in an intrinsic analytic chart

Li §1, formula (2). The base coordinate itself is a regular function.
Together with finitely many regular functions on the total space it
recovers the chart parameter locally. A nonzero differential minor of
these functions therefore witnesses nonvanishing of any generating
top form. The same minor gives continuity of the coefficient without
using a projective embedding.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction

namespace UniformSkoda.Punctured

attribute [local instance] affineSectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {A : CurveChart s}
    {n a b : ℕ} {r : Ambient a b → ℂ} {x : Ambient a b → SchemePoint Z}
    {V : Set (Ambient a b)} {w : Ambient a b}

namespace SchemePoint

/-- A function on the affine base, evaluated at a complex point. -/
theorem value_basePoint (q : ComplexPoint R) (s : R) :
    value ((Scheme.ΓSpecIso (.of R)).inv s) ⟨basePoint q⟩ = q s := by
  rw [value_of_mem (show (⟨basePoint q⟩ : SchemePoint _).base ∈
    (⊤ : (Spec (.of R)).Opens) from trivial), evalAt]
  have he := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom q.toRingHom)
  have h' := congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) he
  rw [Iso.inv_hom_id_assoc, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at h'
  exact ConcreteCategory.congr_hom h' s

/-- Differential minor in intrinsic coordinates. -/
private def minor (h : a + b + 1 = n) {U : Z.Opens}
    (u : Fin n → Γ(Z, U)) (x : Ambient a b → SchemePoint Z) (w : Ambient a b) : ℂ :=
  (Matrix.of fun i j =>
    fderiv ℂ (fun z => value (u i) (x z)) w (ambientBasis h j)).det

private theorem ParamAt.exists_minor (h : a + b + 1 = n) (hx : ParamAt r x w)
    (hr : ∃ t : Γ(Z, ⊤), ∀ᶠ z in 𝓝 w, value t (x z) = r z) :
    ∃ W : Z.affineOpens, (x w).base ∈ W.val ∧
      ∃ u : Fin n → Γ(Z, W.val), minor h u x w ≠ 0 := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨U, hu, k, f, g, hg, he⟩ := hx.leftInverse
  obtain ⟨_, ⟨O, ha, rfl⟩, ho, hsub⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open hu U.isOpen
  let W : Z.affineOpens := ⟨O, ha⟩
  have hw : (x w).base ∈ W.val := ho
  let F : Fin (k + 1) → Γ(Z, W.val) := Fin.cons
    ((Z.presheaf.map (homOfLE (show W.val ≤ ⊤ from le_top)).op).hom t)
    (fun i => (Z.presheaf.map (homOfLE (show W.val ≤ U from hsub)).op).hom (f i))
  let v := fun z j => value (F j) (x z)
  let H : (Fin (k + 1) → ℂ) → ℂ × (Fin k → ℂ) := fun y => (y 0, fun i => y i.succ)
  have hH : AnalyticAt ℂ H (v w) :=
    (ComplexPoint.analyticAt_proj 0 _).prod
      (AnalyticAt.pi fun i => ComplexPoint.analyticAt_proj i.succ _)
  have hv : ∀ᶠ z in 𝓝 w, H (v z) = (r z, fun i => value (f i) (x z)) := by
    filter_upwards [ht, hx.continuousAt.eventually ((isOpen_locus W.val).eventually_mem hw)]
      with z hz hzw
    apply Prod.ext
    · change value (F 0) (x z) = r z
      rw [show F 0 = _ from Fin.cons_zero .., value_restrict _ _ hzw, hz]
    · funext i
      change value (F i.succ) (x z) = value (f i) (x z)
      rw [show F i.succ = _ from Fin.cons_succ .., value_restrict _ _ hzw]
  have hleft : (g ∘ H) ∘ v =ᶠ[𝓝 w] id := by
    filter_upwards [he, hv] with z hz hz'
    exact (congrArg g hz').trans hz
  have hv' : AnalyticAt ℂ v w := AnalyticAt.pi fun j => hx.analyticAt_value (F j) hw
  obtain ⟨l, hl⟩ := exists_det_coord_ne_zero h hv'.differentiableAt
    (hg.comp_of_eq hH hv.self_of_nhds).differentiableAt hleft
  exact ⟨W, hw, F ∘ l, hl⟩

private theorem ParamAt.continuousAt_minor (h : a + b + 1 = n) (hx : ParamAt r x w)
    {W : Z.affineOpens} (hw : (x w).base ∈ W.val) (u : Fin n → Γ(Z, W.val)) :
    ContinuousAt (minor h u x) w := by
  let B := fun z => Matrix.of fun i j =>
    fderiv ℂ (fun z => value (u i) (x z)) z (ambientBasis h j)
  have hb : ContinuousAt B w := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun _ =>
    (hx.analyticAt_value (u i) hw).fderiv.continuousAt.clm_apply continuousAt_const
  have hd : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) := continuous_id.matrix_det
  exact hd.continuousAt.comp hb

private theorem minor_eq_mul {σ : Z ⟶ ground} (η : GlobalGenerator σ n)
    (h : a + b + 1 = n) (W : Z.affineOpens) (u : Fin n → Γ(Z, W.val)) :
    ∃ g : Γ(Z, W.val), ∀ {z : Ambient a b} {c : ℂ}, (x z).base ∈ W.val →
      Evaluates η x z (ambientBasis h) c → minor h u x z = value g (x z) * c := by
  let D := exteriorPower.ιMulti (AffineSections σ W) n
    (fun i => KaehlerDifferential.D ℂ (AffineSections σ W) (u i))
  have hm : D ∈ Submodule.span (AffineSections σ W) {η.form W} :=
    (η.generates W).symm ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨g, ?_⟩
  intro z c hz he
  obtain ⟨y, D', hy, hd, rfl⟩ := he W hz
  have hv := congrArg (evalDifferential y D') hg
  rw [evalDifferential_smul, hy, evalDifferential_wedge] at hv
  simp only [hd] at hv
  exact hv.symm

end SchemePoint

open SchemePoint

private theorem OverChart.exists_parameter (h : OverChart π A r x V)
    (ho : IsOpen V) (hw : w ∈ V) :
    ∃ t : Γ(Z, ⊤), ∀ᶠ z in 𝓝 w, value t (x z) = r z := by
  refine ⟨((affineBase π).app ⊤).hom ((Scheme.ΓSpecIso (.of R)).inv s), ?_⟩
  filter_upwards [ho.eventually_mem hw] with z hz
  have he : map (affineBase π) (x z) = ⟨basePoint (A.chart (r z))⟩ :=
    SchemePoint.ext (h z hz).2.2
  refine (value_map (affineBase π) ((Scheme.ΓSpecIso (.of R)).inv s) (x z)).symm.trans ?_
  rw [he, value_basePoint, A.parameter _ (h z hz).1]

/-- The coefficient of a trivializing top form on the original space
is continuous and nonvanishing in every chart used by (2). -/
theorem OverChart.regular_coefficient (h : OverChart π A r x V)
    (ho : IsOpen V) (hw : w ∈ V) (hx : ParamAt r x w)
    {η : GlobalGenerator (complexBase π) n} {c : Ambient a b → ℂ}
    (hdim : a + b + 1 = n) (hc : ∀ z ∈ V, Evaluates η x z (ambientBasis hdim) (c z)) :
    ContinuousAt c w ∧ c w ≠ 0 := by
  obtain ⟨W, hw', u, hdet⟩ := hx.exists_minor hdim (h.exists_parameter ho hw)
  obtain ⟨g, hg⟩ := minor_eq_mul (x := x) η hdim W u
  have hne : value g (x w) * c w ≠ 0 := (hg hw' (hc w hw)).symm.trans_ne hdet
  have hcont : ContinuousAt (fun z => value g (x z)) w := (hx.analyticAt_value g hw').continuousAt
  refine ⟨((hx.continuousAt_minor hdim hw' u).div hcont (left_ne_zero_of_mul hne)).congr ?_,
    right_ne_zero_of_mul hne⟩
  filter_upwards [ho.eventually_mem hw, hx.continuousAt.eventually
    ((isOpen_locus W.val).eventually_mem hw'), hcont.eventually_ne (left_ne_zero_of_mul hne)]
    with z hz hzw hgz
  exact (div_eq_iff hgz).mpr ((hg hzw (hc z hz)).trans (mul_comm ..))

end UniformSkoda.Punctured
