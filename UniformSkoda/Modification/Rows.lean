module

public import UniformSkoda.Toroidal.Equations
public import UniformSkoda.Modification.Vertical

/-!
# Relative Fubini–Study potentials on the toric modification
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Frames IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {X B : Type*} [MetricSpace X] {r d M : ℕ} {w : Weight r}
  {F : Frames X B w} (D : Cells w M) [Fintype B]
  {b c : B} {s t : D.tops} {q : F.Space D}

namespace Frames

variable (F)

@[expose] def vector (b : B) (s : D.tops) (p : F.Space D) : Index B D → ℂ :=
  F.row D b s p.val.1 (readChart D b s p.val)

@[expose] def relative (b : B) (s : D.tops) : F.Space D → ℝ :=
  fsPotential 1 ∘ F.vector D b s

@[expose] def factor (b : B) (s : D.tops) (c : B) (t : D.tops) (p : F.Space D) : ℂ :=
  charVal (F.unit b c p.val.1) (D.base t) * D.ratio s (readChart D b s p.val) ⟨t,none⟩

theorem factor_ne (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) :
    F.factor D b s c t q ≠ 0 :=
  mul_ne_zero (charVal_ne (F.unit_ne _ _ _ h.1 h'.1) _) (F.ratio_ne D h h')

theorem vector_key (h : q.val ∈ F.patch D b s) :
    F.vector D b s q (key D b s) = F.ρ b q.val.1 := F.row_key D s h.1 _

theorem vector_ne (h : q.val ∈ F.patch D b s) : F.vector D b s q ≠ 0 :=
  F.row_ne D s h.1 _

theorem vector_line (h : q.val ∈ F.patch D b s) :
    MatrixBox.line (F.vector D b s q) = q.val.2.2 :=
  congrArg (fun p => p.2.2) (F.plot_read D q.property h)

theorem vector_change (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) :
    F.vector D b s q = F.factor D b s c t q • F.vector D c t q := by
  have h₁ : F.vector D b s q (key D c t) ≠ 0 := F.key_ne D h h'
  have h₂ : F.vector D c t q (key D c t) ≠ 0 := F.key_ne D h' h'
  have he : F.vector D b s q (key D c t) =
      F.factor D b s c t q * F.vector D c t q (key D c t) := by
    rw [F.vector_key D h']
    simp only [vector,row,weight,key,factor,Cells.word_none]
    ring
  ext1 k
  have hm := (MatrixBox.read_line h₁ k).symm
  rw [F.vector_line D h,← F.vector_line D h',MatrixBox.read_line h₂] at hm
  rw [Pi.smul_apply,smul_eq_mul]
  have hh := (div_eq_iff h₁).mp hm
  rw [hh,he]
  field_simp

end Frames

namespace Atlas

variable (A : Atlas F d)

/-- In ambient coordinates a smooth coefficient times a holomorphic
monomial gives each component of the projective lift. -/
@[expose] def ambient (b : B) (s : D.tops) (z : Disc d × D.Affine s) : Index B D → ℂ :=
  F.row D b s ((A.chart b).symm z.1) z.2

theorem smooth_ambient {x : X} (hx : F.ρ b x ≠ 0) (s : D.tops) (y : D.Affine s) :
    ContDiffAt ℝ ∞ (A.ambient D b s) (A.chart b x,y) := by
  apply contDiffAt_pi.mpr
  intro k
  have hm := (D.analytic_mono s (D.word k.2 - D.base s) y).contDiffAt
    (n := ∞)
  exact ((A.smooth b k.1 x hx (D.word k.2)).comp (_,y) contDiffAt_fst).mul
    ((hm.restrict_scalars ℝ).comp _ contDiffAt_snd)

theorem ambient_eq (h : q.val ∈ F.patch D b s) :
    A.ambient D b s (A.decode D b s q) = F.vector D b s q := by
  rw [ambient,decode,(A.chart b).left_inv (A.source _ _ h.1)]
  rfl

theorem ambient_vertical {x : X} (hx : F.ρ b x ≠ 0) (s : D.tops) (y : D.Affine s)
    (v : D.Affine s) (hv : v ≠ 0) :
    0 < levi (fun z => fsPotential 1 (A.ambient D b s (A.chart b x,z))) y v := by
  have he : (fun z => A.ambient D b s (A.chart b x,z)) = F.row D b s x := by
    ext1 z
    rw [ambient,(A.chart b).left_inv (A.source _ _ hx)]
  change 0 < levi (fsPotential 1 ∘ (fun z => A.ambient D b s (A.chart b x,z))) _ _
  rw [he]
  apply fs_positive hx _ (key D b s) (F.row_key D s hx) _ hv
  · apply contDiffAt_pi.mpr
    intro k
    exact contDiffAt_const.mul (D.analytic_mono s (D.word k.2 - D.base s) y).contDiffAt
  intro j
  exact ⟨(b,⟨s,some j⟩),fun z => by simp [row,F.self_weight hx]⟩

theorem ambient_near (h : q.val ∈ F.patch D b s) :
    F.vector D b s =ᶠ[𝓝 q] A.ambient D b s ∘ A.decode D b s := by
  filter_upwards [continuousAt_subtypeVal.eventually ((F.open_patch D b s).eventually_mem h)]
    with p hp
  exact (A.ambient_eq D (q := p) hp).symm

theorem smooth_vector (h : q.val ∈ F.patch D b s) :
    letI := A.charted D
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
      {g : G → F.Space D} {z : G}, g z = q →
       ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,Disc d) ω g z → ContDiffAt ℝ ∞ (F.vector D b s ∘ g) z := by
  let := A.charted D
  intro G _ _ g z e hg
  subst q
  have ha := contMDiffAt_iff_contDiffAt.mp ((A.hol_decode D _ h).comp z hg)
  have hs : ContDiffAt ℝ ∞ (A.ambient D b s) (A.decode D b s (g z)) :=
    A.smooth_ambient D h.1 s _
  have hc := hs.comp z ((ha.restrict_scalars ℝ).of_le (by simp : (∞ : ℕ∞ω) ≤ ω))
  exact hc.congr_of_eventuallyEq ((A.ambient_near D h).comp_tendsto hg.continuousAt)

theorem continuous_vector (h : q.val ∈ F.patch D b s) :
    ContinuousAt (F.vector D b s) q := by
  have hc := F.continuousAt_row D s h.1 (readChart D b s q.val)
  refine hc.comp_of_eq (f := fun p : F.Space D => (p.val.1,readChart D b s p.val)) ?_ rfl
  exact continuousAt_subtypeVal.fst.prodMk ((F.continuousAt_readChart D h).comp
    continuousAt_subtypeVal)

theorem factor_hol (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) :
    letI := A.charted D
    ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ) ω (F.factor D b s c t) q := by
  let := A.charted D
  let z := A.decode D b s q
  let H := fun u : Disc d × D.Affine s =>
    charVal (F.unit b c ((A.chart b).symm u.1)) (D.base t) * D.ratio s u.2 ⟨t,none⟩
  have ha : AnalyticAt ℂ H z := by
    have hu := A.analytic b c _ h.1 h'.1
    have hv := analytic_charVal (F.unit_ne _ _ _ h.1 h'.1) (D.base t)
    have hh : (F.unit b c ∘ (A.chart b).symm) (A.chart b q.val.1) =
        F.unit b c q.val.1 := by rw [Function.comp_apply,(A.chart b).left_inv
          (A.source _ _ h.1)]
    exact ((hv.comp_of_eq hu hh).comp_of_eq (analyticAt_fst (p := z)) rfl).mul
      ((D.analytic_mono s (D.word ⟨t,none⟩ - D.base s) _).comp analyticAt_snd)
  apply (ha.contDiffAt.contMDiffAt.comp q (A.hol_decode D _ h)).congr_of_eventuallyEq
  filter_upwards [continuousAt_subtypeVal.eventually ((F.open_patch D b s).eventually_mem h)]
    with p hp
  simp only [Function.comp_apply,H,decode,(A.chart b).left_inv (A.source _ _ hp.1),factor]

theorem relative_agree (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) :
    letI := A.charted D
    Agree (Disc d) (F.relative D b s) (F.relative D c t) q := by
  let := A.charted D
  intro G _ _ g z e hg v
  subst q
  have hd := (contMDiffAt_iff_contDiffAt.mp
    ((A.factor_hol D h h').comp z hg)).analyticAt
  have hs := A.smooth_vector D h' rfl hg
  refine fs_unit (f := F.vector D c t ∘ g) (g := F.vector D b s ∘ g)
    (hs.of_le (by simp)) (F.vector_ne D h') hd (F.factor_ne D h h') ?_ v
  filter_upwards [(continuousAt_subtypeVal.comp hg.continuousAt).eventually
    ((F.open_patch D b s).eventually_mem h),
    (continuousAt_subtypeVal.comp hg.continuousAt).eventually
    ((F.open_patch D c t).eventually_mem h')] with a h₁ h₂
  exact F.vector_change D (q := g a) h₁ h₂

end Atlas

end UniformSkoda.Toroidal
