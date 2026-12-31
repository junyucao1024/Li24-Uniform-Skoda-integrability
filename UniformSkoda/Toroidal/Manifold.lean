module

public import UniformSkoda.Toroidal.Overlap
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The smooth complex manifold of the modification
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Frames IsManifold
open scoped Manifold ContDiff

variable {X B : Type*} [MetricSpace X] {r d M : ℕ} {w : Weight r}
  {F : Frames X B w} (A : Atlas F d) (D : Cells w M) [Fintype B]

namespace Atlas

variable {b c : B} {s t : D.tops}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E → F.Space D} {u : E}

theorem hol_change (hz : ContinuousAt z u)
    (h : (z u).val ∈ F.patch D b s) (h' : (z u).val ∈ F.patch D c t)
    (ha : AnalyticAt ℂ (A.decode D b s ∘ z) u) :
    AnalyticAt ℂ (A.decode D c t ∘ z) u := by
  have hx := analyticAt_fst.comp ha
  have hy := analyticAt_snd.comp ha
  have hu := A.analytic b c _ h.1 h'.1
  have hg : AnalyticAt ℂ (fun a => F.unit b c (z a).val.1) u := by
    refine (hu.comp_of_eq hx rfl).congr ?_
    filter_upwards [(continuousAt_subtypeVal.fst.comp hz).eventually
      ((A.chart b).eventually_left_inverse (A.source _ _ h.1))] with a he
    exact congrArg (F.unit b c) he
  have hn := F.unit_ne b c _ h.1 h'.1
  have hq : AnalyticAt ℂ (fun a => A.chart c (z a).val.1) u := by
    refine ((A.change b c _ h.1 h'.1).comp_of_eq hx rfl).congr ?_
    filter_upwards [(continuousAt_subtypeVal.fst.comp hz).eventually
      ((A.chart b).eventually_left_inverse (A.source _ _ h.1))] with a he
    exact congrArg (A.chart c) he
  refine hq.prod ?_
  change AnalyticAt ℂ (fun a j => readChart D c t (z a).val j) u
  apply analyticAt_pi_iff.mpr
  intro j
  have hr (k : D.Section) : AnalyticAt ℂ
      (fun a => D.ratio s (readChart D b s (z a).val) k) u :=
    (D.analytic_mono s (D.word k - D.base s) _).comp hy
  have hl := (analytic_charVal hn (D.dual t j)).comp_of_eq hg rfl
  refine ((hl.mul (hr ⟨t,some j⟩)).div (hr ⟨t,none⟩) (F.ratio_ne D h h')).congr ?_
  filter_upwards [(continuousAt_subtypeVal.comp hz).eventually
      ((F.open_patch D b s).eventually_mem h),
    (continuousAt_subtypeVal.comp hz).eventually
      ((F.open_patch D c t).eventually_mem h')] with a h₁ h₂
  exact (F.changes D (q := z a) h₁ h₂ j).symm

variable {A D} {p q : F.Space D}

namespace Local

theorem centre (L : A.Local D p) : L.e p = 0 := (L.forward p).trans L.P.atCentre

theorem coords (L : A.Local D p) (q : F.Space D)
    (i : D.Active L.s (readChart D L.b L.s p.val)) :
    L.e q (L.P.index i) = readChart D L.b L.s q.val i.val := by
  rw [L.forward,L.P.coordinate]
  rfl

theorem analytic_decode (L : A.Local D p) {v : Disc d} (hv : v ∈ L.e.target) :
    AnalyticAt ℂ (A.decode D L.b L.s ∘ L.e.symm) v := by
  refine (L.target v hv).2.congr ?_
  filter_upwards [L.e.open_target.mem_nhds hv] with y hy
  exact (L.target y hy).1.symm

theorem transition (L : A.Local D p) (R : A.Local D q) :
    ContDiffOn ℂ ω (L.e.symm.trans R.e) (L.e.symm.trans R.e).source := by
  intro v hv
  have hl : v ∈ L.e.target := hv.1
  have h₁ := (L.source _ (L.e.map_target hl)).1
  have h₂ := R.source (L.e.symm v) hv.2
  have hd := A.hol_change D (L.e.continuousAt_symm hl)
    h₁ h₂.1 (L.analytic_decode hl)
  have ha := h₂.2.comp_of_eq hd rfl
  have hm : (L.e.symm.trans R.e : Disc d → Disc d) =
      R.P.chart ∘ (A.decode D R.b R.s ∘ L.e.symm) := funext fun z => R.forward _
  rw [hm]
  exact ha.contDiffAt.contDiffWithinAt

end Local

variable (A D)

/-- Only the old local equations and projective ratios enter the atlas. -/
@[expose, instance_reducible] def charted : ChartedSpace (Disc d) (F.Space D) where
  atlas := range fun p => (A.localAt D p).e
  chartAt p := (A.localAt D p).e
  mem_chart_source p := (A.localAt D p).mem
  chart_mem_atlas p := ⟨p,rfl⟩

theorem manifold : letI := A.charted D; IsManifold 𝓘(ℂ,Disc d) ω (F.Space D) := by
  let := A.charted D
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  exact ((A.localAt D p).transition (A.localAt D q)).mono fun _ h => h.1

theorem local_mem (p : F.Space D) : letI := A.charted D
    (A.localAt D p).e ∈ maximalAtlas 𝓘(ℂ,Disc d) ω (F.Space D) := by
  let := A.charted D
  have := A.manifold D
  exact subset_maximalAtlas
    (show (A.localAt D p).e ∈ atlas (Disc d) (F.Space D) from ⟨p,rfl⟩)

end Atlas

end UniformSkoda.Toroidal
