module

public import UniformSkoda.Toroidal.Implicit

/-!
# Every point of the local monomial equations lies on the global graph

The parameter slice is a smooth complete intersection. Moving each
vanishing parameter away from zero gives a punctured arc tending to the
prescribed point. This keeps all the branches of the normalization.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open scoped ContDiff

variable {X B : Type*} [MetricSpace X] {r d M : ℕ} {w : Weight r}

/-- Local smooth normal crossings equations with holomorphic changes of
coordinates and local generators. The coefficients used to put the
projective systems together may be only smooth. -/
structure Atlas (F : Frames X B w) (d : ℕ) where
  chart : B → OpenPartialHomeomorph X (Disc d)
  source : ∀ b x, F.ρ b x ≠ 0 → x ∈ (chart b).source
  change : ∀ b c x, F.ρ b x ≠ 0 → F.ρ c x ≠ 0 →
    AnalyticAt ℂ (chart c ∘ (chart b).symm) (chart b x)
  normal : ∀ b x, F.ρ b x ≠ 0 → Transverse (F.f b ∘ (chart b).symm) (chart b x)
  analytic : ∀ b c x, F.ρ b x ≠ 0 → F.ρ c x ≠ 0 →
    AnalyticAt ℂ (F.unit b c ∘ (chart b).symm) (chart b x)
  smooth : ∀ b c x, F.ρ b x ≠ 0 → ∀ a,
    ContDiffAt ℝ ∞ (F.weight b c a ∘ (chart b).symm) (chart b x)

namespace Atlas

variable {F : Frames X B w} (A : Atlas F d) (D : Cells w M) [Fintype B]
  {b : B} {s : D.tops} {x : X} {y : D.Affine s}

/-- The local equations, with the coordinates passing through the point
listed after the equations. -/
@[expose] def system (b : B) (s : D.tops) (y : D.Affine s) :=
  D.constraints s (F.f b ∘ (A.chart b).symm) y

abbrev Param (b : B) (s : D.tops) (x : X) (y : D.Affine s) :=
  Implicit.Param (A.system D b s y) (A.chart b x,y) d

omit [Fintype B] in
theorem exists_param (hx : F.ρ b x ≠ 0) (he : F.f b x = D.project s y) :
    Nonempty (A.Param D b s x y) := by
  have h := A.normal b _ hx
  have e : (F.f b ∘ (A.chart b).symm) (A.chart b x) = D.project s y := by
    rw [Function.comp_apply,(A.chart b).left_inv (A.source b _ hx),he]
  apply Implicit.exists_param (D.analytic_constraints s h.hol y) (D.constraints_zero s e)
    (D.rank s h e)
  rw [Module.finrank_prod,D.finrank s,Module.finrank_pi,Fintype.card_fin,add_comm]

omit [Fintype B] in
theorem inverse_eq (P : A.Param D b s x y) :
    ∀ᶠ u in 𝓝 0, F.f b ((A.chart b).symm (P.inverse u).1) =
        D.project s (P.inverse u).2 ∧ P.chart (P.inverse u) = u := by
  filter_upwards [P.right] with _ hu
  exact ⟨sub_eq_zero.mp hu.1,hu.2⟩

omit [Fintype B] in
theorem inverse_coord (P : A.Param D b s x y) :
    ∀ᶠ u in 𝓝 0, ∀ i : D.Active s y, (P.inverse u).2 i.val = u (P.index i) := by
  filter_upwards [P.right] with u hu
  intro i
  exact (P.coordinate _ i).symm.trans (congrFun hu.2 _)

omit [Fintype B] in
theorem punctured_arc (P : A.Param D b s x y) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, (P.inverse (fun _ => t)).2 i ≠ 0 := by
  have hu : Tendsto (fun t : ℂ => fun _ : Fin d => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply eventually_all.mpr
  intro i
  by_cases hi : y i = 0
  · filter_upwards [hu.eventually (A.inverse_coord D P),self_mem_nhdsWithin] with t ht ht'
    rw [ht ⟨i,hi⟩]
    exact ht'
  have hv := P.invHol.continuousAt.tendsto.comp hu
  rw [P.fromCentre] at hv
  exact (tendsto_pi_nhds.mp hv.snd_nhds i).eventually_ne hi

/-- Obtain a point of the punctured graph from a solution with nonzero
coordinates. -/
theorem locus_of_eq (hx : F.ρ b x ≠ 0) (he : F.f b x = D.project s y)
    (hy : ∀ i, y i ≠ 0) : F.plot D b s x y ∈ F.locus D := by
  have ht := (D.parameter_ne_iff s y).mpr hy
  have hf : F.π x = D.parameter s y ^ M := by
    rw [← F.equation _ _ hx,he,D.equation]
  refine ⟨⟨_,hx⟩,ht,hf,?_⟩
  change F.plot D b s x y = F.embed D x (D.parameter s y)
  rw [← F.plot_torus D s hx ht hf,he,D.torus_input s hy]

omit [Fintype B] in
theorem pair_tendsto (hx : F.ρ b x ≠ 0) (P : A.Param D b s x y) :
    Tendsto (fun u => ((A.chart b).symm (P.inverse u).1,(P.inverse u).2))
      (𝓝 0) (𝓝 (x,y)) := by
  have h := P.invHol.continuousAt.tendsto
  rw [P.fromCentre] at h
  have hm := A.source b x hx
  have ht := (A.chart b).continuousAt_symm ((A.chart b).map_source hm)
  have hl := ht.tendsto
  rw [(A.chart b).left_inv hm] at hl
  exact (hl.comp h.fst_nhds).prodMk_nhds h.snd_nhds

include A in
theorem plot_total (hx : F.ρ b x ≠ 0) (he : F.f b x = D.project s y) :
    F.plot D b s x y ∈ F.total D := by
  obtain ⟨P⟩ := A.exists_param D hx he
  have hu : Tendsto (fun t : ℂ => fun _ : Fin d => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp := (A.pair_tendsto D hx P).comp hu
  refine ⟨⟨_,hx⟩,mem_closure_of_tendsto
    ((F.continuousAt_plot D s hx y).tendsto.comp hp) ?_⟩
  filter_upwards [hp.fst_nhds.eventually (F.eventually_good hx),hu.eventually
    (A.inverse_eq D P),A.punctured_arc D P] with t ht ht' ht''
  exact locus_of_eq D ht ht'.1 ht''

end Atlas

end UniformSkoda.Toroidal
