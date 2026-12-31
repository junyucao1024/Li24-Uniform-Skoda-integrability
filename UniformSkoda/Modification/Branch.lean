module

public import UniformSkoda.Modification.Stratum
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# A holomorphic quotient on the normalized branch

The monomial in the saturation is nonzero on the open stratum. Dividing
by it is legitimate on a full neighbourhood, including the central
point. No root of a varying unit has to be chosen on an overlap.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace X] [ChartedSpace E X]
  {I : Type*} {d : ℕ}


open Frames Cells

theorem Frames.dense_base {B : Type*} [Fintype B] {r M : ℕ} {w : Weight r}
    (F : Frames X B w) (D : Cells w M) (q : F.Space D) :
    q ∈ closure {y | F.base D y ≠ 0} := by
  apply closure_subtype.mpr
  apply closure_mono _ q.property.2
  intro y hy
  exact ⟨⟨y,hy.1,subset_closure hy⟩,hy.2.1,rfl⟩

namespace Ground.Prepared

variable {S : Ground E X I d} [Fintype I] (R : S.Prepared)
  {M : ℕ} (D : Cells S.weight M) (hd : D.Reduced)

theorem lower_eq {b : Fin R.size} (s : D.tops) {q : R.frames.Space D}
    (hp : q.val ∈ R.frames.patch D b s) (i : I) :
    (R.P b).eqn i (R.frames.down D q) = D.project s (readChart D b s q.val) (inc i) := by
  rw [← R.frames.local_eq D q.property hp]
  exact ((R.P b).tuple_inc _ i).symm

theorem base_eq {b : Fin R.size} (s : D.tops) {q : R.frames.Space D}
    (hp : q.val ∈ R.frames.patch D b s) :
    D.parameter s (readChart D b s q.val) = R.frames.base D q :=
  congrArg (fun p => p.2.1) (R.frames.plot_read D q.property hp)

include hd in
theorem branch_unit {b : Fin R.size} {s : D.tops} {q : R.frames.Space D}
    (hp : q.val ∈ R.frames.patch D b s) {i : I} (h : S.Alone (R.frames.down D q) i) :
    D.mono s (branch S.weight M (inc i)) (readChart D b s q.val) ≠ 0 := by
  apply D.branch_ne s hd
  intro k hk
  rw [← R.frames.local_eq D q.property hp]
  rcases inc_cases (I := I) k with rfl|⟨j,rfl⟩
  · exact R.f_unit hp.1
  rw [Ne,R.f_zero hp.1]
  exact fun e => hk (congrArg inc ((h j).mp e))

include hd in
theorem branch_germ {b : Fin R.size} {s : D.tops} {q : R.frames.Space D}
    (hp : q.val ∈ R.frames.patch D b s) (i : I) :
    ∀ᶠ y : R.frames.Space D in 𝓝 q,
      D.mono s (branch S.weight M (inc i)) (readChart D b s y.val) *
        (R.P b).eqn i (R.frames.down D y) = R.frames.base D y ^ (M / S.m i) := by
  filter_upwards [continuousAt_subtypeVal.eventually
    ((R.frames.open_patch D b s).eventually_mem hp)] with y hy
  rw [R.lower_eq D s hy,D.branch_factor s hd,R.base_eq D s hy,S.multiplicity]

include hd in
/-- Pull back any function vanishing on the old component. The power
is the quotient by the actual multiplicity of that component. -/
theorem divide {q : R.frames.Space D} {i : I} (h : S.Alone (R.frames.down D q) i)
    {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f (R.frames.down D q))
    (hz : ∀ᶠ x in 𝓝 (R.frames.down D q), x ∈ S.C i → f x = 0) :
    letI := R.atlas.charted D
    ∃ g : R.frames.Space D → ℂ, ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ) ω g q ∧
      ∀ᶠ y in 𝓝 q, f (R.frames.down D y) = R.frames.base D y ^ (M / S.m i) * g y := by
  let := R.atlas.charted D
  obtain ⟨b,s,hp⟩ := R.frames.cover D q.property
  obtain ⟨a,ha,he⟩ := (R.P b).divide (R.active hp.1) ((h i).mpr rfl) hf hz
  let c := fun y : R.frames.Space D =>
    D.mono s (branch S.weight M (inc i)) (readChart D b s y.val)
  have hc : ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ) ω c q :=
    (D.analytic_mono s _ _).contDiffAt.contMDiffAt.comp q (R.atlas.hol_read D q hp)
  have hn : c q ≠ 0 := R.branch_unit D hd hp h
  refine ⟨fun y => a (R.frames.down D y) / c y,
    (ha.comp q (R.link.hol_down D q)).div₀ hc hn,?_⟩
  filter_upwards [(R.frames.continuous_down D).continuousAt.eventually he,
    R.branch_germ D hd hp i, hc.continuousAt.eventually_ne hn] with y hy hy' hn'
  rw [hy,← hy']
  change _ = c y * _ * (_ / c y)
  field_simp

end Ground.Prepared

end UniformSkoda.Toroidal
