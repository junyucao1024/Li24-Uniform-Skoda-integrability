module

public import UniformSkoda.Modification.Step
public import UniformSkoda.Toroidal.RayPoint
public import UniformSkoda.Toroidal.BranchPoint

/-!
# The open exceptional stratum and its strict transform

Global labels are retained only for divisors occurring on the model.
We exhibit the label by an actual point and characterize every component
through it, before and after reduction.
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


open Frames

namespace Ground

@[expose] def Alone (S : Ground E X I d) (x : X) (i : I) : Prop :=
  ∀ j, x ∈ S.C j ↔ j = i

variable {S : Ground E X I d}

/-- Divisibility by a reduced local equation is tested on the divisor,
without requiring the function being divided to be another coordinate. -/
theorem Piece.divide (P : S.Piece) {x : X} (hp : x ∈ P.U) {i : I} (hx : x ∈ S.C i)
    {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ S.C i → f y = 0) :
    ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω g x ∧
      ∀ᶠ y in 𝓝 x, f y = P.eqn i y * g y := by
  obtain ⟨j,rfl,_⟩ := (P.labels x hp i).mp hx
  have ht : ∀ᶠ y in 𝓝 x, P.e y j = 0 → f y = 0 := by
    filter_upwards [hz,P.isOpen.eventually_mem hp] with y hy hu
    exact fun he => hy ((P.labels y hu _).mpr ⟨j,rfl,he⟩)
  refine ⟨_,(divide_hol P.e (P.source hp) (P.hol _ hp)
    (P.inverse _ hp) j f hf ht).1,?_⟩
  filter_upwards [ht,P.isOpen.eventually_mem hp] with y hy hu
  have hv : ∀ z ∈ ({P.e y} : Set (Disc d)), z j = 0 → (f ∘ P.e.symm) z = 0 := by
    rintro _ rfl
    rwa [Function.comp_apply,P.e.left_inv (P.source hu)]
  rw [P.eqn_label, Function.comp_apply,Manifold.mul_coordQuot j.val _ hv (mem_singleton _),
    Function.comp_apply,P.e.left_inv (P.source hu)]

namespace Prepared

variable [Fintype I] (R : S.Prepared) {M : ℕ} (D : Cells S.weight M)

theorem of_ray {q : R.frames.Space D} {v : Vec (Fintype.card I)}
    (h : ∀ u, q ∈ R.frames.divisor D u ↔ u = v) :
    letI := R.atlas.charted D
    ∃ i, (R.lift D).Alone q i ∧ i.val = v := by
  let := R.atlas.charted D
  let i : R.frames.Label D := ⟨v,q,(h v).mpr rfl⟩
  exact ⟨i,fun j => (h j.val).trans ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩,rfl⟩

/-- Blow up the indicated intersection. The multiplicity conclusion
is computed in the chart of the exceptional ray. -/
theorem exceptional (J : Crossing (Fintype.card I))
    (hm : ∀ i ∈ J.labels, S.weight.m i = 1) {x : X}
    {b : Fin R.size} (hb : R.frames.ρ b x ≠ 0)
    (hz : ∀ i, x ∈ S.C i ↔ inc i ∈ J.labels) :
    let D := J.blowup S.weight
    letI := R.atlas.charted D
    ∃ q : R.frames.Space D, ∃ i : R.frames.Label D,
      R.frames.down D q = x ∧ (R.lift D).Alone q i ∧ (R.lift D).m i = J.labels.card ∧
      (∀ y ∈ (R.lift D).C i, ∀ j, inc j ∈ J.labels → R.frames.down D y ∈ S.C j) ∧
      ∃ r : R.frames.Space D → ℂ, ∀ k ∈ J.labels, ∃ u : R.frames.Space D → ℂ,
        ContinuousAt u q ∧ u q = 1 ∧
        ∀ᶠ y in 𝓝 q, R.frames.f b (R.frames.down D y) k = r y * u y := by
  let D := J.blowup S.weight
  let := R.atlas.charted D
  let s : D.tops := ⟨D.nonempty.choose,D.nonempty.choose_spec⟩
  have hs : ∀ j, R.frames.f b x j = 0 ↔ 0 < (J.exc s).val j := by
    intro j
    change _ ↔ 0 < J.exceptional j
    rw [J.exceptional_apply]
    rcases inc_cases (I := I) j with rfl|⟨i,rfl⟩
    · simp [J.unit,R.f_unit hb]
    by_cases he : inc i ∈ J.labels <;> simp [R.f_zero hb,hz,he]
  obtain ⟨q,hq,hr,hp,a,ha,hy⟩ := R.atlas.realize D hb s (J.exc s) hs
  obtain ⟨i,hi,he⟩ := R.of_ray D hr
  refine ⟨q,i,hq,hi,?_,?_,?_⟩
  · change (S.weight.ht i.val / (1 : ℤ)).toNat = _
    rw [he]
    change (D.order s (J.exc s)).toNat = _
    rw [J.exceptional_order S.weight s hm,Int.toNat_natCast]
  · intro y hy j hj
    obtain ⟨c,hc⟩ := (show R.frames.down D y ∈ R.frames.domain from y.property.1)
    apply (R.f_zero hc j).mp
    apply R.frames.vanish D hc (show y ∈ R.frames.divisor D i.val from hy) (inc_ne j)
    rw [he]
    change 0 < J.exceptional (inc j)
    simp [hj]
  let Y := fun u : R.frames.Space D => readChart D b s u.val
  refine ⟨fun y => Y y (J.exc s), fun k hk => ?_⟩
  obtain ⟨z,hc,hz,he⟩ := J.direction S.weight s ha hy k hk
  refine ⟨z ∘ Y,hc.continuousAt.comp
    ((R.frames.continuousAt_readChart D hp).comp continuousAt_subtypeVal),hz,?_⟩
  filter_upwards [continuousAt_subtypeVal.eventually
    ((R.frames.open_patch D b s).eventually_mem hp)] with y hp'
  exact (congrFun (R.frames.local_eq D y.property hp') k).trans (he _)

/-- Take a point of the finite normalization over the open stratum.
The isomorphism there supplies the lift to a chart of the subdivision.
The graph equations identify the surviving component on the analytic
model, including at the central parameter. -/
theorem single_lift (hd : D.Reduced) {x : X} {i : I} (hx : x ∈ S.fibre 0) (h : S.Alone x i) :
    letI := R.atlas.charted D
    ∃ q : R.frames.Space D, R.frames.down D q = x ∧ (R.lift D).π q = 0 ∧
      ∃ j, (R.lift D).Alone q j := by
  let := R.atlas.charted D
  have : NeZero M := ⟨D.pos.ne'⟩
  obtain ⟨b,hb⟩ := R.inside hx
  obtain ⟨s,v,hv,hz⟩ := D.axis_ray (inc i)
  have hs : ∀ k, R.frames.f b x k = 0 ↔ k = inc i := by
    intro k
    rcases inc_cases (I := I) k with rfl|⟨j,rfl⟩
    · simp [R.f_unit hb,(inc_ne i).symm]
    rw [R.f_zero hb,h,inc_inj.eq_iff]
  obtain ⟨y,he,ht,u,hu,hu'⟩ := D.over_axis s hd (i := inc i) ⟨v,hv,hz⟩ _ hs
  let q : R.frames.Space D := ⟨R.frames.plot D b s x y,R.atlas.plot_total D hb he.symm⟩
  have hp : q.val ∈ R.frames.patch D b s := R.frames.plot_mem D s hb y
  have hr : readChart D b s q.val = y := R.frames.read_plot D s hb y
  have hm (k : Vec (Fintype.card I)) : q ∈ R.frames.divisor D k ↔ k = u.val := by
    rw [R.frames.in_divisor D hp,hr]
    constructor
    · rintro ⟨j,rfl,hj⟩
      exact congrArg Subtype.val (hu' j hj)
    exact fun hk => ⟨u,hk.symm,hu⟩
  obtain ⟨j,hj,_⟩ := R.of_ray D hm
  exact ⟨q,rfl,ht,j,hj⟩

end Prepared
end Ground

end UniformSkoda.Toroidal
