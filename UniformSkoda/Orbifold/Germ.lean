module

public import UniformSkoda.Reduction.RamifiedFamilyTransition
import Hironaka.Manifold.BlowUp.Lift

/-!
# Finite analytic choices and division on a coordinate hyperplane

To compare the local Kummer covers in Li §3.2 we first work with germs on
the smooth modification. An analytic map with finitely many analytic
possibilities agrees locally with one of them. This detects the image of
a branch at a crossing, and later the constant phase of a lift.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda.Orbifold

section FiniteChoice

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {g : E → F}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
private theorem exists_local_choice (f : ι → E → F) (s : Finset ι)
    {U : Set E} (ho : IsOpen U) (hu : U.Nonempty)
    (hf : ∀ i, ContinuousOn (f i) U) (hg : ContinuousOn g U)
    (he : ∀ y ∈ U, ∃ i ∈ s, g y = f i y) :
    ∃ (i : ι) (z : E), z ∈ U ∧ g =ᶠ[𝓝 z] f i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨y, hy⟩ := hu
    obtain ⟨_, h, _⟩ := he y hy
    simp at h
  | @insert i s _ ih =>
    by_cases h : EqOn g (f i) U
    · obtain ⟨y, hy⟩ := hu
      exact ⟨i, y, hy, eventuallyEq_of_mem (ho.mem_nhds hy) fun _ hz => h hz⟩
    · let V := {y | y ∈ U ∧ g y ≠ f i y}
      have hv : IsOpen V := by
        refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
        have h := ((hg.continuousAt (ho.mem_nhds hy.1)).sub
            ((hf i).continuousAt (ho.mem_nhds hy.1))).eventually_ne (sub_ne_zero.mpr hy.2)
        filter_upwards [ho.mem_nhds hy.1, h] with z hz hz'
        exact ⟨hz, sub_ne_zero.mp hz'⟩
      have hn : V.Nonempty := by
        by_contra hn
        exact h (fun y hy => by_contra fun hne => hn ⟨y, hy, hne⟩)
      have hs : V ⊆ U := fun _ hy => hy.1
      obtain ⟨j, y, hy, h'⟩ := ih hv hn (fun j => (hf j).mono hs) (hg.mono hs) (by
        intro y hy
        obtain ⟨j, hj, he'⟩ := he y hy.1
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hy.2 he').elim
        exact ⟨j, hj, he'⟩)
      exact ⟨j, y, hs hy, h'⟩

/-- A pointwise finite choice between holomorphic maps is one fixed
choice on a neighbourhood if the resulting map is holomorphic. -/
theorem analytic_choice [Finite ι] [CompleteSpace F] (f : ι → E → F)
    (hf : ∀ i, AnalyticAt ℂ (f i) x) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, ∃ i, g y = f i y) : ∃ i, g =ᶠ[𝓝 x] f i := by
  classical
  let := Fintype.ofFinite ι
  have ha : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (f i) y :=
    eventually_all.mpr fun i => (hf i).eventually_analyticAt
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ha.and (hg.eventually_analyticAt.and he))
  have hu : AnalyticOnNhd ℂ g (ball x r) := fun _ hy => (hs hy).2.1
  have hv (i) : AnalyticOnNhd ℂ (f i) (ball x r) := fun _ hy => (hs hy).1 i
  obtain ⟨i, y, hy, h⟩ := exists_local_choice f Finset.univ isOpen_ball
    ⟨x, mem_ball_self hr⟩ (fun i => (hv i).continuousOn) hu.continuousOn
    (fun z hz => by simpa using (hs hz).2.2)
  have h' := hu.eqOn_of_preconnected_of_eventuallyEq (hv i) isPreconnected_ball hy h
  exact ⟨i, eventuallyEq_of_mem (ball_mem_nhds x hr) fun _ hz => h' hz⟩

end FiniteChoice

variable {p q p' q' : ℕ}

/-- Vertical projection on the (i)-th coordinate hyperplane. -/
@[expose] def cut (i : Option (Fin p)) (z : Ambient p q) : Ambient p q :=
  (Function.update z.1 i 0, z.2)

theorem cut_self {i : Option (Fin p)} {z : Ambient p q} (h : z.1 i = 0) :
    cut i z = z := Prod.ext (Function.update_eq_self_iff.mpr h.symm) rfl

theorem analyticAt_cut (i : Option (Fin p)) (z : Ambient p q) :
    AnalyticAt ℂ (cut i) z := by
  refine AnalyticAt.prod (AnalyticAt.pi
    (f := fun j (w : Ambient p q) => Function.update w.1 i 0 j) ?_) analyticAt_snd
  intro j
  by_cases h : j = i
  · simp only [h, Function.update_self]
    exact analyticAt_const
  · simp only [Function.update_of_ne h]
    exact (Reduction.ComplexPoint.analyticAt_proj j _).comp_of_eq analyticAt_fst rfl

/-- A holomorphic function vanishing on the germ of a coordinate
hyperplane has its local equation as an analytic factor. -/
theorem exists_coord_factor (i : Option (Fin p)) {z : Ambient p q} {f : Ambient p q → ℂ}
    (hf : AnalyticAt ℂ f z) (h : ∀ᶠ w in 𝓝 z, w.1 i = 0 → f w = 0) :
    ∃ φ : Ambient p q → ℂ, AnalyticAt ℂ φ z ∧
      ∀ᶠ w in 𝓝 z, f w = w.1 i * φ w := by
  let e := Fintype.equivFin (Option (Fin p) ⊕ Fin q)
  let L : Ambient p q ≃L[ℂ] (Fin (Fintype.card (Option (Fin p) ⊕ Fin q)) → ℂ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm)).toContinuousLinearEquiv
  let k := e (.inl i)
  have hL (w : Ambient p q) : L w k = w.1 i := by
    change ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm w)
      (e.symm (e (.inl i))) = _
    rw [e.symm_apply_apply]
    rfl
  have ha : AnalyticAt ℂ (f ∘ L.symm) (L z) :=
    hf.comp_of_eq (L.symm.analyticAt _) (L.symm_apply_apply z)
  have hz : Tendsto L.symm (𝓝 (L z)) (𝓝 z) := by
    simpa using L.symm.continuousAt (x := L z) |>.tendsto
  obtain ⟨U, hU, ho, hm⟩ := _root_.eventually_nhds_iff.mp (ha.eventually_analyticAt.and (hz.eventually h))
  have h0 (w) (hw : w ∈ U) (hw0 : w k = 0) : (f ∘ L.symm) w = 0 :=
    (hU w hw).2 (by rw [← hL, L.apply_symm_apply, hw0])
  let g := Manifold.coordQuot k (f ∘ L.symm)
  have hg : AnalyticAt ℂ g (L z) :=
    Manifold.analyticOnNhd_coordQuot k _ ho (fun w hw => (hU w hw).1) h0 _ hm
  refine ⟨g ∘ L, hg.comp (L.analyticAt _), ?_⟩
  filter_upwards [L.continuousAt.eventually (ho.eventually_mem hm)] with w hw
  have he : (L w) k * g (L w) = f (L.symm (L w)) := Manifold.mul_coordQuot k _ h0 hw
  rw [hL, L.symm_apply_apply] at he
  exact he.symm

/-- The image of a coordinate hyperplane under an analytic map into a
union of coordinate hyperplanes lies locally in one of the members. -/
theorem exists_coord_of_hyperplane {j : Option (Fin p')} {y : Ambient p' q'}
    (hj : y.1 j = 0) {g : Ambient p' q' → Ambient p q} (hg : AnalyticAt ℂ g y)
    (h : ∀ᶠ v in 𝓝 y, v.1 j = 0 → ∃ i, (g v).1 i = 0) :
    ∃ (i : Option (Fin p)) (u : Ambient p' q' → ℂ), AnalyticAt ℂ u y ∧
      ∀ᶠ v in 𝓝 y, (g v).1 i = v.1 j * u v := by
  have hc := analyticAt_cut j y
  have hg' := hg.comp_of_eq hc (cut_self hj)
  let f (i : Option (Fin p)) (v : Ambient p' q') := (g (cut j v)).1 i
  have hf (i) : AnalyticAt ℂ (f i) y :=
    (Reduction.ComplexPoint.analyticAt_proj i _).comp_of_eq
      (analyticAt_fst.comp_of_eq hg' rfl) rfl
  have ht : Tendsto (cut j) (𝓝 y) (𝓝 y) := by
    simpa only [cut_self hj] using hc.continuousAt.tendsto
  have he : ∀ᶠ v in 𝓝 y, ∃ i, (0 : ℂ) = f i v := by
    filter_upwards [ht.eventually h] with v hv
    obtain ⟨i, hi⟩ := hv (by simp [cut])
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := analytic_choice f hf analyticAt_const he
  refine ⟨i, exists_coord_factor j
    ((Reduction.ComplexPoint.analyticAt_proj i _).comp_of_eq
      (analyticAt_fst.comp_of_eq hg rfl) rfl) ?_⟩
  filter_upwards [hi] with v hv hv'
  simpa only [f, cut_self hv'] using hv.symm

/-- The equation of a branch pulls back by a coordinate change to
an equation of the corresponding branch times a holomorphic unit. -/
theorem exists_unit_of_inverse {x : Ambient p q} {y : Ambient p' q'}
    {f : Ambient p q → Ambient p' q'} {g : Ambient p' q' → Ambient p q}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y)
    (hxy : f x = y) (hgf : ∀ᶠ w in 𝓝 x, g (f w) = w)
    {j : Option (Fin p')} (hj : y.1 j = 0)
    (h : ∀ᶠ v in 𝓝 y, v.1 j = 0 → ∃ i, (g v).1 i = 0) :
    ∃ (i : Option (Fin p)) (u : Ambient p q → ℂ), x.1 i = 0 ∧
      AnalyticAt ℂ u x ∧ u x ≠ 0 ∧ ∀ᶠ w in 𝓝 x, (f w).1 j = w.1 i * u w := by
  obtain ⟨i, v, hv, he⟩ := exists_coord_of_hyperplane hj hg h
  have ht : Tendsto f (𝓝 x) (𝓝 y) := hxy ▸ hf.continuousAt.tendsto
  have ha : AnalyticAt ℂ (v ∘ f) x := hv.comp_of_eq hf hxy
  have h' : ∀ᶠ w in 𝓝 x, w.1 i = (f w).1 j * v (f w) := by
    filter_upwards [hgf, ht.eventually he] with w hw hw'
    rwa [hw] at hw'
  have hi : x.1 i = 0 := by simpa [hxy, hj] using h'.self_of_nhds
  let L : ℂ → Ambient p q := fun t => (Function.update x.1 i t, x.2)
  have hL : L 0 = x := cut_self hi
  have hd : DifferentiableAt ℂ L 0 := by
    refine DifferentiableAt.prodMk (differentiableAt_pi.mpr ?_) (differentiableAt_const _)
    intro k
    by_cases hki : k = i <;> simp [hki]
  have hn : v (f x) ≠ 0 := by
    let a : ℂ → ℂ := fun t => (f (L t)).1 j
    let b : ℂ → ℂ := fun t => v (f (L t))
    have ha' : DifferentiableAt ℂ a 0 :=
      differentiableAt_pi.mp ((show DifferentiableAt ℂ f (L 0) by rw [hL]; exact hf.differentiableAt).comp _ hd).fst j
    have hb' : DifferentiableAt ℂ b 0 :=
      (show DifferentiableAt ℂ (v ∘ f) (L 0) by rw [hL]; exact ha.differentiableAt).comp _ hd
    have heq : id =ᶠ[𝓝 (0 : ℂ)] a * b := by
      have hLt : Tendsto L (𝓝 0) (𝓝 x) := by simpa [hL] using hd.continuousAt.tendsto
      filter_upwards [hLt.eventually h'] with t ht'
      simpa only [L, Function.update_self, id_eq, Pi.mul_apply, a, b] using ht'
    have hder := (hasDerivAt_id' (𝕜 := ℂ) 0).unique
      ((ha'.hasDerivAt.mul hb'.hasDerivAt).congr_of_eventuallyEq heq)
    have ha0 : a 0 = 0 := by simp [a, hL, hxy, hj]
    intro hzero
    have hb0 : b 0 = 0 := by simp [b, hL, hzero]
    simp [ha0, hb0] at hder
  refine ⟨i, (v ∘ f)⁻¹, hi, ha.inv hn, inv_ne_zero hn, ?_⟩
  filter_upwards [h', ha.continuousAt.eventually_ne hn] with w hw hw'
  change v (f w) ≠ 0 at hw'
  rw [hw, Pi.inv_apply, Function.comp_apply, mul_inv_cancel_right₀ hw']

end UniformSkoda.Orbifold
