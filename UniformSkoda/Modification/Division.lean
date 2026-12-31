module

public import UniformSkoda.Modification.Family
public import Hironaka.Manifold.BlowUp.Lift

/-!
# Change of a reduced local equation

Use the removable coordinate quotient from Hironaka's blowup library even at
points on the divisor. Cancellation uses density off a single coordinate
hyperplane, independently of any other branches through the point.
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


/-- Coordinate division at a germ of a smooth hypersurface. -/
theorem divide_hol {x : X} (e : OpenPartialHomeomorph X (Disc d))
    (hs : x ∈ e.source)
    (he : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Disc d) ω e x)
    (hi : ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,E) ω e.symm (e x))
    (k : Fin d) (f : X → ℂ) (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f x)
    (hz : ∀ᶠ y in 𝓝 x, e y k = 0 → f y = 0) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (Manifold.coordQuot k (f ∘ e.symm) ∘ e) x ∧
    e x k * Manifold.coordQuot k (f ∘ e.symm) (e x) = f x := by
  have h := (contMDiffAt_iff_contDiffAt.mp
    (hf.comp_of_eq hi (e.left_inv hs))).analyticAt
  have hu := hi.continuousAt
  rw [ContinuousAt, e.left_inv hs] at hu
  obtain ⟨N,hN,ho,hm⟩ := eventually_nhds_iff.mp (h.eventually_analyticAt.and
    ((e.open_target.eventually_mem (e.map_source hs)).and (hu.eventually hz)))
  have h0 : ∀ z ∈ N, z k = 0 → (f ∘ e.symm) z = 0 := by
    intro z hzn hzk
    exact (hN z hzn).2.2 (by rwa [e.right_inv (hN z hzn).2.1])
  constructor
  · exact (Manifold.analyticOnNhd_coordQuot k _ ho (fun z h => (hN z h).1)
      h0 _ hm).contDiffAt.contMDiffAt.comp x he
  · rw [Manifold.mul_coordQuot k _ h0 hm, Function.comp_apply, e.left_inv hs]

theorem cancel_on_chart {x : X} (e : OpenPartialHomeomorph X (Disc d))
    (hs : x ∈ e.source) (k : Fin d) {f g : X → ℂ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hc : ∀ᶠ y in 𝓝 x, e y k * f y = e y k * g y) : f x = g x := by
  by_cases h : e x k = 0
  · let v := fun t : ℂ => Function.update (e x) k t
    have hv : Tendsto v (𝓝[≠] 0) (𝓝 (e x)) := by
      have hv' : Continuous v := continuous_const.update k continuous_id
      have h0 : v 0 = e x := by simp [v, ← h]
      simpa only [h0] using hv'.continuousAt.continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
    have hl : Tendsto (e.symm ∘ v) (𝓝[≠] 0) (𝓝 x) := by
      simpa only [e.left_inv hs] using (e.continuousAt_symm (e.map_source hs)).tendsto.comp hv
    refine tendsto_nhds_unique ((hf.tendsto.comp hl).congr' ?_) (hg.tendsto.comp hl)
    filter_upwards [hl.eventually hc, hv.eventually (e.open_target.eventually_mem
      (e.map_source hs)), self_mem_nhdsWithin] with t ht hvt ht0
    apply mul_left_cancel₀ _ ht
    rw [Function.comp_apply, e.right_inv hvt]
    simpa [v] using (show t ≠ 0 from ht0)
  exact mul_left_cancel₀ h hc.self_of_nhds

namespace Ground.Piece

variable {S : Ground E X I d} (P Q : S.Piece) {x : X}

@[expose] def eqn (i : I) (x : X) : ℂ :=
  Function.extend P.label (fun j => P.e x j) (fun _ => 1) i

theorem eqn_label (j : P.J) (x : X) : P.eqn (P.label j) x = P.e x j :=
  P.label.injective.extend_apply _ _ _

theorem eqn_absent {i : I} (hi : i ∉ range P.label) (x : X) : P.eqn i x = 1 :=
  Function.extend_apply' _ _ i hi

theorem eqn_zero (hx : x ∈ P.U) (i : I) : P.eqn i x = 0 ↔ x ∈ S.C i := by
  rw [P.labels x hx i]
  constructor
  · intro h
    by_cases hi : i ∈ range P.label
    · obtain ⟨j,rfl⟩ := hi
      exact ⟨j,rfl,by rwa [P.eqn_label] at h⟩
    rw [P.eqn_absent hi] at h
    exact one_ne_zero h |>.elim
  · rintro ⟨j,rfl,hj⟩
    rwa [P.eqn_label]

theorem hol_eqn (hx : x ∈ P.U) (i : I) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (P.eqn i) x := by
  by_cases hi : i ∈ range P.label
  · obtain ⟨j,rfl⟩ := hi
    rw [show P.eqn (P.label j) = _ from funext (P.eqn_label j)]
    exact (contDiff_apply ℂ (fun _ : Fin d => ℂ) j.val).contDiffAt.contMDiffAt.comp x
      (P.hol x hx)
  rw [show P.eqn i = _ from funext (P.eqn_absent hi)]
  exact contMDiffAt_const

theorem cancel (hx : x ∈ P.U) (i : I) {f g : X → ℂ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hc : ∀ᶠ y in 𝓝 x, P.eqn i y * f y = P.eqn i y * g y) : f x = g x := by
  by_cases hi : i ∈ range P.label
  · obtain ⟨j,rfl⟩ := hi
    exact cancel_on_chart P.e (P.source hx) j hf hg (by simpa only [P.eqn_label] using hc)
  simpa only [P.eqn_absent hi,one_mul] using hc.self_of_nhds

@[expose] def transition (i : I) (x : X) : ℂ :=
  if h : i ∈ range P.label then
    Manifold.coordQuot (Classical.choose h).val (Q.eqn i ∘ P.e.symm) (P.e x)
  else Q.eqn i x

theorem transition_spec (hx : x ∈ P.U) (hq : x ∈ Q.U) (i : I) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (P.transition Q i) x ∧
    P.eqn i x * P.transition Q i x = Q.eqn i x := by
  by_cases hi : i ∈ range P.label
  · let j := Classical.choose hi
    have hj : P.label j = i := Classical.choose_spec hi
    have he : ∀ y, P.eqn i y = P.e y j := fun y => hj ▸ P.eqn_label j y
    unfold transition
    simp only [dite_eq_left hi,he]
    apply divide_hol P.e (P.source hx) (P.hol _ hx) (P.inverse _ hx) j _ (Q.hol_eqn hq i)
    filter_upwards [P.isOpen.eventually_mem hx, Q.isOpen.eventually_mem hq] with y hp hq'
    rw [← he, P.eqn_zero hp, Q.eqn_zero hq']
    exact id
  unfold transition
  simpa only [dite_eq_right hi,P.eqn_absent hi,one_mul,and_true] using Q.hol_eqn hq i

theorem transition_ne (hx : x ∈ P.U) (hq : x ∈ Q.U) (i : I) : P.transition Q i x ≠ 0 := by
  have h : P.transition Q i x * Q.transition P i x = 1 := by
    apply P.cancel hx i (((P.transition_spec Q hx hq i).1.continuousAt).mul
      (Q.transition_spec P hq hx i).1.continuousAt) continuousAt_const
    filter_upwards [P.isOpen.eventually_mem hx, Q.isOpen.eventually_mem hq] with y hp hq'
    simp only [Pi.mul_apply]
    rw [← mul_assoc, (P.transition_spec Q hp hq' i).2, (Q.transition_spec P hq' hp i).2,
      mul_one]
  exact left_ne_zero_of_mul (by rw [h]; exact one_ne_zero)

theorem transition_refl (hx : x ∈ P.U) (i : I) : P.transition P i x = 1 := by
  apply P.cancel hx i (P.transition_spec P hx hx i).1.continuousAt continuousAt_const
  filter_upwards [P.isOpen.eventually_mem hx] with y hy
  rw [(P.transition_spec P hy hy i).2, mul_one]

end Ground.Piece

end UniformSkoda.Toroidal
