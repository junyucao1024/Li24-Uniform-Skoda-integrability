module

public import UniformSkoda.Orbifold.Branch

/-!
# Lifting changes of coordinates through the power maps

In a nonvanishing coordinate, fix the local root by specifying its
value at the given point. In a vanishing coordinate, divide off the
matching branch and take a root of the remaining holomorphic unit.
The resulting lift through the power maps can still change the phase
of the new parameter.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda.Orbifold

open Reduction

/-- A local holomorphic root through any prescribed nonzero value. -/
theorem analytic_root_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {x : E} (hg : AnalyticAt ℂ g x) {m : ℕ} (hm : 0 < m)
    {w : ℂ} (hw : w ≠ 0) (he : g x = w ^ m) :
    ∃ r : E → ℂ, AnalyticAt ℂ r x ∧ r x = w ∧ ∀ᶠ v in 𝓝 x, r v ^ m = g v := by
  obtain ⟨e, hs, hpow, hi⟩ := exists_power_branch hm hw
  have ht : g x ∈ e.target := by rw [he, ← congrFun hpow w]; exact e.map_source hs
  refine ⟨e.symm ∘ g, hi.comp_of_eq hg he, ?_, ?_⟩
  · rw [Function.comp_apply, he, ← congrFun hpow w, e.left_inv hs]
  · filter_upwards [hg.continuousAt.eventually (e.open_target.eventually_mem ht)] with v hv
    exact (congrFun hpow _).symm.trans (e.right_inv hv)

variable {X : Type*} [TopologicalSpace X] {π : X → ℂ} {s : Set (MonomialChart π)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] {n N : ℕ}
    {a b : Kummer π N} {z : Ambient a.d.c.p a.d.c.q} {w : Ambient b.d.c.p b.d.c.q}

/-- Existence of an analytic lift to a prescribed point above the
ordinary transition, before fixing the phase of the base parameter. -/
theorem exists_power_lift (h : ∀ c ∈ s, AnalyticChart E n c)
    (ha : a.d ∈ s) (hb : b.d ∈ s) (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : a.d.c.map (powerCoordinates a.e z) = b.d.c.map (powerCoordinates b.e w)) :
    ∃ F : Ambient a.d.c.p a.d.c.q → Ambient b.d.c.p b.d.c.q,
      AnalyticAt ℂ F z ∧ F z = w ∧
      ∀ᶠ v in 𝓝 z, v ∈ ball 0 1 ∧ F v ∈ ball 0 1 ∧
        a.d.c.map (powerCoordinates a.e v) = b.d.c.map (powerCoordinates b.e (F v)) := by
  have hx := mapsTo_powerCoordinates_ball (q := a.d.c.q) a.e_pos hz
  have hy := mapsTo_powerCoordinates_ball (q := b.d.c.q) b.e_pos hw
  obtain ⟨f, hf, hxy, hm⟩ := old_change h ha hb hx hy he
  let G := f ∘ powerCoordinates (q := a.d.c.q) a.e
  have hp := analyticAt_powerCoordinates a.e z
  have hG : AnalyticAt ℂ G z := hf.comp hp
  have hroot (j : Option (Fin b.d.c.p)) :
      ∃ r : Ambient a.d.c.p a.d.c.q → ℂ, AnalyticAt ℂ r z ∧ r z = w.1 j ∧
        ∀ᶠ v in 𝓝 z, r v ^ b.e j = (G v).1 j := by
    by_cases hj : w.1 j = 0
    · have hj' : (powerCoordinates b.e w).1 j = 0 := by
        simp [powerCoordinates, hj, zero_pow (b.e_pos j).ne']
      obtain ⟨i, u, hmi, hi, hu, hu0, heq⟩ :=
        change_branches h ha hb hx hy he hf hxy hm hj'
      have hi' : z.1 i = 0 := by
        by_contra hn
        exact pow_ne_zero (a.e i) hn hi
      have hei : a.e i = b.e j := by simp only [Kummer.e, hmi]
      obtain ⟨r, hr, _, hrp⟩ := analytic_root (hu.comp hp) hu0 (b.e_pos j)
      refine ⟨fun v => v.1 i * r v, ((ComplexPoint.analyticAt_proj i z.1).comp_of_eq
        (analyticAt_fst (p := z)) rfl).fun_mul hr, by simp [hi', hj], ?_⟩
      filter_upwards [hrp, hp.continuousAt.eventually heq] with v hv hv'
      change _ = (f (powerCoordinates a.e v)).1 j
      rw [hv', mul_pow, hv, ← hei]
      rfl
    · apply analytic_root_at _ (b.e_pos j) hj
      · exact congrFun (congrArg Prod.fst hxy) j
      · exact (ComplexPoint.analyticAt_proj j _).comp_of_eq
          (analyticAt_fst.comp_of_eq hG rfl) rfl
  choose r hr hr0 hrp using hroot
  let F : Ambient a.d.c.p a.d.c.q → Ambient b.d.c.p b.d.c.q :=
    fun v => (fun j => r j v, (G v).2)
  have hF : AnalyticAt ℂ F z :=
    AnalyticAt.prod (AnalyticAt.pi (f := r) hr) (analyticAt_snd.comp_of_eq hG rfl)
  have ht₂ := congrArg Prod.snd hxy
  have hw' : F z = w := Prod.ext (funext hr0) ht₂
  have ht : Tendsto F (𝓝 z) (𝓝 w) := hw' ▸ hF.continuousAt.tendsto
  refine ⟨F, hF, hw', ?_⟩
  filter_upwards [isOpen_ball.eventually_mem hz, ht.eventually (isOpen_ball.eventually_mem hw),
    hp.continuousAt.eventually hm, eventually_all.mpr hrp] with v hv hv' hmv hvp
  have hGF : powerCoordinates b.e (F v) = G v := Prod.ext (funext hvp) rfl
  exact ⟨hv, hv', hmv.2.2.trans (congrArg b.d.c.map hGF.symm)⟩

end UniformSkoda.Orbifold
