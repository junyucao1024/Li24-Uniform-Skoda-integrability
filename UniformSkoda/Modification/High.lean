module

public import UniformSkoda.Modification.Annulus
public import UniformSkoda.Modification.Auxiliary

/-!
# An almost maximum in the prescribed annular patch

Apply Proposition 2.4 by parts on the *reduced* model. We use a fixed
open patch over just one component, avoiding every other component.
The pulled-back function has exactly the same values, so a high point
descends without an additive error.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold
open scoped ContDiff Manifold

namespace Ground

variable {X I : Type*} [MetricSpace X] {n p : ℕ} [ChartedSpace (Disc (n+1)) X]
  {S : Ground (Disc (n+1)) X I (n+1)}

/-- A point on a single reduced branch has a whole neighbourhood
disjoint from the other components, even with the retained labels. -/
theorem Reduced.single_near (hr : S.Reduced) {q : X} (hq : S.π q = 0)
    {j : I} (h : S.Alone q j) :
    ∀ᶠ y in 𝓝 q, ∀ k, y ∈ S.C k → k = j := by
  obtain ⟨e,_,_,J,l,_,h₀,_,_,hg⟩ := hr.simple q hq
  filter_upwards [hg] with y hy k hk
  obtain ⟨i,rfl,_⟩ := (hy.2 k).mp hk
  exact (h _).mp ((hg.self_of_nhds.2 _).mpr ⟨i,rfl,h₀ i⟩)

/-- Every fixed neighbourhood of the chosen point, with an additional
restriction to the central logarithmic annulus, supplies a high value.
The integer M and its divisibility come from the same subdivision. -/
theorem high_at_branch (hs : S.Normal) {x : X} (hx : x ∈ S.fibre 0)
    {i : I} (h : S.Alone x i) (hm : S.m i = p+1)
    {a : ℂ} (ha : a ≠ 0) {f : Option (Fin p) → X → ℂ}
    (hf : ∀ j, ContMDiffAt 𝓘(ℂ,Disc (n+1)) 𝓘(ℂ) ω (f j) x)
    (hz : ∀ j, ∀ᶠ y in 𝓝 x, y ∈ S.C i → f j y = 0)
    (he : ∀ᶠ y in 𝓝 x, S.π y = a * ∏ j, f j y) (hl : Aligned f x)
    [Finite I] {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ M : ℕ, 0 < M ∧ p+1 ∣ M ∧ ∃ H : ℝ, 0 ≤ H ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, S.K.Normalized (S.fibre (τ ^ M)) (τ ^ M) u →
        ∃ y ∈ S.fibre (τ ^ M) ∩ V, ((-H : ℝ) : EReal) ≤ u y ∧
          ∀ j, |logLength (f j y) - logLength (τ ^ M / a) / ((p : ℝ)+1)| ≤ 1 := by
  let := Fintype.ofFinite I
  obtain ⟨R⟩ := S.prepare hs
  obtain ⟨M,D,hd⟩ := S.weight.semistable_cells
  let := R.atlas.charted D
  have := R.atlas.manifold D
  obtain ⟨q,rfl,hq,j,hj⟩ := R.single_lift D hd hx h
  have hr := R.reduced D hd
  have hn := R.annulus D hd h hm ha hf hz he hl
  obtain ⟨W,hw,ho,hW⟩ := eventually_nhds_iff.mp
    (((R.frames.continuous_down D).continuousAt.eventually (eventually_mem_set.mpr hv)).and
      (hn.and (hr.single_near hq hj)))
  obtain ⟨H,hH,hhi⟩ := hr.high ho ⟨q,hq,hW⟩
  refine ⟨M,D.pos,Prepared.degree D hd hm,H,hH,?_⟩
  filter_upwards [hhi,R.pullback D,self_mem_nhdsWithin] with τ hτ hp hn'
  intro u hu
  obtain ⟨z,⟨hz,hz'⟩,hu'⟩ := hτ _ (hp u hu)
  have ht : R.frames.base D z = τ := hz
  refine ⟨R.frames.down D z,⟨(R.frames.commutes D z).trans
    (congrArg (fun v : ℂ => v ^ M) ht),(hw z hz').1⟩,hu',?_⟩
  rw [← ht]
  exact (hw z hz').2.1 (ht.trans_ne hn')

end Ground

end UniformSkoda.Toroidal
