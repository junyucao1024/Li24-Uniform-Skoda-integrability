module

public import UniformSkoda.Modification.Marked
public import UniformSkoda.Modification.High
public import UniformSkoda.Transport

/-!
# The barycentric high point of Lemma 2.6

Choose the centre using the original polydisc. Blow up precisely its
crossing, retain the exceptional multiplicity when forming the next
family, and use the high point on the reduced finite cover. This works
also for a polydisc with just one component.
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
  {I : Type*} {n : ℕ}

  {S : Snc.Family E X I (n+1)} {G : S.AmbientMetric}

open Metric

open Ground

namespace Window

variable (A : Window S)

theorem centre_mem : A.P.map 0 ∈ A.frameOn.domain :=
  mem_image_of_mem _ (mem_ball_self one_pos)

theorem hol_z (j : Option (Fin A.P.p)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (A.z j) (A.P.map 0) := by
  have h : ContDiff ℂ ω (fun y : Ambient A.P.p A.P.q => y.1 j) := by fun_prop
  exact h.contDiffAt.contMDiffAt.comp _ (A.inverse A.centre_mem)

theorem equation {x : X} (hx : x ∈ A.frameOn.domain) :
    S.π x = A.P.a * ∏ j, A.z j x := by
  obtain ⟨hz,ht⟩ := A.parameter hx
  exact (congrArg S.π (A.P.map.right_inv ht).symm).trans
    (A.P.equation _ (ball_subset_closedBall hz))

theorem vanish {x : X} (hx : x ∈ A.frameOn.domain) {j : Option (Fin A.P.p)}
    (hc : x ∈ S.component (A.P.label j)) : A.z j x = 0 := by
  obtain ⟨hz,ht⟩ := A.parameter hx
  rw [← A.P.map.right_inv ht,A.P.branches _ (ball_subset_closedBall hz)] at hc
  obtain ⟨k,hk,hk'⟩ := hc
  exact A.P.label.injective hk ▸ hk'

theorem neighbourhood :
    ∀ᶠ x in 𝓝 (A.P.map 0), x ∈ A.frameOn.domain ∧ ‖(A.P.map.symm x).2‖ ≤ 1/4 := by
  have h := ((A.inverse A.centre_mem).continuousAt.snd.norm).eventually_lt
    (continuousAt_const (y := (1:ℝ)/4)) (by
      rw [A.P.map.left_inv (A.P.source (mem_closedBall_self zero_le_one))]
      norm_num)
  exact (A.frameOn.isOpen.eventually_mem A.centre_mem).and (h.mono fun _ hy => hy.le)

section
variable [Fintype I]

@[expose] def focus : Crossing (Fintype.card I) where
  labels := A.P.labels.map ⟨inc,inc_inj⟩
  ne := A.P.labels_nonempty.map
  unit := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    exact inc_ne i hi

theorem count : A.focus.labels.card = A.P.p + 1 := by simp [focus,Snc.Family.Polydisc.labels]

theorem belongs (i : I) : A.P.map 0 ∈ S.component i ↔ inc i ∈ A.focus.labels := by
  rw [← A.P.mem_labels_iff]
  exact (Finset.mem_map' (f := (⟨inc,inc_inj⟩ : I ↪ Idx (Fintype.card I)))).symm

theorem selected (j) : inc (A.P.label j) ∈ A.focus.labels :=
  (A.belongs _).mp ((A.P.mem_labels_iff _).mp
    (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))

theorem multiplicity (hg : G.HasPotentials) :
    ∀ k ∈ A.focus.labels, (initial S G hg).weight.m k = 1 := by
  intro k hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
  exact (initial S G hg).multiplicity i

end

/-- The simultaneous bounds include the dependent coordinate. The
transverse coordinates are read in the original polydisc. -/
@[expose] def Near (t : ℂ) (x : X) : Prop :=
  x ∈ S.fibre t ∧ x ∈ A.frameOn.domain ∧ ‖(A.P.map.symm x).2‖ ≤ 1/4 ∧
    ∀ j, |logLength (A.z j x) - logLength (t / A.P.a) / ((A.P.p : ℝ)+1)| ≤ 1

theorem high_on_cover (hg : G.HasPotentials) :
    ∃ M : ℕ, 0 < M ∧ A.P.p+1 ∣ M ∧ ∃ H : ℝ, 0 ≤ H ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized (τ ^ M) u →
        ∃ x, A.Near (τ ^ M) x ∧ ((-H : ℝ) : EReal) ≤ u x := by
  have := S.finite_labels
  let := Fintype.ofFinite I
  let T := initial S G hg
  obtain ⟨R,b,hb,hz⟩ := A.marked hg
  let D := A.focus.blowup T.weight
  let := R.atlas.charted D
  obtain ⟨x,i,hx,hi,hm,hv,r,hr⟩ := R.exceptional A.focus (A.multiplicity hg) hb A.belongs
  let F := R.frames.down D
  have hc : Continuous F := R.frames.continuous_down D
  have hx' : F x = A.P.map 0 := hx
  have hN : ∀ᶠ y in 𝓝 x, F y ∈ A.frameOn.domain ∧ ‖(A.P.map.symm (F y)).2‖ ≤ 1/4 :=
    hc.continuousAt.eventually (hx'.symm ▸ A.neighbourhood)
  let f := fun j => A.z j ∘ F
  have hf (j) : ContMDiffAt 𝓘(ℂ,Disc (n+1)) 𝓘(ℂ) ω (f j) x :=
    (A.hol_z j).comp_of_eq (R.link.hol_down D x) hx'
  have h₀ (j) : ∀ᶠ y in 𝓝 x, y ∈ (R.lift D).C i → f j y = 0 := by
    filter_upwards [hN] with y hy h
    exact A.vanish hy.1 (hv y h _ (A.selected j))
  have ht (y) : (R.lift D).π y = S.π (F y) :=
    (pow_one _).symm.trans (R.frames.commutes D y).symm
  have he : ∀ᶠ y in 𝓝 x, (R.lift D).π y = A.P.a * ∏ j, f j y :=
    hN.mono fun y hy => (ht y).trans (A.equation hy.1)
  have hl : Aligned f x := by
    refine ⟨r,fun j => ?_⟩
    obtain ⟨u,hu,hu',he'⟩ := hr _ (A.selected j)
    exact ⟨u,hu,hu',he'.mono fun y hy => (hz j _).symm.trans hy⟩
  have h0 : x ∈ (R.lift D).fibre 0 := (ht x).trans ((congrArg S.π hx').trans A.P.centre)
  obtain ⟨M,hM,hd,H,hH,hhi⟩ := high_at_branch (R.normal D) h0 hi (hm.trans A.count)
    A.P.a_ne hf h₀ he hl hN
  refine ⟨M,hM,hd,H,hH,?_⟩
  filter_upwards [hhi,(tendsto_pow_punctured hM).eventually (R.pullback D)] with τ hτ hp
  intro u hu
  simp only [pow_one] at hp
  obtain ⟨y,⟨hy,h₁,h₂⟩,hu',hlog⟩ := hτ _ (hp u (initial_normalized hg hu))
  exact ⟨F y,⟨(ht y).symm.trans hy,h₁,h₂,hlog⟩,hu'⟩

/-- Every sufficiently small nonzero original parameter is covered. -/
theorem high_by_modification (hg : G.HasPotentials) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ x, A.Near t x ∧ ((-H : ℝ) : EReal) ≤ u x := by
  obtain ⟨M,hM,_,H,hH,he⟩ := A.high_on_cover hg
  obtain ⟨δ,hδ,hd⟩ := small_pow_roots hM he
  refine ⟨H,hH,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)] with t ht ht'
  obtain ⟨τ,rfl,hτ⟩ := hd t (norm_pos_iff.mpr ht) (mem_ball_zero_iff.mp ht')
  exact hτ

/-- With no independent logarithmic coordinate, Proposition 2.4
applies to the original regular stratum. -/
theorem high_depth_zero (hp : A.P.p = 0) (hg : G.HasPotentials) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ x, A.Near t x ∧ ((-H : ℝ) : EReal) ≤ u x := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨W,hW,ho,hw⟩ := _root_.eventually_nhds_iff.mp A.neighbourhood
  obtain ⟨H,hH,he⟩ := hg.high_in_open_refined ho ⟨A.P.map 0,A.P.centre,hw⟩
  refine ⟨H,hH,?_⟩
  filter_upwards [he] with t ht
  intro u hu
  obtain ⟨x,⟨hx,hx'⟩,hhigh⟩ := ht u hu
  obtain ⟨h₀,h₁⟩ := hW x hx'
  refine ⟨x,⟨hx,h₀,h₁,fun j => ?_⟩,hhigh⟩
  have : Subsingleton (Option (Fin A.P.p)) := by rw [hp]; infer_instance
  have hg' : ∏ k, A.z k x = A.z j x :=
    Fintype.prod_eq_single j (fun k hk => (hk (Subsingleton.elim _ _)).elim)
  have ht' : t = A.P.a * A.z j x :=
    (show S.π x = t from hx).symm.trans ((A.equation h₀).trans (congrArg (A.P.a * ·) hg'))
  rw [ht',mul_div_cancel_left₀ _ A.P.a_ne]
  simp [hp]

/-- Li's two cases for the high point near the barycentre. -/
theorem high (hg : G.HasPotentials) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ x, A.Near t x ∧ ((-H : ℝ) : EReal) ≤ u x := by
  by_cases hp : A.P.p = 0
  · exact A.high_depth_zero hp hg
  exact A.high_by_modification hg

end Window

end UniformSkoda.Toroidal
