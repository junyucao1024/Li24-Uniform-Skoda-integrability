module

public import UniformSkoda.Toroidal.Labels
public import UniformSkoda.Snc.Family

/-!
# The new base coordinate as a monomial in labelled parameters
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Frames IsManifold
open scoped ContDiff Manifold

/-- The weighted analogue of the central fibre germ of Li's family. -/
@[expose] def WeightedAt {X I : Type*} [TopologicalSpace X] (d : ℕ) [ChartedSpace (Disc d) X]
    (π : X → ℂ) (C : I → Set X) (m : I → ℕ) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (Disc d), e ∈ maximalAtlas 𝓘(ℂ,Disc d) ω X ∧
    x ∈ e.source ∧ e x = 0 ∧ ∃ (J : Finset (Fin d)) (label : J ↪ I) (u : X → ℂ),
    ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, π y = u y * ∏ j : J, e y j ^ m (label j) ∧
        ∀ i, y ∈ C i ↔ ∃ j : J, label j = i ∧ e y j = 0

theorem WeightedAt.simple {X I : Type*} [TopologicalSpace X] {d : ℕ} [ChartedSpace (Disc d) X]
    {π : X → ℂ} {C : I → Set X} {m : I → ℕ} {x : X} (h : WeightedAt d π C m x)
    (hm : ∀ i, m i = 1) :
    Snc.SimpleAt (ContinuousLinearEquiv.refl ℂ (Disc d)) π C x := by
  obtain ⟨e,he,hx,h₀,J,l,u,ha,hn,h⟩ := h
  refine ⟨e,he,hx,J,l,u,fun j => by simp [h₀],ha,hn,?_⟩
  filter_upwards [h] with y hy
  simpa only [hm,pow_one,ContinuousLinearEquiv.refl_apply] using hy

theorem index_finset {J : Type*} {d : ℕ} (a : J ↪ Fin d) :
    ∃ s : Finset (Fin d), ∃ e : J ≃ s, ∀ i, (e i).val = a i := by
  let s := (range a).toFinset
  have hs : (range a) = (s : Set (Fin d)) := (Set.coe_toFinset _).symm
  exact ⟨s,(Equiv.ofInjective a a.injective).trans (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp hs x)),fun _ => rfl⟩

variable {X B : Type*} [MetricSpace X] {r d M : ℕ} {w : Weight r}
  {F : Frames X B w} (A : Atlas F d) (D : Cells w M) [Fintype B]

namespace Atlas

theorem hol_decode (q : F.Space D) {b : B} {s : D.tops} (h : q.val ∈ F.patch D b s) :
    letI := A.charted D
    ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,Disc d × D.Affine s) ω (A.decode D b s) q := by
  let := A.charted D
  let L := A.localAt D q
  have hm := L.mem
  have hl : L.e ∈ maximalAtlas 𝓘(ℂ,Disc d) ω (F.Space D) := A.local_mem D _
  have he := L.e.map_source hm
  have h' : (L.e.symm (L.e q)).val ∈ F.patch D b s := by rwa [L.e.left_inv hm]
  have ht := A.hol_change D (L.e.continuousAt_symm he) (L.source _ (L.e.map_target he)).1
    h' (L.analytic_decode he)
  apply (ht.contDiffAt.contMDiffAt.comp q
    (contMDiffAt_of_mem_maximalAtlas hl hm)).congr_of_eventuallyEq
  filter_upwards [L.e.open_source.mem_nhds hm] with y hy
  simp only [Function.comp_apply,L.e.left_inv hy]

theorem hol_read (q : F.Space D) {b : B} {s : D.tops} (h : q.val ∈ F.patch D b s) :
    letI := A.charted D
    ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,D.Affine s) ω
      (fun p : F.Space D => readChart D b s p.val) q := by
  let := A.charted D
  exact contDiffAt_snd.contMDiffAt.comp q (A.hol_decode D q h)

theorem weighted (q : F.Space D) :
    letI := A.charted D
    WeightedAt d (F.base D) (F.component D) (F.mult D) q := by
  let := A.charted D
  let L := A.localAt D q
  let y := fun p : F.Space D => readChart D L.b L.s p.val
  let J := D.Active L.s (y q)
  let K := {i : L.s.val // ¬y q i = 0}
  let u := fun p => ∏ i : K, y p i.val ^ (D.order L.s i.val).toNat
  have h := (L.source _ L.mem).1
  let l := F.labels D h
  obtain ⟨T,e,he⟩ := index_finset L.P.index
  refine ⟨L.e,A.local_mem D q,L.mem,L.centre,T,e.symm.toEmbedding.trans l,u,?_,?_,?_⟩
  · have ha := A.hol_read D q h
    have hv : ContDiff ℂ ω (fun z : D.Affine L.s =>
        ∏ i : K, z i.val ^ (D.order L.s i.val).toNat) := by fun_prop
    exact hv.contDiffAt.contMDiffAt.comp q ha
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ i.property
  filter_upwards [F.labels_near D h,L.e.open_source.mem_nhds L.mem] with p hp hp'
  have hc (i : J) : L.e p (e i).val = y p i.val := by rw [he]; exact L.coords _ i
  constructor
  · have ht : D.parameter L.s (y p) = F.base D p :=
      congrArg (fun z => z.2.1) (F.plot_read D p.property (L.source _ hp').1)
    rw [← ht,D.parameter_apply,← Fintype.prod_subtype_mul_prod_subtype
      (fun i => y q i = 0),mul_comm]
    apply congrArg (u p * ·)
    refine Fintype.prod_equiv e _ _ fun i => ?_
    simp only [hc,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    rfl
  intro i
  rw [hp i]
  constructor
  · rintro ⟨j,hj,hz⟩
    refine ⟨e j,?_,(hc j).trans hz⟩
    simpa only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using hj
  rintro ⟨j,hj,hz⟩
  refine ⟨e.symm j,hj,?_⟩
  exact (hc (e.symm j)).symm.trans (by rw [e.apply_symm_apply,hz])

end Atlas

end UniformSkoda.Toroidal
