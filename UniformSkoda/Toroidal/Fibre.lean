module

public import UniformSkoda.Toroidal.Limit

/-!
# The modification is an isomorphism away from the central fibre
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

variable {r M : ℕ} {w : Weight r}

theorem continuousAt_charVal {z : Tuple r} (hz : ∀ i, z i ≠ 0) (a : Word r) :
    ContinuousAt (fun u : Tuple r => charVal u a) z := by
  unfold charVal
  suffices h : ∀ t : Finset (Idx r), ContinuousAt
      (fun u : Tuple r => ∏ i ∈ t, u i ^ a (axis i)) z from h _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((continuous_apply i).continuousAt.zpow₀ _ (Or.inl (hz i))).mul ih

theorem continuous_input (τ : ℂ) : Continuous (fun f : Tuple r => input f τ) := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simp [h,continuous_const]
  simp only [input_of_ne _ _ h]
  exact continuous_apply _

namespace Cells

variable (D : Cells w M)

theorem continuousAt_torus (s : D.tops) {z : Tuple r} (hz : ∀ i, z i ≠ 0) :
    ContinuousAt (D.torus s) z :=
  continuousAt_pi.mpr fun i => continuousAt_charVal hz (D.dual s i)

theorem nonempty : D.tops.Nonempty :=
  let ⟨t,_⟩ := D.cover 0 le_rfl
  ⟨t.val,t.property⟩

end Cells

variable {X B : Type*} [MetricSpace X]

namespace Frames

variable (F : Frames X B w) (D : Cells w M) [Fintype B]

theorem embed_mem {x : X} {τ : ℂ} (hx : x ∈ F.domain) (ht : τ ≠ 0)
    (he : F.π x = τ ^ M) : F.embed D x τ ∈ F.total D :=
  ⟨hx,subset_closure ⟨hx,ht,he,rfl⟩⟩

theorem of_nonzero {p : Target X B D} (hp : p ∈ F.total D) (ht : p.2.1 ≠ 0) :
    p ∈ F.locus D := by
  obtain ⟨b,s,h⟩ := F.cover D hp
  let y := readChart D b s p
  have e := F.plot_read D hp h
  have hy : D.parameter s y = p.2.1 := congrArg (fun q => q.2.1) e
  have hz := (D.parameter_ne_iff s y).mp (hy.trans_ne ht)
  refine ⟨hp.1,ht,F.baseChange D hp,?_⟩
  have hi : D.torus s (input (F.f b p.1) p.2.1) = y := by
    rw [F.local_eq D hp h,← hy]
    exact D.torus_input s hz
  exact e.symm.trans ((congrArg (F.plot D b s p.1) hi.symm).trans
    (F.plot_torus D s h.1 ht (F.baseChange D hp)))

theorem embed_down {q : F.Space D} (ht : F.base D q ≠ 0) :
    F.embed D (F.down D q) (F.base D q) = q.val :=
  (F.of_nonzero D q.property ht).2.2.2.symm

theorem continuousOn_embed {τ : ℂ} (ht : τ ≠ 0)
    (hd : F.π ⁻¹' {τ ^ M} ⊆ F.domain) :
    ContinuousOn (fun x => F.embed D x τ) (F.π ⁻¹' {τ ^ M}) := by
  intro x he
  change F.π x = τ ^ M at he
  obtain ⟨b,hb⟩ := hd he
  let s : D.tops := ⟨D.nonempty.choose,D.nonempty.choose_spec⟩
  let u := fun y => D.torus s (input (F.f b y) τ)
  have hf := w.ne_of_prod (show w.prod (F.f b x) ≠ 0 by
    rw [F.equation _ _ hb,he];exact pow_ne_zero M ht)
  have hu : ContinuousAt u x := (D.continuousAt_torus s (input_ne hf ht)).comp_of_eq
    ((continuous_input τ).continuousAt.comp (F.regular b _ hb)) rfl
  have hc : ContinuousAt (fun y => F.plot D b s y (u y)) x :=
    (F.continuousAt_plot D s hb _).comp_of_eq (continuousAt_id.prodMk hu) rfl
  apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (F.eventually_good hb)] with y hy hy'
  exact (F.plot_torus D s hy' ht hy).symm

/-- On each sufficiently small punctured fibre the projection is a
homeomorphism, with its inverse given by Laurent monomials. -/
@[expose] def fibreIso {τ : ℂ} (ht : τ ≠ 0)
    (hd : F.π ⁻¹' {τ ^ M} ⊆ F.domain) :
    (F.base D ⁻¹' {τ}) ≃ₜ (F.π ⁻¹' {τ ^ M}) where
  toFun q := ⟨F.down D q.val, (F.commutes D q.val).trans
    (congrArg (fun z : ℂ => z ^ M) (show F.base D q.val = τ from q.property))⟩
  invFun x := ⟨⟨F.embed D x.val τ,F.embed_mem D (hd x.property) ht x.property⟩,rfl⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    change F.embed D (F.down D q.val) τ = q.val.val
    have h : F.base D q.val = τ := q.property
    exact (congrArg (F.embed D (F.down D q.val)) h.symm).trans (F.embed_down D (h.trans_ne ht))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk (F.continuousOn_embed D ht hd).domRestrict _ ) _

theorem connected {τ : ℂ} (ht : τ ≠ 0) (hd : F.π ⁻¹' {τ ^ M} ⊆ F.domain)
    (hc : IsPreconnected (F.π ⁻¹' {τ ^ M})) : IsPreconnected (F.base D ⁻¹' {τ}) := by
  have := isPreconnected_iff_preconnectedSpace.mp hc
  apply isPreconnected_iff_preconnectedSpace.mpr
  rw [preconnectedSpace_iff_univ,← (F.fibreIso D ht hd).symm.surjective.range_eq]
  exact isPreconnected_range (F.fibreIso D ht hd).symm.continuous

end Frames

end UniformSkoda.Toroidal
