module

public import UniformSkoda.Toroidal.Boundary

/-!
# From a local complete intersection to its holomorphic chart
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

/-- Restrict a pair of inverse germs so that both open sets satisfy the
given local requirements. -/
theorem restrict_germs {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → Z) (g : Z → X) (x : X) (P : X → Prop) (Q : Z → Prop)
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y ∧ ContinuousAt f y ∧ P y)
    (h' : ∀ᶠ z in 𝓝 (f x), f (g z) = z ∧ ContinuousAt g z ∧ Q z) :
    ∃ e : OpenPartialHomeomorph X Z, x ∈ e.source ∧
      (⇑e = f ∧ ∀ y ∈ e.source, P y) ∧ (⇑e.symm = g ∧ ∀ z ∈ e.target, Q z) := by
  obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp h
  obtain ⟨V,hV,hv,hfx⟩ := eventually_nhds_iff.mp h'
  have h₁ : IsOpen (U ∩ f ⁻¹' V) := by
    rw [isOpen_iff_mem_nhds]
    exact fun y hy => inter_mem (ho.mem_nhds hy.1)
      ((hU y hy.1).2.1.preimage_mem_nhds (hv.mem_nhds hy.2))
  have h₂ : IsOpen (V ∩ g ⁻¹' U) := by
    rw [isOpen_iff_mem_nhds]
    exact fun z hz => inter_mem (hv.mem_nhds hz.1)
      ((hV z hz.1).2.1.preimage_mem_nhds (ho.mem_nhds hz.2))
  let e : OpenPartialHomeomorph X Z := {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun y hy => ⟨hy.2,show g (f y) ∈ U by rw [(hU _ hy.1).1]; exact hy.1⟩
    map_target' := fun z hz => ⟨hz.2,show f (g z) ∈ V by rw [(hV _ hz.1).1]; exact hz.1⟩
    left_inv' := fun _ hy => (hU _ hy.1).1
    right_inv' := fun _ hz => (hV _ hz.1).1
    open_source := h₁
    open_target := h₂
    continuousOn_toFun := fun _ hy => (hU _ hy.1).2.1.continuousWithinAt
    continuousOn_invFun := fun _ hz => (hV _ hz.1).2.1.continuousWithinAt }
  exact ⟨e,⟨hx,hfx⟩,⟨rfl,fun _ hy => (hU _ hy.1).2.2⟩,⟨rfl,fun _ hz => (hV _ hz.1).2.2⟩⟩

variable {X B : Type*} [MetricSpace X] {r d M : ℕ} {w : Weight r}
  {F : Frames X B w} (A : Atlas F d) (D : Cells w M) [Fintype B]

namespace Atlas

open Frames

variable {b : B} {s : D.tops} {q : F.Space D}

@[expose] def decode (b : B) (s : D.tops) (z : F.Space D) : Disc d × D.Affine s :=
  (A.chart b z.val.1,readChart D b s z.val)

@[expose] def encode (b : B) (s : D.tops) (z : Disc d × D.Affine s) : Target X B D :=
  F.plot D b s ((A.chart b).symm z.1) z.2

theorem decode_continuous (h : q.val ∈ F.patch D b s) :
    ContinuousAt (A.decode D b s) q :=
  (((A.chart b).continuousAt (A.source b _ h.1)).comp_of_eq
    continuousAt_subtypeVal.fst rfl).prodMk
    ((F.continuousAt_readChart D h).comp continuousAt_subtypeVal)

theorem encode_decode (h : q.val ∈ F.patch D b s) :
    A.encode D b s (A.decode D b s q) = q.val := by
  rw [decode,encode,(A.chart b).left_inv (A.source _ _ h.1),F.plot_read D q.property h]

theorem eq_decode (h : q.val ∈ F.patch D b s) (y : D.Affine s) :
    (A.system D b s y (A.decode D b s q)).1 = 0 := by
  change F.f b ((A.chart b).symm (A.chart b q.val.1)) - D.project s (readChart D b s q.val) = 0
  rw [(A.chart b).left_inv (A.source _ _ h.1),F.local_eq D q.property h,sub_self]

theorem encode_valid {z : Disc d × D.Affine s} (hu : z.1 ∈ (A.chart b).target)
    (hx : F.ρ b ((A.chart b).symm z.1) ≠ 0)
    (he : F.f b ((A.chart b).symm z.1) = D.project s z.2) :
    A.encode D b s z ∈ F.total D ∧ ContinuousAt (A.encode D b s) z ∧
      A.encode D b s z ∈ F.patch D b s ∧
      ∀ p : F.Space D, p.val = A.encode D b s z → A.decode D b s p = z := by
  refine ⟨A.plot_total D hx he,(F.continuousAt_plot D s hx z.2).comp_of_eq
    ((((A.chart b).continuousAt_symm hu).comp continuousAt_fst).prodMk continuousAt_snd)
    rfl,F.plot_mem D s hx _,?_⟩
  intro p hp
  rw [decode,hp,encode,F.read_plot D s hx]
  exact Prod.ext ((A.chart b).right_inv hu) rfl

/-- The implicit chart on the closed graph. -/
structure Local (q : F.Space D) where
  b : B
  s : D.tops
  e : OpenPartialHomeomorph (F.Space D) (Disc d)
  P : A.Param D b s q.val.1 (readChart D b s q.val)
  mem : q ∈ e.source
  forward : ∀ u, e u = P.chart (A.decode D b s u)
  source : ∀ u ∈ e.source, u.val ∈ F.patch D b s ∧
    AnalyticAt ℂ P.chart (A.decode D b s u)
  target : ∀ z ∈ e.target, A.decode D b s (e.symm z) = P.inverse z ∧
    AnalyticAt ℂ P.inverse z

theorem local_of_patch (h : q.val ∈ F.patch D b s) : Nonempty (A.Local D q) := by
  obtain ⟨P⟩ := A.exists_param D h.1 (F.local_eq D q.property h)
  let f := P.chart ∘ A.decode D b s
  let g := A.encode D b s ∘ P.inverse
  let k := fun u => if h : g u ∈ F.total D then (⟨g u,h⟩ : F.Space D) else q
  let R := fun u : F.Space D =>
    u.val ∈ F.patch D b s ∧ AnalyticAt ℂ P.chart (A.decode D b s u)
  let S := fun z => A.decode D b s (k z) = P.inverse z ∧ AnalyticAt ℂ P.inverse z
  have hf : ∀ᶠ u in 𝓝 q, k (f u) = u ∧ ContinuousAt f u ∧ R u := by
    have hd := (A.decode_continuous D h).tendsto
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((F.open_patch D b s).mem_nhds h),hd.eventually P.left,
      hd.eventually P.hol.eventually_analyticAt] with u hu hi ha
    change u.val ∈ F.patch D b s at hu
    have he : g (f u) = u.val :=
      (congrArg (A.encode D b s) (hi (A.eq_decode D hu _))).trans (A.encode_decode D hu)
    refine ⟨?_,ha.continuousAt.comp (A.decode_continuous D hu),hu,ha⟩
    apply Subtype.ext
    simp [k,he,u.property]
  have hg : ∀ᶠ z in 𝓝 0, g z ∈ F.total D ∧ ContinuousAt g z ∧
      A.decode D b s (k z) = P.inverse z ∧ f (k z) = z ∧ AnalyticAt ℂ P.inverse z := by
    have hi := P.invHol.continuousAt.tendsto
    rw [P.fromCentre] at hi
    have hu := (A.chart b).map_source (A.source _ _ h.1)
    filter_upwards [hi.fst_nhds.eventually ((A.chart b).open_target.eventually_mem hu),
      (A.pair_tendsto D h.1 P).fst_nhds.eventually (F.eventually_good h.1),
      A.inverse_eq D P,P.invHol.eventually_analyticAt] with z hz hz' he ha
    obtain ⟨hm,hc,_,hi'⟩ := A.encode_valid D (z := P.inverse z) hz hz' he.1
    have hm' : g z ∈ F.total D := hm
    have he' := hi' (k z) (by unfold k; rw [dite_eq_left hm']; rfl)
    exact ⟨hm',hc.comp ha.continuousAt,he',
      (congrArg P.chart he').trans he.2,ha⟩
  have hk : ∀ᶠ z in 𝓝 (f q), f (k z) = z ∧ ContinuousAt k z ∧ S z := by
    rw [show f q = 0 from P.atCentre]
    filter_upwards [hg.eventually_nhds] with z hz
    obtain ⟨_,hc,h₁,h₂,h₃⟩ := hz.self_of_nhds
    refine ⟨h₂,Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (hc.congr ?_),h₁,h₃⟩
    filter_upwards [hz] with t ht
    simp [k,ht.1]
  obtain ⟨e,hq,⟨he,hs⟩,he',ht⟩ := restrict_germs f k q R S hf hk
  refine ⟨⟨b,s,e,P,hq,fun u => congrFun he u,hs,?_⟩⟩
  intro z hz
  rw [he']
  exact ht z hz

@[expose] def localAt (q : F.Space D) : A.Local D q :=
  Classical.choice (let ⟨_,_,h⟩ := F.cover D q.property
    A.local_of_patch D h)

end Atlas

end UniformSkoda.Toroidal
