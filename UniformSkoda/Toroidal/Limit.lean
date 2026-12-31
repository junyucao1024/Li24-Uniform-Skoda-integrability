module

public import UniformSkoda.Toroidal.Graph

/-!
# The finite affine cover and properness of the modification
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open MatrixBox Metric

variable {X B : Type*} [MetricSpace X] {r M : ℕ} {w : Weight r}

namespace Frames

variable (F : Frames X B w) (D : Cells w M) [Fintype B]

variable {b : B} {p : Target X B D}

/-- One may choose the old row of equations first. -/
theorem cover_row (hp : p ∈ F.total D) (hx : F.ρ b p.1 ≠ 0) :
    ∃ s : D.tops, p ∈ F.patch D b s := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hp.2
  let C := ‖F.f b p.1‖ + 1
  have h₀ : ∀ᶠ n in atTop, ‖F.f b (u n).1‖ < C :=
    ((F.regular b _ hx).tendsto.comp hl.fst_nhds).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  let lift (s : D.tops) (n : ℕ) := D.torus s (input (F.f b (u n).1) (u n).2.1)
  have hg : ∀ᶠ n in atTop, F.ρ b (u n).1 ≠ 0 :=
    hl.fst_nhds.eventually (F.eventually_good hx)
  have ht : ∀ᶠ n in atTop, ∃ s : D.tops, ∀ i, ‖lift s n i‖ ≤ D.bound s C i := by
    filter_upwards [h₀,hg] with n hn hn'
    exact D.bounded_lift (hu n).2.1 ((F.equation b _ hn').trans (hu n).2.2.1)
      (fun i => (norm_le_pi_norm _ i).trans hn.le)
  obtain ⟨s,hs⟩ := frequently_exists.mp ht.frequently
  have hc : IsCompact {y : D.Affine s | ∀ i, y i ∈ closedBall 0 (D.bound s C i)} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  obtain ⟨y,_,φ,hφ,hy⟩ := hc.tendsto_subseq' (x := lift s)
    (hs.mono fun n hn i => mem_closedBall_zero_iff.mpr (hn i))
  have hu' := hl.comp hφ.tendsto_atTop
  have h' : F.plot D b s p.1 y = p := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((F.continuousAt_plot D s hx y).tendsto.comp (hu'.fst_nhds.prodMk_nhds hy)) hu' ?_
    filter_upwards [hφ.tendsto_atTop.eventually hg] with n hn
    exact F.plot_of_locus D s (hu (φ n)) hn
  exact ⟨s,h' ▸ F.plot_mem D s hx y⟩

theorem cover (hp : p ∈ F.total D) :
    ∃ b, ∃ s : D.tops, p ∈ F.patch D b s := by
  obtain ⟨b,hb⟩ := hp.1
  exact ⟨b,F.cover_row D hp hb⟩

theorem bounded (hp : p ∈ F.total D) : p.2.2 ∈ closedBall 0 1 := by
  have h : IsClosed {q : Target X B D | q.2.2 ∈ closedBall 0 1} :=
    isClosed_closedBall.preimage (continuous_snd.comp continuous_snd)
  refine closure_minimal (s := F.locus D) ?_ h hp.2
  intro q hq
  change q.2.2 ∈ closedBall 0 1
  rw [hq.2.2.2]
  exact MatrixBox.bounded _

@[expose] def down (q : F.Space D) : X := q.val.1
@[expose] def base (q : F.Space D) : ℂ := q.val.2.1

@[fun_prop] theorem continuous_down : Continuous (F.down D) := by unfold down; fun_prop

@[fun_prop] theorem continuous_base : Continuous (F.base D) := by unfold base; fun_prop

theorem commutes (q : F.Space D) : F.π (F.down D q) = F.base D q ^ M :=
  F.baseChange D q.property

theorem proper {δ : ℝ} (hδ : δ ≤ 1) (hc : IsCompact (F.π ⁻¹' closedBall 0 δ))
    (hd : F.π ⁻¹' closedBall 0 δ ⊆ F.domain) :
    IsCompact (F.base D ⁻¹' closedBall 0 δ) := by
  have h : IsCompact ((F.π ⁻¹' closedBall 0 δ) ×ˢ closedBall (0 : ℂ) δ ×ˢ
      closedBall (0 : MatrixBox (Index B D)) 1) :=
    hc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert h.inter_right (isClosed_closure (s := F.locus D)) using 1
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨⟨?_,hq,F.bounded D q.property⟩,q.property.2⟩
    have ht : ‖q.val.2.1‖ ≤ δ := mem_closedBall_zero_iff.mp hq
    rw [mem_preimage,mem_closedBall_zero_iff,F.baseChange D q.property,norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (ht.trans hδ) D.pos.ne').trans ht
  rintro ⟨⟨hx,ht,_⟩,hp⟩
  exact ⟨⟨p,hd hx,hp⟩,ht,rfl⟩

end Frames

end UniformSkoda.Toroidal
