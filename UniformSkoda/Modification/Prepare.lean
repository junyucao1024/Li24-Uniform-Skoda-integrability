module

public import UniformSkoda.Modification.Cutoff

/-!
# A finite system of equations and projective rows over the whole central fibre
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


namespace Ground

variable (S : Ground E X I d)

/-- Neither the size of a coordinate neighbourhood nor the number of
components in it has to be uniform. -/
structure Prepared where
  size : ℕ
  P : Fin size → S.Piece
  bump : ∀ b, Cutoff E (P b).U
  cover : ∀ x ∈ S.fibre 0, ∃ b, (bump b).ρ x ≠ 0

theorem prepare (hs : S.Normal) : Nonempty S.Prepared := by
  let T := Σ P : S.Piece, Cutoff E P.U
  let U := fun t : T => {x | t.2.ρ x ≠ 0}
  have ho : ∀ t, IsOpen (U t) := fun t => isOpen_ne_fun t.2.continuous continuous_const
  have hcov : S.fibre 0 ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨P,hp⟩ := hs x hx
    obtain ⟨b,hb⟩ := Cutoff.exists_one P.e P.isOpen P.source P.hol hp
    exact mem_iUnion.mpr ⟨⟨P,b⟩,show b.ρ x ≠ 0 by rw [hb]; exact one_ne_zero⟩
  obtain ⟨s,hs⟩ := S.compact.elim_finite_subcover U ho hcov
  let a := (Fintype.equivFin s).symm
  refine ⟨⟨_,fun i => (a i).val.1,fun i => (a i).val.2,?_⟩⟩
  intro x hx
  obtain ⟨t,ht,hm⟩ := mem_iUnion₂.mp (hs hx)
  obtain ⟨i,hi⟩ := a.surjective ⟨t,ht⟩
  exact ⟨i, by rw [hi]; exact hm⟩

namespace Prepared

variable {S} (R : S.Prepared) [Fintype I]

@[expose] def frames : Frames X (Fin R.size) S.weight where
  π := S.π
  continuous := S.continuous
  f b := (R.P b).tuple
  ρ b := (R.bump b).ρ
  unit b c := (R.P b).ratio (R.P c)
  cutoff b := (R.bump b).continuous
  regular b _ hb := ((R.P b).tuple_hol ((R.bump b).active hb)).continuousAt
  equation b _ hb := (R.P b).product ((R.bump b).active hb)
  change b c _ hb hc := (R.P b).input_change (R.P c)
    ((R.bump b).active hb) ((R.bump c).active hc)
  unit_ne b c _ hb hc := (R.P b).ratio_ne (R.P c)
    ((R.bump b).active hb) ((R.bump c).active hc)
  refl b _ hb := (R.P b).ratio_refl ((R.bump b).active hb)
  transition b c a x hb := by
    by_cases hc : x ∈ (R.P c).U
    · have hp := (R.bump b).active hb
      exact (R.bump c).continuous.continuousAt.mul
        ((continuousAt_charVal ((R.P b).ratio_ne (R.P c) hp hc) a).comp
          ((R.P b).ratio_hol (R.P c) hp hc).continuousAt)
    apply continuousAt_const (y := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [(R.bump c).off x hc] with y hy
    simp only [hy,zero_mul]

theorem active {b : Fin R.size} {x : X} (h : R.frames.ρ b x ≠ 0) : x ∈ (R.P b).U :=
  (R.bump b).active h

theorem f_unit {b : Fin R.size} {x : X} (h : R.frames.ρ b x ≠ 0) :
    R.frames.f b x 0 ≠ 0 := (R.P b).nz x (R.active h)

theorem f_zero {b : Fin R.size} {x : X} (h : R.frames.ρ b x ≠ 0) (i : I) :
    R.frames.f b x (inc i) = 0 ↔ x ∈ S.C i := by
  change (R.P b).tuple x (inc i) = 0 ↔ _
  rw [Piece.tuple_inc]
  exact (R.P b).eqn_zero (R.active h) i

@[expose] def atlas : Atlas R.frames d where
  chart b := (R.P b).e
  source b _ hb := (R.P b).source (R.active hb)
  change b c _ hb hc := (R.P b).analytic_read (R.active hb) ((R.P c).hol _ (R.active hc))
  normal b _ hb := (R.P b).transverse (R.active hb)
  analytic b c _ hb hc := (R.P b).analytic_read (R.active hb)
    ((R.P b).ratio_hol (R.P c) (R.active hb) (R.active hc))
  smooth b c x hb a := by
    have hp := R.active hb
    have hi := (R.P b).inverse _ hp
    have he := (R.P b).e.left_inv ((R.P b).source hp)
    by_cases hc : x ∈ (R.P c).U
    · have hg := (R.P b).analytic_read hp ((R.P b).ratio_hol (R.P c) hp hc)
      have ha := (analytic_charVal ((R.P b).ratio_ne (R.P c) hp hc) a).comp_of_eq hg
        (by rw [Function.comp_apply,he])
      exact ((R.bump c).smooth _ _ hi).mul (ha.contDiffAt.restrict_scalars ℝ)
    have ht := hi.continuousAt.tendsto
    rw [he] at ht
    apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [((R.bump c).off x hc).comp_tendsto ht] with z hz
    change (R.bump c).ρ ((R.P b).e.symm z) * _ = 0
    rw [show (R.bump c).ρ ((R.P b).e.symm z) = 0 from hz,zero_mul]

@[expose] def link : Link R.atlas S.K where
  origin b := (R.P b).V
  mem b := (R.P b).frame
  active b _ hb := (R.P b).maps (R.active hb)
  forward b _ hb := (R.P b).hol _ (R.active hb)
  inverse b _ hb := (R.P b).inverse _ (R.active hb)

end Prepared
end Ground

end UniformSkoda.Toroidal
