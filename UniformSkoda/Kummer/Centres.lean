module

public import UniformSkoda.Kummer.Space
import UniformSkoda.Coordinates

/-!
# Centred power charts at every point of the separated fibre

In one fixed old chart all `N` possible phases are retained. The union of
the images of a closed half-polydisc in these charts is closed and already
covers the graph over a neighbourhood of the chosen centre. Hence it covers
the entire fibre above the centre. A power map has just one preimage of the
origin, so each such point is itself a chart centre.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X] {π : X → ℂ}

theorem powerCoordinates_eq_zero_iff {p q : ℕ} {e : Option (Fin p) → ℕ}
    (he : ∀ i, 0 < e i) {z : Ambient p q} : powerCoordinates e z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, powerCoordinates_zero he]⟩
  refine Prod.ext (funext fun i => ?_) ((show (powerCoordinates e z).2 = 0 from
    congrArg Prod.snd h))
  have hi : z.1 i ^ e i = 0 := congrFun (congrArg Prod.fst h) i
  by_contra hne
  exact pow_ne_zero (e i) hne hi

namespace Ramification

variable (R : Ramification π)

/-- All choices of the constant in the reduced product equation over
a given old chart. -/
abbrev Phases (d : MonomialChart π) := {b : ℂ // b ^ R.N = d.c.a}

theorem finite_phases (d : MonomialChart π) : Finite (R.Phases d) :=
  (finite_pow_preimage R.pos d.c.a).to_subtype

/-- Local power chart with the prescribed phase. -/
@[expose] def phase {d : MonomialChart π} (hd : d ∈ R.atlas) (b : R.Phases d) :
    Kummer π R.N where
  d := d
  pos := R.pos
  dvd := R.dvd _ hd
  b := b.val
  pow_eq := b.property

private theorem small_cover {d : MonomialChart π} (hd : d ∈ R.atlas) :
    ∃ W : Set (X × ℂ), IsOpen W ∧ (d.c.map 0, (0 : ℂ)) ∈ W ∧
      ∀ y ∈ puncturedChange π R.N, y ∈ W →
        ∃ b : R.Phases d, y ∈ (R.phase hd b).pair '' closedBall 0 (1/2) := by
  let e := fun i => R.N / d.m i
  have he : ∀ i, 0 < e i := fun i =>
    Nat.div_pos (Nat.le_of_dvd R.pos (R.dvd d hd i)) (d.positive i)
  have hsub : ball (0 : Ambient d.c.p d.c.q) (1/2) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  let U := powerCoordinates e '' ball (0 : Ambient d.c.p d.c.q) (1/2)
  have hu : IsOpen U := isOpenMap_powerCoordinates he _ isOpen_ball
  have hu' : U ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mapsTo_powerCoordinates_ball he (hsub hz)
  have hzero : (0 : Ambient d.c.p d.c.q) ∈ U :=
    ⟨0, mem_ball_self (by norm_num), powerCoordinates_zero he⟩
  refine ⟨Prod.fst ⁻¹' (d.c.map '' U), (d.c.opens _ hu hu').preimage continuous_fst,
    mem_image_of_mem _ hzero, ?_⟩
  intro y hy hy'
  obtain ⟨_, ⟨z, hz, rfl⟩, heq⟩ := hy'
  have he' : d.c.map (powerCoordinates e z) = y.1 := heq
  have hm : y.2 ^ R.N = d.c.a * (∏ i, z.1 i) ^ R.N := by
    rw [← hy.2, ← he', d.equation _ (mapsTo_powerCoordinates_ball he (hsub hz))]
    simp only [powerCoordinates, ← pow_mul, e, Nat.div_mul_cancel (R.dvd d hd _),
      Finset.prod_pow]
  have hne : (∏ i, z.1 i) ≠ 0 := by
    intro h
    rw [h, zero_pow R.pos.ne', mul_zero] at hm
    exact pow_ne_zero _ hy.1 hm
  have hb : (y.2 / ∏ i, z.1 i) ^ R.N = d.c.a := by
    rw [div_pow, hm, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
  exact ⟨⟨_, hb⟩, z, ball_subset_closedBall hz, Prod.ext he' (div_mul_cancel₀ _ hne)⟩

variable [T2Space X]

/-- Every point over the centre of an old chart is the origin in one of
the finitely many lifted charts. -/
theorem centre_over {d : MonomialChart π} (hd : d ∈ R.atlas) (x : R.Space)
    (hx : R.down x = d.c.map 0) (ht : R.base x = 0) :
    ∃ b : R.Phases d, Branches.lift (R.cover_mem (k := R.phase hd b) hd) 0 = x := by
  let D : Set (Ambient d.c.p d.c.q) := closedBall 0 (1/2)
  have hD : D ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  let K := fun b : R.Phases d =>
    Branches.chartGraph R.covers (R.phase hd b).cover '' D
  have hk : ∀ b, IsCompact (K b) := fun b =>
    (isCompact_closedBall (0 : Ambient d.c.p d.c.q) (1/2)).image_of_continuousOn
      ((Branches.continuousOn_chartGraph (R.cover_mem (k := R.phase hd b) hd)).mono hD)
  have := R.finite_phases d
  obtain ⟨W, hw, hw', hW⟩ := R.small_cover hd
  have hp : Branches.proj R.covers x = (d.c.map 0, (0 : ℂ)) := Prod.ext hx ht
  have hmem : x.val ∈ ⋃ b, K b := by
    refine Branches.graph_closed_near (isCompact_iUnion hk).isClosed hw (hp.symm ▸ hw') ?_
    intro y hy hy'
    obtain ⟨b, hb⟩ := hW y hy hy'
    exact mem_iUnion.mpr ⟨b, Branches.graph_mem_image
      (R.cover_mem (k := R.phase hd b) hd) hD hy hb⟩
  obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
  obtain ⟨z, hz, rfl'⟩ := Branches.mem_image_lift (R.cover_mem (k := R.phase hd b) hd) hD hb
  have hproj := Branches.proj_lift (R.cover_mem (k := R.phase hd b) hd) (hD hz)
  rw [rfl', hp] at hproj
  have he : d.c.map (powerCoordinates (R.phase hd b).e z) = d.c.map 0 :=
    (congrArg Prod.fst hproj).symm
  have h0 := (powerCoordinates_eq_zero_iff (R.phase hd b).e_pos).mp
    (d.inj (mapsTo_powerCoordinates_ball (R.phase hd b).e_pos (hD hz))
      (mem_ball_self zero_lt_one) he)
  exact ⟨b, by rwa [h0] at rfl'⟩

end Ramification
end UniformSkoda
