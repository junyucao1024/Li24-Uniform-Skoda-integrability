module

public import UniformSkoda.Kummer.Centres

/-!
# A reduced product atlas on the base change

Each lifted power chart is open, preserves the pattern of simultaneous
zeros and has product equation with all exponents one. Thus the branch
space has the precise geometric properties used in the analytic estimate.
We make no smoothness assertion at a quotient singularity of that space.
-/

public section
noncomputable section

open Set Filter Metric Topology

namespace UniformSkoda.Ramification

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
  {π : X → ℂ} (R : Ramification π)

/-- The lifted chart with the pullback of the old local potential. -/
@[expose] def chart (k : Kummer π R.N) (hk : k.d ∈ R.atlas) : Chart R.Space where
  p := k.d.c.p
  q := k.d.c.q
  a := k.b
  a_ne := k.b_ne
  map := Branches.lift (R.cover_mem (k := k) hk)
  continuous := Branches.continuousOn_lift (R.cover_mem (k := k) hk)
  opens := Branches.opens_lift (R.cover_mem (k := k) hk)
  pot := k.d.c.pot ∘ powerCoordinates k.e
  pot_cont := k.d.c.pot_cont.comp (continuous_powerCoordinates k.e).continuousOn
    (mapsTo_powerCoordinates_closedBall k.e_pos)

theorem down_chart (k : Kummer π R.N) (hk : k.d ∈ R.atlas)
    {z : Ambient k.d.c.p k.d.c.q} (hz : z ∈ ball 0 1) :
    R.down ((R.chart k hk).map z) = k.d.c.map (powerCoordinates k.e z) :=
  congrArg Prod.fst (Branches.proj_lift (R.cover_mem (k := k) hk) hz)

theorem base_chart (k : Kummer π R.N) (hk : k.d ∈ R.atlas)
    {z : Ambient k.d.c.p k.d.c.q} (hz : z ∈ ball 0 1) :
    R.base ((R.chart k hk).map z) = k.b * ∏ i, z.1 i :=
  congrArg Prod.snd (Branches.proj_lift (R.cover_mem (k := k) hk) hz)

/-- The new atlas contains all phases of the root of the coefficient. -/
@[expose] def charts : Set (Chart R.Space) :=
  {c | ∃ k : Kummer π R.N, ∃ hk : k.d ∈ R.atlas, R.chart k hk = c}

theorem centred (hπ : Continuous π)
    (h : ∀ x, π x = 0 → ∃ d ∈ R.atlas, d.c.map 0 = x)
    (x : R.Space) (hx : R.base x = 0) : ∃ c ∈ R.charts, c.map 0 = x := by
  have h0 := R.equation hπ x
  rw [hx, zero_pow R.pos.ne'] at h0
  obtain ⟨d, hd, he⟩ := h _ h0
  obtain ⟨b, hb⟩ := R.centre_over hd x he.symm hx
  exact ⟨R.chart (R.phase hd b) hd, ⟨_, hd, rfl⟩, hb⟩

theorem crossing {Z : Set X}
    (hZ : ∀ d ∈ R.atlas, ∀ z ∈ ball 0 1, d.c.map z ∈ Z ↔
      ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0)
    (c : Chart R.Space) (hc : c ∈ R.charts) (z : Ambient c.p c.q) (hz : z ∈ ball 0 1) :
    c.map z ∈ R.down ⁻¹' Z ↔ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0 := by
  obtain ⟨k, hk, rfl⟩ := hc
  rw [mem_preimage, R.down_chart k hk hz, hZ _ hk _ (mapsTo_powerCoordinates_ball k.e_pos hz)]
  have he (i) : (powerCoordinates k.e z).1 i = 0 ↔ z.1 i = 0 := by
    constructor
    · exact fun h => by_contra fun hne => pow_ne_zero (k.e i) hne h
    · intro h
      change z.1 i ^ k.e i = 0
      rw [h, zero_pow (k.e_pos i).ne']
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, (he i).mp hi, (he j).mp hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, (he i).mpr hi, (he j).mpr hj⟩

/-- Analytic model used in §§2–3. Outside the central fibre it is the
original family after `t = τ ^ N`. Each chart is a finite uniformizing
map with a reduced normal crossings equation. -/
@[expose] def model (hπ : Continuous π)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t}))
    (hc : ∀ x, π x = 0 → ∃ d ∈ R.atlas, d.c.map 0 = x)
    (Z : Set X) (hZ : ∀ d ∈ R.atlas, ∀ z ∈ ball 0 1, d.c.map z ∈ Z ↔
      ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0) : Model R.Space where
  π := R.base
  continuous := R.continuous_base
  proper := R.proper hπ hp
  connected := R.connected hπ hconn
  crossings := R.down ⁻¹' Z
  atlas := R.charts
  centred := R.centred hπ hc
  equation := by
    rintro _ ⟨k, hk, rfl⟩ z hz
    exact R.base_chart k hk hz
  crossing := R.crossing hZ

end UniformSkoda.Ramification
