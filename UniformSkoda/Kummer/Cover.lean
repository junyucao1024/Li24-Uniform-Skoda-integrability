module

public import UniformSkoda.Branches.Open
public import UniformSkoda.PowerCoordinates
public import UniformSkoda.Model
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Power coordinates after finite base change

For a local equation `π = a ∏ yᵢ ^ mᵢ`, take `t = τ ^ N` with `mᵢ ∣ N`.
Write `yᵢ = zᵢ ^ (N / mᵢ)`. Each choice `b ^ N = a` then gives a local
parametrization with reduced equation `τ = b ∏ zᵢ`. We check finiteness
of the fibres, including at zeros, and relative openness away from `τ = 0`.
-/

public section
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X] {π : X → ℂ} {N : ℕ}

/-- A polydisc chart before removing the component multiplicities. -/
structure MonomialChart (π : X → ℂ) where
  /-- An injective adapted chart, with its fixed background potential. -/
  c : Chart X
  /-- Coordinate multiplicities, including the dependent coordinate. -/
  m : Option (Fin c.p) → ℕ
  positive : ∀ i, 0 < m i
  inj : InjOn c.map (ball 0 1)
  equation : ∀ y ∈ ball 0 1, π (c.map y) = c.a * ∏ i, y.1 i ^ m i

/-- The punctured part of the base change, inside the product. -/
@[expose] def puncturedChange (π : X → ℂ) (N : ℕ) : Set (X × ℂ) :=
  {x | x.2 ≠ 0 ∧ π x.1 = x.2 ^ N}

/-- Data for one power parametrization. The coefficient `b` records the
phase of the base parameter. -/
structure Kummer (π : X → ℂ) (N : ℕ) where
  /-- The unramified chart on the original space. -/
  d : MonomialChart π
  pos : 0 < N
  dvd : ∀ i, d.m i ∣ N
  /-- A root of the original nonzero coefficient. -/
  b : ℂ
  pow_eq : b ^ N = d.c.a

theorem finite_pow_preimage {N : ℕ} (hN : 0 < N) (a : ℂ) :
    {z : ℂ | z ^ N = a}.Finite :=
  (Polynomial.nthRootsFinset N a).finite_toSet.subset fun _ hz =>
    (Polynomial.mem_nthRootsFinset hN a).mpr hz

theorem finite_power_fibre {p q : ℕ} {e : Option (Fin p) → ℕ}
    (he : ∀ i, 0 < e i) (w : Ambient p q) : (powerCoordinates e ⁻¹' {w}).Finite := by
  have hf := (Set.Finite.pi' fun i => finite_pow_preimage (he i) (w.1 i)).prod
    (finite_singleton w.2)
  apply hf.subset
  intro z hz
  have h : powerCoordinates e z = w := hz
  exact ⟨fun i => congrFun (congrArg Prod.fst h) i, (show (powerCoordinates e z).2 = w.2 from congrArg Prod.snd h)⟩

private theorem pow_injective_near (hN : 0 < N) {a : ℂ} (ha : a ≠ 0) :
    ∃ U ∈ 𝓝 a, IsOpen U ∧ InjOn (fun z : ℂ => z ^ N) U := by
  have hd : (N : ℂ) * a ^ (N - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ ha)
  obtain ⟨U, hu, ho, hm⟩ := _root_.mem_nhds_iff.mp
    ((hasStrictDerivAt_pow N a).eventually_left_inverse hd)
  exact ⟨U, ho.mem_nhds hm, ho, fun x hx y hy he =>
    (hu hx).symm.trans ((congrArg _ he).trans (hu hy))⟩

namespace Kummer

variable (k : Kummer π N)

/-- The exponent of each power map. -/
@[expose] def e (i : Option (Fin k.d.c.p)) : ℕ := N / k.d.m i

theorem e_mul (i : Option (Fin k.d.c.p)) : k.e i * k.d.m i = N :=
  Nat.div_mul_cancel (k.dvd i)

theorem e_pos (i : Option (Fin k.d.c.p)) : 0 < k.e i := by
  have h := k.pos
  rw [← k.e_mul i] at h
  exact Nat.pos_of_mul_pos_right h

theorem b_ne : k.b ≠ 0 := by
  intro hb
  exact k.d.c.a_ne (k.pow_eq.symm.trans (by rw [hb, zero_pow k.pos.ne']))

/-- New base coordinate of a point in the power chart. -/
@[expose] def base (z : Ambient k.d.c.p k.d.c.q) : ℂ := k.b * ∏ i, z.1 i

@[fun_prop] theorem continuous_base : Continuous k.base := by unfold base; fun_prop

/-- Map to the product of the original space and the new parameter. -/
@[expose] def pair (z : Ambient k.d.c.p k.d.c.q) : X × ℂ :=
  (k.d.c.map (powerCoordinates k.e z), k.base z)

theorem continuousOn_pair : ContinuousOn k.pair (ball 0 1) :=
  (k.d.c.continuous.comp (continuous_powerCoordinates k.e).continuousOn
    (mapsTo_powerCoordinates_ball k.e_pos)).prodMk k.continuous_base.continuousOn

theorem pair_equation {z : Ambient k.d.c.p k.d.c.q} (hz : z ∈ ball 0 1) :
    π (k.pair z).1 = (k.pair z).2 ^ N :=
  (k.d.equation _ (mapsTo_powerCoordinates_ball k.e_pos hz)).trans
    (powerCoordinates_equation k.e_mul k.pow_eq z)

theorem pair_puncture : MapsTo k.pair (Branches.punctured k.d.c.p k.d.c.q)
    (puncturedChange π N) :=
  fun _ hz => ⟨mul_ne_zero k.b_ne (Finset.prod_ne_zero_iff.mpr fun i _ => hz.2 i),
    k.pair_equation hz.1⟩

theorem pair_finite (x : X × ℂ) : (ball 0 1 ∩ k.pair ⁻¹' {x}).Finite := by
  rcases (ball 0 1 ∩ k.pair ⁻¹' {x}).eq_empty_or_nonempty with h | ⟨z, hz, hzx⟩
  · rw [h]
    exact finite_empty
  refine (finite_power_fibre k.e_pos (powerCoordinates k.e z)).subset ?_
  rintro w ⟨hw, hwx⟩
  exact k.d.inj (mapsTo_powerCoordinates_ball k.e_pos hw)
    (mapsTo_powerCoordinates_ball k.e_pos hz)
    (congrArg Prod.fst ((show k.pair w = x from hwx).trans (show k.pair z = x from hzx).symm))

/-- Locally over the punctured base, the equation for the new parameter
selects a single root. The power coordinates themselves form an open map. -/
theorem pair_opens (V : Set (Ambient k.d.c.p k.d.c.q)) (ho : IsOpen V)
    (hv : V ⊆ ball 0 1) (x : X × ℂ) (hx : x ∈ puncturedChange π N ∩ k.pair '' V) :
    k.pair '' V ∈ 𝓝[puncturedChange π N] x := by
  obtain ⟨hs, z, hz, rfl⟩ := hx
  obtain ⟨U, hu, huo, hui⟩ := pow_injective_near k.pos hs.1
  let W := V ∩ k.base ⁻¹' U
  have hwo : IsOpen W := ho.inter (huo.preimage k.continuous_base)
  have hw : W ⊆ ball 0 1 := inter_subset_left.trans hv
  have hp := k.d.c.opens _ (isOpenMap_powerCoordinates k.e_pos W hwo)
    (image_subset_iff.mpr ((mapsTo_powerCoordinates_ball k.e_pos).mono_left hw))
  have hm : z ∈ W := ⟨hz, (show (k.pair z).2 ∈ U from mem_of_mem_nhds hu)⟩
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, (hp.prod huo).mem_nhds ⟨mem_image_of_mem _ (mem_image_of_mem _ hm), hm.2⟩, ?_⟩
  rintro y ⟨⟨⟨_, ⟨w, hw', rfl⟩, he⟩, hy⟩, hy'⟩
  have he' : (k.pair w).1 = y.1 := he
  refine ⟨w, hw'.1, Prod.ext he' (hui hw'.2 hy ?_)⟩
  exact (k.pair_equation (hw hw')).symm.trans ((congrArg π he').trans hy'.2)

/-- Local covering for the branch separation construction. -/
@[expose] def cover : Branches.Cover (puncturedChange π N) where
  p := k.d.c.p
  q := k.d.c.q
  map := k.pair
  continuous := k.continuousOn_pair
  puncture := k.pair_puncture
  finite := k.pair_finite
  opens := k.pair_opens

end Kummer
end UniformSkoda
