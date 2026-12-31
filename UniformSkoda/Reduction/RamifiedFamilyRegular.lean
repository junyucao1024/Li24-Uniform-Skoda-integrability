module

public import UniformSkoda.Reduction.RamifiedFamilyQuotient
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The free part of a Kummer chart

A diagonal rotation fixing a point must be trivial at its nonzero
coordinates. The product-one condition then forces every rotation
fixing a point with at most one zero coordinate to be trivial. Thus
each lifted chart is a local homeomorphism off the crossing locus,
including at smooth points of the reduced central divisor.
-/

public section
noncomputable section

open Set Metric Topology Filter

namespace UniformSkoda

namespace Kummer

variable {p q : ℕ} {e : Exponents p}

theorem deck_eq_one_of_rotate_eq (ζ : DeckGroup e) {z : Ambient p q}
    (h : rotate ζ.val z = z) (hn : ¬ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0) :
    ζ = 1 := by
  have hf (i) (hi : z.1 i ≠ 0) : ((ζ.val i : ℂˣ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hi
    rw [one_mul]
    exact congrFun (congrArg Prod.fst h) i
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply Units.ext
  change ((ζ.val i : ℂˣ) : ℂ) = 1
  by_cases hi : z.1 i = 0
  · have hp : (∏ j, ((ζ.val j : ℂˣ) : ℂ)) = 1 := MonoidHom.mem_ker.mp ζ.property
    rw [Finset.prod_eq_single i] at hp
    · exact hp
    · exact fun j _ hji => hf j fun hj => hn ⟨j, i, hji, hj, hi⟩
    · simp
  · exact hf i hi

theorem stabilizer_eq_bot (e : Exponents p) {z : Disc p q}
    (hn : ¬ ∃ i j, i ≠ j ∧ z.val.1 i = 0 ∧ z.val.1 j = 0) :
    MulAction.stabilizer (DeckGroup e) z = ⊥ := by
  apply eq_bot_iff.mpr
  intro ζ hζ
  exact deck_eq_one_of_rotate_eq ζ (congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hζ)) hn

/-- Finiteness excludes coincidences by any nonidentity rotation in
a whole neighbourhood of a point with trivial stabilizer. -/
theorem eventually_deck_eq_one (e : Exponents p) {z : Ambient p q}
    (hn : ¬ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0) :
    ∀ᶠ w in 𝓝 (z, z), ∀ ζ : DeckGroup e, rotate ζ.val w.1 = w.2 → ζ = 1 := by
  have := finite_deckGroup e
  apply eventually_all.mpr
  intro ζ
  by_cases hζ : ζ = 1
  · exact Eventually.of_forall fun _ _ => hζ
  have ho : IsOpen {w : Ambient p q × Ambient p q | rotate ζ.val w.1 ≠ w.2} :=
    isOpen_ne_fun ((continuous_rotate ζ.val).comp continuous_fst) continuous_snd
  have he : rotate ζ.val z ≠ z := fun h => hζ (deck_eq_one_of_rotate_eq ζ h hn)
  filter_upwards [ho.eventually_mem (show (z, z) ∈ _ from he)] with w hw
  exact fun h => (hw h).elim

end Kummer

namespace Ramification

open Kummer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
    {π : X → ℂ} (R : Ramification π) {d : MonomialChart π} (hd : d ∈ R.atlas)
    (b : R.Phases d)

/-- The lift is locally injective also on the central fibre at points
where only one coordinate vanishes. -/
theorem phaseMap_injOn_near {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1)
    (hn : ¬ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0) :
    ∃ W, z ∈ W ∧ IsOpen W ∧ W ⊆ ball 0 1 ∧ InjOn (R.phaseMap hd b) W := by
  have h := eventually_deck_eq_one (R.exponents hd) hn
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨W, hW, ho, hw⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hz) (inter_mem hU hV))
  refine ⟨W, hw, ho, hW.trans inter_subset_left, ?_⟩
  intro x hx y hy he
  let u : Disc d.c.p d.c.q := ⟨x, (hW hx).1⟩
  let v : Disc d.c.p d.c.q := ⟨y, (hW hy).1⟩
  obtain ⟨ζ, hζ⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp ((R.phaseMap_eq_iff_orbit hd b v u).mp he.symm))
  have he' : rotate ζ.val x = y := congrArg Subtype.val hζ
  have h1 : ζ = 1 := hsub (show (x, y) ∈ U ×ˢ V from ⟨(hW hx).2.1, (hW hy).2.2⟩) ζ he'
  rw [h1, one_smul] at hζ
  exact congrArg Subtype.val hζ

theorem phaseMap_local_homeomorph {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1)
    (hn : ¬ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0) :
    ∃ E : OpenPartialHomeomorph (Ambient d.c.p d.c.q) R.Space,
      z ∈ E.source ∧ E.source ⊆ ball 0 1 ∧ (E : _ → _) = R.phaseMap hd b := by
  obtain ⟨W, hw, ho, hs, hi⟩ := R.phaseMap_injOn_near hd b hz hn
  have hm : IsOpenMap (W.domRestrict (R.phaseMap hd b)) := by
    intro V hV
    change IsOpen ((R.phaseMap hd b ∘ Subtype.val) '' V)
    rw [image_comp]
    exact R.opens_phaseMap hd b _ (ho.isOpenMap_subtypeVal _ hV)
      (by rintro _ ⟨z, _, rfl⟩; exact hs z.property)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv
    ((R.continuousOn_phaseMap hd b).mono hs) hm ho, hw, hs, rfl⟩

/-- On the complement of the selected crossing locus every product
parametrization of the model is locally a genuine topological chart. -/
theorem model_chart_local_homeomorph {M : Model R.Space} (hM : M.atlas = R.charts)
    {c : Chart R.Space} (hc : c ∈ M.atlas) {z : Ambient c.p c.q} (hz : z ∈ ball 0 1)
    (hn : c.map z ∉ M.crossings) :
    ∃ E : OpenPartialHomeomorph (Ambient c.p c.q) R.Space,
      z ∈ E.source ∧ E.source ⊆ ball 0 1 ∧ (E : _ → _) = c.map := by
  rw [M.crossing c hc z hz] at hn
  rw [hM] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  exact R.phaseMap_local_homeomorph hk ⟨k.b, k.pow_eq⟩ hz hn

end Ramification

end UniformSkoda
