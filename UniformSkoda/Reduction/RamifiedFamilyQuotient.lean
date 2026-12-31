module

public import UniformSkoda.Reduction.RamifiedFamilyPhases

/-!
# Finite quotient charts on the separated space

Each lifted product chart is a quotient of a polydisc by the finite
group of diagonal rotations of product one. Openness of the lift
identifies the quotient topology with the subspace topology on the
image. This includes the central fibre.
-/

public section
noncomputable section

open Set Metric Topology

namespace UniformSkoda

namespace Kummer

variable {p q : ℕ}

abbrev Disc (p q : ℕ) := ↥(ball (0 : Ambient p q) 1)

/-- The finite group acts on the open unit polydisc. -/
scoped instance deckAction (e : Exponents p) : MulAction (DeckGroup e) (Disc p q) where
  smul ζ z := ⟨rotate ζ.val z.val, (rotate_mem_ball ζ.val).mpr z.property⟩
  one_smul z := Subtype.ext (rotate_one z.val)
  mul_smul ζ η z := Subtype.ext (rotate_mul ζ.val η.val z.val)

theorem deck_smul_val {e : Exponents p} (ζ : DeckGroup e) (z : Disc p q) :
    (ζ • z).val = rotate ζ.val z.val := rfl

theorem continuous_deck_smul {e : Exponents p} (ζ : DeckGroup e) :
    Continuous (fun z : Disc p q => ζ • z) :=
  IsInducing.subtypeVal.continuous_iff.mpr ((continuous_rotate ζ.val).comp continuous_subtypeVal)

/-- The orbit space with its quotient topology. -/
abbrev DiscQuotient (e : Exponents p) (q : ℕ) :=
  MulAction.orbitRel.Quotient (DeckGroup e) (Disc p q)

end Kummer

namespace Ramification

open Kummer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
    {π : X → ℂ} (R : Ramification π) {d : MonomialChart π} (hd : d ∈ R.atlas)
    (b : R.Phases d)

/-- Within a fixed phase, equality of two lifts is precisely equality
of their orbits under the finite group of rotations of product one. -/
theorem phaseMap_eq_iff_orbit (z w : Disc d.c.p d.c.q) :
    R.phaseMap hd b z.val = R.phaseMap hd b w.val ↔
      MulAction.orbitRel (DeckGroup (R.exponents hd)) (Disc d.c.p d.c.q) z w := by
  rw [eq_comm, R.phaseMap_eq_iff hd w.property z.property, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨ζ, hζ, hw⟩
    have hm : ζ ∈ (character (R.exponents hd)).ker :=
      MonoidHom.mem_ker.mpr (mul_left_cancel₀ (show b.val ≠ 0 from (R.phase hd b).b_ne)
        (hζ.trans (mul_one _).symm))
    exact ⟨⟨ζ, hm⟩, Subtype.ext hw⟩
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ.val, by rw [MonoidHom.mem_ker.mp ζ.property, mul_one], rfl⟩

/-- Corestriction from the polydisc to the open image of the lift. -/
@[expose] def phaseOnto : Disc d.c.p d.c.q → ↥(R.phaseMap hd b '' ball 0 1) :=
  fun z => ⟨R.phaseMap hd b z.val, mem_image_of_mem _ z.property⟩

theorem isQuotientMap_phaseOnto : IsQuotientMap (R.phaseOnto hd b) := by
  let f : Disc d.c.p d.c.q → R.Space := R.phaseMap hd b ∘ Subtype.val
  have ho : IsOpenMap f := by
    intro V hV
    rw [show f = R.phaseMap hd b ∘ Subtype.val from rfl, image_comp]
    exact R.opens_phaseMap hd b _ (isOpen_ball.isOpenMap_subtypeVal _ hV)
      (by rintro _ ⟨z, _, rfl⟩; exact z.property)
  have hc : Continuous f := continuousOn_iff_continuous_domRestrict.mp (R.continuousOn_phaseMap hd b)
  have ho' : IsOpenMap (R.phaseOnto hd b) :=
    ho.codRestrict (s := R.phaseMap hd b '' ball 0 1)
      (fun z => mem_image_of_mem (R.phaseMap hd b) z.property)
  refine ho'.isQuotientMap (IsInducing.subtypeVal.continuous_iff.mpr hc) ?_
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

/-- The quotient topology is exactly the topology of the open image
in the branch-separating space. -/
theorem phaseMap_quotient :
    ∃ H : DiscQuotient (R.exponents hd) d.c.q ≃ₜ ↥(R.phaseMap hd b '' ball 0 1),
      ∀ z : Disc d.c.p d.c.q, (H ⟦z⟧).val = R.phaseMap hd b z.val := by
  let Q := MulAction.orbitRel (DeckGroup (R.exponents hd)) (Disc d.c.p d.c.q)
  let H : Quotient Q → ↥(R.phaseMap hd b '' ball 0 1) :=
    Quotient.lift (R.phaseOnto hd b) (fun z w h =>
      Subtype.ext ((R.phaseMap_eq_iff_orbit hd b z w).mpr h))
  have hq : IsQuotientMap H :=
    IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quotient_mk' (R.isQuotientMap_phaseOnto hd b)
  have hi : Function.Injective H := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro z w h
    exact Quotient.sound ((R.phaseMap_eq_iff_orbit hd b z w).mp (congrArg Subtype.val h))
  exact ⟨IsHomeomorph.homeomorph H (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hq, hi⟩), fun _ => rfl⟩

/-- Every lifted chart, with its own exponents, is a finite group
quotient. -/
theorem chart_quotient (k : Kummer π R.N) (hk : k.d ∈ R.atlas) :
    ∃ H : DiscQuotient (R.exponents hk) k.d.c.q ≃ₜ ↥((R.chart k hk).map '' ball 0 1),
      ∀ z : Disc k.d.c.p k.d.c.q, (H ⟦z⟧).val = (R.chart k hk).map z.val := by
  exact R.phaseMap_quotient hk ⟨k.b, k.pow_eq⟩

end Ramification
end UniformSkoda
