module

public import UniformSkoda.Toroidal.Polynomial

/-!
# Finite normalization and the common fraction field

Every term on the normalized cone is one of the M residues times a
term of the original ring. The two affine rings have the same field of
fractions because the old semigroup generates the character lattice.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open AddMonoidAlgebra

variable {r M : ℕ}

namespace Weight

variable (w : Weight r)

@[expose] def extend (M : ℕ) : w.raw M →+ w.normalized M :=
  AddSubmonoid.inclusion (w.raw_le_normalized M)

@[expose] def inclusion (M : ℕ) : w.RootRing M →ₐ[ℂ] w.NormalRing M :=
  mapDomainAlgHom ℂ ℂ (w.extend M)

scoped instance : Algebra (w.RootRing M) (w.NormalRing M) :=
  (w.inclusion M).toRingHom.toAlgebra

theorem injective : Function.Injective (algebraMap (w.RootRing M) (w.NormalRing M)) :=
  mapDomain_injective (AddSubmonoid.inclusion_injective (w.raw_le_normalized M))

scoped instance [NeZero M] : IsDomain (w.RootRing M) :=
  w.injective.isDomain _

theorem include_term (a : w.raw M) (c : ℂ) :
    algebraMap (w.RootRing M) (w.NormalRing M) (single a c) = single (w.extend M a) c :=
  mapDomain_single

variable [NeZero M]

theorem finite_ring : Module.Finite (w.RootRing M) (w.NormalRing M) := by
  let m (j : Fin M) : w.NormalRing M :=
    single ⟨w.residue M j.val,w.residue_mem (NeZero.pos M) _⟩ 1
  refine .of_fg_top (Submodule.fg_def.mpr ⟨range m,finite_range m,eq_top_iff.mpr ?_⟩)
  intro x hx
  clear hx
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | single a c =>
    obtain ⟨j,b,hb,he⟩ := w.finite_normalization (NeZero.pos M) a.property
    let y : w.RootRing M := single ⟨b,hb⟩ c
    have hy : y • m j = single a c := by
      rw [Algebra.smul_def,show y = _ from (rfl : y = single ⟨b,hb⟩ c),include_term]
      unfold m
      rw [single_mul_single,mul_one]
      congr 1
      exact Subtype.ext ((add_comm _ _).trans he.symm)
    exact hy ▸ Submodule.smul_mem _ y (Submodule.subset_span (mem_range_self j))

theorem clear (x : w.NormalRing M) :
    ∃ a b : w.RootRing M, b ≠ 0 ∧
      x * algebraMap (w.RootRing M) (w.NormalRing M) b =
        algebraMap (w.RootRing M) (w.NormalRing M) a := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,1,one_ne_zero,by simp⟩
  | add x y h k =>
    obtain ⟨a,b,hb,e⟩ := h
    obtain ⟨c,d,hd,g⟩ := k
    refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,← e,← g]
    ring
  | single a c =>
    obtain ⟨u,hu,v,hv,he⟩ := w.group_completion M a.val
    refine ⟨single ⟨u,hu⟩ c,single ⟨v,hv⟩ 1,single_ne_zero.mpr one_ne_zero,?_⟩
    rw [include_term,include_term,single_mul_single,mul_one]
    congr 1
    exact Subtype.ext (eq_sub_iff_add_eq.mp he)

abbrev FieldOfFractions (M : ℕ) := FractionRing (w.NormalRing M)

theorem fraction (x : w.NormalRing M) :
    ∃ a b : w.RootRing M, algebraMap (w.NormalRing M) (w.FieldOfFractions M) x =
      algebraMap (w.RootRing M) (w.FieldOfFractions M) a /
      algebraMap (w.RootRing M) (w.FieldOfFractions M) b := by
  obtain ⟨a,b,hb,he⟩ := w.clear x
  refine ⟨a,b,?_⟩
  rw [IsScalarTower.algebraMap_apply (w.RootRing M) (w.NormalRing M) _ a,
    IsScalarTower.algebraMap_apply (w.RootRing M) (w.NormalRing M) _ b]
  have hn : algebraMap (w.RootRing M) (w.NormalRing M) b ≠ 0 :=
    fun h => hb (w.injective (h.trans (map_zero _).symm))
  rw [eq_div_iff (mt IsFractionRing.to_map_eq_zero_iff.mp hn),← map_mul,he]

theorem same_field : IsFractionRing (w.RootRing M) (w.FieldOfFractions M) := by
  have : FaithfulSMul (w.RootRing M) (w.FieldOfFractions M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      ((IsFractionRing.injective (w.NormalRing M) _).comp w.injective)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (w.NormalRing M) z
  obtain ⟨a,b,h⟩ := w.fraction x
  obtain ⟨c,d,k⟩ := w.fraction y
  exact ⟨a*d,b*c,by rw [h,k,map_mul,map_mul,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]⟩

/-- The computed finite algebra is the integral closure in the original
function field. Both instances refer to the same field. -/
theorem integral_closure :
    IsFractionRing (w.RootRing M) (w.FieldOfFractions M) ∧
    IsIntegralClosure (w.NormalRing M) (w.RootRing M) (w.FieldOfFractions M) := by
  have : Module.Finite (w.RootRing M) (w.NormalRing M) := w.finite_ring
  have : IsIntegrallyClosed (w.NormalRing M) := w.normal
  exact ⟨w.same_field,IsIntegralClosure.of_isIntegrallyClosed _ _ _⟩

end Weight

end UniformSkoda.Toroidal
