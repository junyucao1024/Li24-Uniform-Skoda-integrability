module

public import UniformSkoda.Connected.ProperMap
public import UniformSkoda.Connected.ProperFibre
public import UniformSkoda.Connected.ProperRoots
public import UniformSkoda.Connected.PrimitiveLift
import UniformSkoda.Connected.Interpolation
import Mathlib.Tactic

/-!
# Openness and density for finite affine projections

The finite projection together with one regular function is a closed
map. Separating one point in the fibre and lifting nearby roots makes
the projection open, including above the discriminant. In particular
the inverse image of every nonempty principal open in the base is
dense for the analytic topology.
-/

public section
noncomputable section

open Polynomial Set Filter Topology
open UniformSkoda.Reduction

namespace UniformSkoda.Connected

variable {ι A : Type}

/-- Restriction to a line through a point with nonzero value proves
analytic density of a nonempty principal open in affine space. -/
theorem dense_eval_ne {D : MvPolynomial ι ℂ} (hd : D ≠ 0) :
    Dense {x : ι → ℂ | MvPolynomial.eval x D ≠ 0} := by
  obtain ⟨y, hy⟩ := exists_eval_ne hd
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x, hx⟩
  let v := y - x
  have hne : linePoly x v D ≠ 0 := by
    intro he
    have h := eval_linePoly x v D 1
    rw [he, eval_zero, one_smul, show x + v = y by simp [v]] at h
    exact hy h.symm
  have ht : Tendsto (fun z : ℂ => x + z • v) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun z : ℂ => x + z • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨z, hz, hn⟩ := ((ht.eventually (ho.eventually_mem hx)).and
    ((cofinite_nonzero hne).filter_mono (nhdsNE_le_cofinite 0))).exists
  exact ⟨x + z • v, hz, fun h => hn ((eval_linePoly x v D z).trans h)⟩

variable [Fintype ι] [CommRing A] [Algebra ℂ A] [Algebra (MvPolynomial ι ℂ) A]
    [IsScalarTower ℂ (MvPolynomial ι ℂ) A] [Module.Finite (MvPolynomial ι ℂ) A]

/-- A finite projection is open provided all roots of the specialized
minimal equations lift. The ring-theoretic hypothesis is discharged
for integral domains in `isOpenMap_project_of_domain`. -/
theorem isOpenMap_project
    (lift : ∀ (u : A) (x : ι → ℂ) (z : ℂ),
      (specialize (minpoly (MvPolynomial ι ℂ) u) x).IsRoot z →
        ∃ p : ComplexPoint A, project ι p = x ∧ p u = z) :
    IsOpenMap (project ι : ComplexPoint A → ι → ℂ) := by
  intro U ho
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨u, hu⟩ := exists_separating_element (ι := ι) p
  let F : ComplexPoint A → (ι → ℂ) × ℂ := fun q => (project ι q, q u)
  have hc : IsClosed (F '' Uᶜ) := (proper_project_eval u).isClosedMap _ ho.isClosed_compl
  have hn : (project ι p, p u) ∈ (F '' Uᶜ)ᶜ := by
    rintro ⟨q, hq, he⟩
    have hqp := hu q (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact hq (hqp.symm ▸ hp)
  obtain ⟨B, hb, V, hv, hs⟩ := mem_nhds_prod_iff.mp (hc.isOpen_compl.mem_nhds hn)
  have hm := minpoly.monic (IsIntegral.of_finite (MvPolynomial ι ℂ) u)
  have hr := eventually_near_root hm (isRoot_specialize_minpoly p u) hv
  filter_upwards [hb, hr] with y hy hroot
  obtain ⟨z, hz, hzV⟩ := hroot
  obtain ⟨q, hq, he⟩ := lift u y z hz
  refine ⟨q, ?_, hq⟩
  by_contra hqU
  exact hs (show (y, z) ∈ B ×ˢ V from ⟨hy, hzV⟩) ⟨q, hqU, Prod.ext hq he⟩

/-- Density in the topology of all regular functions, given root lifting. -/
theorem dense_project
    (lift : ∀ (u : A) (x : ι → ℂ) (z : ℂ),
      (specialize (minpoly (MvPolynomial ι ℂ) u) x).IsRoot z →
        ∃ p : ComplexPoint A, project ι p = x ∧ p u = z)
    {D : MvPolynomial ι ℂ} (hd : D ≠ 0) :
    Dense {p : ComplexPoint A | MvPolynomial.eval (project ι p) D ≠ 0} :=
  (dense_eval_ne hd).preimage (isOpenMap_project lift)

variable [IsDomain A] [FaithfulSMul (MvPolynomial ι ℂ) A]

/-- The finite projection from an integral affine variety to its
polynomial subring is open in the complex topology. -/
theorem isOpenMap_project_of_domain :
    IsOpenMap (project ι : ComplexPoint A → ι → ℂ) :=
  isOpenMap_project lift_root

/-- In particular, deleting the discriminant of a finite projection
leaves a dense subset when the discriminant is nonzero. -/
theorem dense_project_of_domain {D : MvPolynomial ι ℂ} (hd : D ≠ 0) :
    Dense {p : ComplexPoint A | MvPolynomial.eval (project ι p) D ≠ 0} :=
  dense_project lift_root hd

end UniformSkoda.Connected
