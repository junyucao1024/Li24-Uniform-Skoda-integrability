module

public import UniformSkoda.Connected.Projection
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic

/-!
# A finite affine projection is proper on complex points

Each regular function on a finite algebra satisfies a monic polynomial.
Over a compact subset of the base, Cauchy's root bound gives a compact
disc for its values. The equations for a complex algebra homomorphism
are closed in the product of all these coordinate spaces.
-/

public section
noncomputable section

open Polynomial Set Topology Metric
open scoped NNReal
open UniformSkoda.Reduction

namespace UniformSkoda.Connected

variable {ι A : Type} [CommRing A] [Algebra ℂ A]

/-- The algebra homomorphism equations cut out a closed subset of
the space of all complex-valued functions, in the product topology. -/
theorem isClosedEmbedding_pointwise :
    IsClosedEmbedding (fun p : ComplexPoint A => (p : A → ℂ)) := by
  refine ⟨⟨⟨rfl⟩, fun p q h => AlgHom.ext (congrFun h)⟩, ?_⟩
  have hr : range (fun p : ComplexPoint A => (p : A → ℂ)) =
      {f : A → ℂ | (∀ c : ℂ, f (algebraMap ℂ A c) = c) ∧
        (∀ a b : A, f (a + b) = f a + f b) ∧ (∀ a b : A, f (a * b) = f a * f b)} := by
    ext f
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.commutes, map_add p, map_mul p⟩
    · rintro ⟨hc, ha, hm⟩
      exact ⟨{ toFun := f
               map_zero' := by simpa using hc 0
               map_one' := by simpa using hc 1
               map_add' := ha
               map_mul' := hm
               commutes' := hc }, rfl⟩
  rw [hr]
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq ?_ ?_)
    (IsClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ?_ ?_)
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ?_ ?_))
  all_goals fun_prop

/-- A monic equation has constant degree upon specialization. Its
Cauchy bound therefore varies continuously with the base coordinates. -/
theorem continuous_cauchyBound {P : Polynomial (MvPolynomial ι ℂ)} (hp : P.Monic) :
    Continuous (fun x => (specialize P x).cauchyBound) := by
  let f (i : ℕ) (x : ι → ℂ) := ‖MvPolynomial.eval x (P.coeff i)‖₊
  have hf : Continuous ((Finset.range P.natDegree).sup f) :=
    Continuous.finset_sup fun i _ => (P.coeff i).continuous_eval.nnNorm
  have he (x : ι → ℂ) :
      (specialize P x).cauchyBound = (Finset.range P.natDegree).sup f x + 1 := by
    have hd : (specialize P x).natDegree = P.natDegree := hp.natDegree_map _
    rw [cauchyBound, (monic_specialize hp x).leadingCoeff, nnNorm_one, div_one, hd,
      Finset.sup_apply]
    simp only [coeff_specialize, f]
  simp only [he]
  exact hf.add continuous_const

variable [Algebra (MvPolynomial ι ℂ) A] [IsScalarTower ℂ (MvPolynomial ι ℂ) A]

theorem isRoot_specialize_minpoly (p : ComplexPoint A) (u : A) :
    (specialize (minpoly (MvPolynomial ι ℂ) u) (project ι p)).IsRoot (p u) := by
  rw [IsRoot.def, specialize_eval, minpoly.aeval, map_zero]

variable [Module.Finite (MvPolynomial ι ℂ) A]

/-- Each coordinate is uniformly bounded over a compact subset of the base. -/
theorem bounded_over_compact {K : Set (ι → ℂ)} (hK : IsCompact K) (u : A) :
    ∃ C : ℝ, ∀ p : ComplexPoint A, project ι p ∈ K → ‖p u‖ ≤ C := by
  have hm := minpoly.monic (IsIntegral.of_finite (MvPolynomial ι ℂ) u)
  obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_cauchyBound hm).continuousOn
  refine ⟨C, fun p hp => ?_⟩
  have hr := isRoot_specialize_minpoly (ι := ι) p u
  exact NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound
    (monic_specialize hm _).ne_zero).le.trans (hC (mem_image_of_mem _ hp)))

variable [Fintype ι]

/-- A finite morphism to complex affine space is proper in the
topology of complex-valued points. -/
theorem proper_project : IsProperMap (project ι : ComplexPoint A → ι → ℂ) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_project, fun K hK => ?_⟩
  choose C hC using bounded_over_compact (A := A) hK
  have he := isClosedEmbedding_pointwise (A := A)
  apply he.isEmbedding.isCompact_iff.mpr
  refine (isCompact_univ_pi (s := fun a : A => closedBall (0 : ℂ) (C a))
    (fun _ => isCompact_closedBall _ _)).of_isClosed_subset
      (he.isClosedMap _ (hK.isClosed.preimage continuous_project)) ?_
  rintro _ ⟨p, hp, rfl⟩ a _
  exact mem_closedBall_zero_iff.mpr (hC a p hp)

/-- Retaining a further regular function in the projection preserves
properness, so the image of every closed subset is closed. -/
theorem proper_project_eval (u : A) :
    IsProperMap (fun p : ComplexPoint A => (project ι p, p u)) := by
  have hc := (continuous_project (ι := ι) (A := A)).prodMk (ComplexPoint.continuous_eval u)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
  exact (proper_project (A := A) |>.isCompact_preimage (hK.image continuous_fst)).of_isClosed_subset
    (hK.isClosed.preimage hc) (fun p hp => ⟨_, hp, rfl⟩)

end UniformSkoda.Connected
