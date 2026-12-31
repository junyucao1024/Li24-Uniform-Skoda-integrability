module

public import UniformSkoda.Intrinsic.Measure

/-!
# Closed and measurable inclusions of the original complex fibre

The regular functions of the affine base separate its complex points.
Taking the inverse image of a singleton shows that the complex fibre
is closed in the total space. In formula (2) this allows measures on
the given fibre to be pushed to its graph with the base coordinate.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Topology MeasureTheory
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Punctured

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}

namespace SchemePoint

/-- The regular functions on an affine scheme separate its complex
points, so the complex topology of these points is Hausdorff. -/
theorem t2Space_affine (X : Scheme.{0}) [IsAffine X] : T2Space (SchemePoint X) := by
  let f : SchemePoint X → Γ(X, ⊤) → ℂ := fun x s => value s x
  apply T2Space.of_injective_continuous (f := f)
  · intro x y he
    have hx : x.base ∈ (⊤ : X.Opens) := trivial
    have hy : y.base ∈ (⊤ : X.Opens) := trivial
    have h : x.evalAt hx = y.evalAt hy := by
      apply RingHom.ext
      intro s
      exact (value_of_mem hx s).symm.trans ((congrFun he s).trans (value_of_mem hy s))
    apply SchemePoint.ext
    rw [← x.spec_evalAt hx (isAffineOpen_top X), ← y.spec_evalAt hy (isAffineOpen_top X), h]
  · exact continuous_pi fun s => continuous_iff_continuousAt.mpr fun _ =>
      continuousAt_value s trivial

/-- The given complex point of the affine base is a closed singleton. -/
theorem isClosed_singleton_basePoint (q : ComplexPoint R) :
    IsClosed ({⟨basePoint q⟩} : Set (SchemePoint (Spec (.of R)))) := by
  have := t2Space_affine (Spec (.of R))
  exact isClosed_singleton

end SchemePoint

namespace ComplexFibre

variable {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {s : R}

/-- The fibre is the inverse image of the chosen closed point in the
complex topology of the affine base. -/
theorem isClosed_points :
    IsClosed {x : SchemePoint Z | x.hom ≫ affineBase π = basePoint q} := by
  have h := (SchemePoint.isClosed_singleton_basePoint q).preimage
    (SchemePoint.continuous_map (affineBase π))
  convert h using 1
  ext x
  exact SchemePoint.ext_iff.symm

theorem isClosedEmbedding_val :
    IsClosedEmbedding (Subtype.val : ComplexFibre π q → SchemePoint Z) :=
  IsClosedEmbedding.subtypeVal isClosed_points

theorem measurableEmbedding_val :
    MeasurableEmbedding (Subtype.val : ComplexFibre π q → SchemePoint Z) :=
  isClosedEmbedding_val.measurableEmbedding

variable (A : CurveChart s) (t : ℂ)

/-- Include a point of the original fibre with its base parameter.
The target retains all complex points of the original scheme. -/
@[expose] def inclusion (x : ComplexFibre π (A.chart t)) : ℂ × SchemePoint Z :=
  (t, x.val)

theorem range_inclusion :
    range (inclusion (π := π) A t) =
      {t} ×ˢ {x : SchemePoint Z | x.hom ≫ affineBase π = basePoint (A.chart t)} := by
  ext ⟨r, x⟩
  constructor
  · rintro ⟨u, h⟩
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h : u.val = x) ▸ u.property⟩
  · rintro ⟨hr, hx⟩
    exact ⟨⟨x, hx⟩, Prod.ext (show r = t from hr).symm rfl⟩

theorem isClosedEmbedding_inclusion : IsClosedEmbedding (inclusion (π := π) A t) := by
  refine ⟨(isEmbedding_prodMkRight t).comp isClosedEmbedding_val.isEmbedding, ?_⟩
  rw [range_inclusion]
  exact isClosed_singleton.prod isClosed_points

theorem measurableEmbedding_inclusion : MeasurableEmbedding (inclusion (π := π) A t) :=
  MeasurableEmbedding.prodMk_left t measurableEmbedding_val

end ComplexFibre
end UniformSkoda.Punctured
