module

public import UniformSkoda.Polarization.Coordinates

/-!
# A line bundle and sections of its positive powers

Use invertible transition functions on an affine open cover. A section
of the m-th tensor power is a compatible family of regular functions
in the trivializations, with the transition functions raised to m.
The nonvanishing locus is computed in the original scheme. We use
the affine nonvanishing locus definition of ampleness (Stacks, 01PR).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace UniformSkoda.Polarization

variable {X : Scheme.{0}} {U V W : X.Opens}

@[simp] theorem res_refl (f : Γ(X,U)) : res (le_refl U) f = f := by
  change (X.presheaf.map (𝟙 (Opposite.op U))) f = f
  simp

@[simp] theorem res_res (h : U ≤ V) (g : V ≤ W) (f : Γ(X,W)) :
    res h (res g f) = res (h.trans g) f := by
  change (X.presheaf.map (homOfLE g).op ≫ X.presheaf.map (homOfLE h).op) f = _
  rw [← Functor.map_comp]
  rfl

theorem basicOpen_res (h : U ≤ V) (f : Γ(X,V)) :
    X.basicOpen (res h f) = U ⊓ X.basicOpen f :=
  X.basicOpen_res f _

theorem isUnit_res {f : Γ(X,V)} (h : U ≤ V) (hf : U ≤ X.basicOpen f) :
    IsUnit (res h f) := by
  have hu : IsUnit (res (X.basicOpen_le f) f) := X.toRingedSpace.isUnit_res_basicOpen f
  simpa only [res_res] using hu.map (res hf)

/-- A line bundle in affine local trivializations. The convention is
`sᵢ = gᵢⱼ sⱼ` on an overlap. -/
structure Bundle (X : Scheme.{0}) (ι : Type) where
  U : ι → X.Opens
  cover : ⨆ i, U i = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  g : ∀ i j, Γ(X, U i ⊓ U j)ˣ
  change : ∀ i j k (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
    res (le_inf hi hj) (g i j).val * res (le_inf hj hk) (g j k).val =
    res (le_inf hi hk) (g i k).val

namespace Bundle

variable {ι : Type} (L : Bundle X ι) {m n : ℕ}

/-- A global regular section of the m-th tensor power. -/
structure Section (m : ℕ) where
  val : ∀ i, Γ(X, L.U i)
  agree : ∀ i j (W : X.Opens) (hi : W ≤ L.U i) (hj : W ≤ L.U j),
    res hi (val i) = res (le_inf hi hj) (L.g i j).val ^ m * res hj (val j)

variable {L}

namespace Section

variable (s : L.Section m)

/-- The open locus on which the section generates the line bundle. -/
@[expose] def locus : X.Opens := ⨆ i, X.basicOpen (s.val i)

theorem le_locus (i : ι) : X.basicOpen (s.val i) ≤ s.locus := le_iSup (fun j => X.basicOpen (s.val j)) i

theorem inf_locus (i : ι) : L.U i ⊓ s.locus = X.basicOpen (s.val i) := by
  apply le_antisymm _ (le_inf (X.basicOpen_le _) (s.le_locus i))
  rw [locus, inf_iSup_eq]
  apply iSup_le
  intro j
  have hg := ((L.g i j).isUnit.map (res (le_refl _))).pow m
  have he := congrArg X.basicOpen
    (s.agree i j (L.U i ⊓ L.U j) inf_le_left inf_le_right)
  rw [basicOpen_res, X.basicOpen_mul, X.basicOpen_of_isUnit hg, basicOpen_res,
    inf_eq_right.mpr inf_le_left] at he
  calc
    L.U i ⊓ X.basicOpen (s.val j) ≤ L.U i ⊓ L.U j ⊓ X.basicOpen (s.val j) :=
      le_inf (le_inf inf_le_left (inf_le_right.trans (X.basicOpen_le _))) inf_le_right
    _ ≤ X.basicOpen (s.val i) := he.symm.le.trans inf_le_right

/-- Tensor product of two sections. -/
@[expose] def mul (t : L.Section n) : L.Section (m + n) where
  val i := s.val i * t.val i
  agree i j W hi hj := by
    rw [map_mul, map_mul, s.agree i j W hi hj, t.agree i j W hi hj, pow_add]
    ring

/-- Tensor power of a section. -/
@[expose] def pow (k : ℕ) : L.Section (m * k) where
  val i := s.val i ^ k
  agree i j W hi hj := by
    rw [map_pow, map_pow, s.agree i j W hi hj, mul_pow, pow_mul]

theorem locus_pow {k : ℕ} (hk : 0 < k) : (s.pow k).locus = s.locus := by
  simp only [locus, pow, X.basicOpen_pow _ hk]

/-- Use an equality of degrees to regard a section as a section of
the same tensor power under a different indexing expression. -/
@[expose] def cast (h : m = n) : L.Section n where
  val := s.val
  agree i j W hi hj := by rw [← h]; exact s.agree i j W hi hj

@[simp] theorem locus_cast (h : m = n) : (s.cast h).locus = s.locus := rfl

end Section

/-- Every point lies in an affine nonvanishing locus of a section of
some positive tensor power. The affine cover is taken finite when
working with quasi-compact schemes. -/
@[expose] def Ample (L : Bundle X ι) : Prop :=
  CompactSpace X ∧ ∀ x : X, ∃ (m : ℕ) (_ : 0 < m) (s : L.Section m),
    x ∈ s.locus ∧ IsAffineOpen s.locus

end Bundle
end UniformSkoda.Polarization
