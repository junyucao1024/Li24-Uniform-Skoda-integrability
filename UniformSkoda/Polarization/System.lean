module

public import UniformSkoda.Polarization.Immersion
public import UniformSkoda.Polarization.Extension

/-!
# From generators on affine opens to projective coordinates

Writing a function as a quotient after clearing denominators identifies
it with a ratio in the structure sheaf on exactly the original open.
A finite union of the denominators and numerators then suffices for
the immersion criterion, including when there are no points to cover.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open UniformSkoda.ProjectiveScheme MvPolynomial

namespace UniformSkoda.Polarization.Bundle

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι} {m k b d : ℕ}

/-- An embedding by the sections of a single power. Its morphism is
computed by the ratios of the given sections. -/
structure Embedding (L : Bundle X ι) (σ : X ⟶ ground) (m : ℕ) where
  d : ℕ
  sections : Fin d → L.Section m
  cover : ⨆ i, (sections i).locus = ⊤
  immersion : IsImmersion (projectiveMap sections cover σ)

namespace Embedding

variable {σ : X ⟶ ground} (e : Embedding L σ m)

/-- The locally closed embedding into absolute projective space. -/
abbrev map := projectiveMap e.sections e.cover σ

instance : IsImmersion e.map := e.immersion

theorem projection_eq : e.map ≫ projection ℂ e.d = σ :=
  projectiveMap_projection e.sections e.cover σ

end Embedding

namespace Section

variable (s : L.Section m)

/-- The ratio with denominator `s^k` is exactly the prescribed function. -/
theorem ratio_pow_of_extension (hk : 0 < k) (f : Γ(X,s.locus))
    (t : L.Section (m * k)) (ht : ∀ i,
      res (X.basicOpen_le (s.val i)) (t.val i) =
        res (s.le_locus i) f * res (X.basicOpen_le (s.val i)) (s.val i) ^ k) :
    (s.pow k).ratio t = res (s.locus_pow hk).le f := by
  apply ((s.pow k).ratio_eq_iff t).mpr
  intro i
  have h : X.basicOpen ((s.pow k).val i) ≤ X.basicOpen (s.val i) :=
    (X.basicOpen_pow _ hk).le
  have he := congrArg (res h) (ht i)
  rw [map_mul, map_pow, res_res, res_res, res_res] at he
  rw [res_res]
  conv_lhs => rw [mul_comm]
  have hpow := map_pow (res (X.basicOpen_le ((s.pow k).val i))) (s.val i) k
  change _ * res _ (s.val i ^ k) = _
  rw [hpow]
  exact he.symm

theorem surjective_res (σ : X ⟶ ground) {U V : X.Opens} (h : U = V)
    {F : Fin b → Γ(X,V)} (hf : Function.Surjective (eval₂Hom (scalar σ V) F)) :
    Function.Surjective (eval₂Hom (scalar σ U) (fun j => res h.le (F j))) := by
  subst V
  simpa only [res_refl] using hf

/-- After increasing the common power, all generators on the
nonvanishing open are among the coordinate ratios. -/
theorem eventually_generate [Finite ι] [QuasiSeparatedSpace X] (σ : X ⟶ ground)
    {F : Fin b → Γ(X,s.locus)} (hf : Function.Surjective (eval₂Hom (scalar σ s.locus) F)) :
    ∀ᶠ k : ℕ in atTop, ∃ t : Fin b → L.Section (m * k),
      Function.Surjective (eval₂Hom (scalar σ (s.pow k).locus)
        (fun j => (s.pow k).ratio (t j))) := by
  filter_upwards [s.eventually_extensions F, eventually_gt_atTop 0] with k h hk
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  simp_rw [fun j => s.ratio_pow_of_extension hk (F j) (t j) (ht j)]
  exact surjective_res σ (s.locus_pow hk) hf

end Section

private theorem surjective_of_subfamily {R : Type} [CommRing R] (σ : ℂ →+* R)
    (f : Fin d → R) (g : Fin b → R) (e : Fin b → Fin d) (he : ∀ i, f (e i) = g i)
    (hg : Function.Surjective (eval₂Hom σ g)) : Function.Surjective (eval₂Hom σ f) := by
  intro y
  obtain ⟨p, rfl⟩ := hg y
  exact ⟨rename e p, (eval₂Hom_rename _ _ _ _).trans (by rw [show f ∘ e = g from funext he])⟩

/-- Keep all the generators found on any of the chosen affine opens.
Repeated sections cause no difficulty. -/
theorem embedding_of_generators (σ : X ⟶ ground) (s : Fin d → L.Section m)
    (hcov : ⨆ i, (s i).locus = ⊤) (ha : ∀ i, IsAffineOpen (s i).locus)
    (r : Fin d → ℕ) (t : ∀ i, Fin (r i) → L.Section m)
    (ht : ∀ i, Function.Surjective (eval₂Hom (scalar σ (s i).locus)
      (fun j => (s i).ratio (t i j)))) :
    Nonempty (Embedding L σ m) := by
  let J := Fin d ⊕ (Σ i, Fin (r i))
  let e := Fintype.equivFin J
  let f : J → L.Section m := Sum.elim s fun p => t p.1 p.2
  let a := f ∘ e.symm
  have he (z : J) : a (e z) = f z := by simp [a]
  have hx (x : X) : ∃ i, x ∈ (s i).locus := Opens.mem_iSup.mp (by rw [hcov]; trivial)
  have hu : ⨆ j, (a j).locus = ⊤ := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨i, hi⟩ := hx x
    exact Opens.mem_iSup.mpr ⟨e (.inl i), by rw [he]; exact hi⟩
  refine ⟨⟨_, a, hu, projectiveMap_immersion _ _ _ ?_⟩⟩
  intro x
  obtain ⟨i, hi⟩ := hx x
  refine ⟨e (.inl i), ?_⟩
  rw [he]
  exact ⟨hi, ha i, surjective_of_subfamily _ _ _ (fun j => e (.inr ⟨i, j⟩))
    (fun j => congrArg ((s i).ratio ·) (he (.inr ⟨i, j⟩))) (ht i)⟩

end UniformSkoda.Polarization.Bundle
