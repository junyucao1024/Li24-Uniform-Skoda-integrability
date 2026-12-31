module

public import UniformSkoda.Polarization.Bundle

/-!
# An affine cover by sections of one power of an ample line bundle

Starting from the affine nonvanishing loci in the definition of ampleness,
extract a finite subcover and take the product of its degrees. Raising
the sections to positive powers preserves their loci. This also handles
the empty scheme, where the empty product has degree one and the
resulting covering family may be empty.
-/

public section
noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace UniformSkoda.Polarization.Bundle

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι}

/-- Any condition on the nonvanishing open survives passage from
pointwise choices to a finite covering family of common degree. -/
theorem exists_cover_of_pointwise [CompactSpace X] (L : Bundle X ι) (P : X.Opens → Prop)
    (h : ∀ x : X, ∃ (m : ℕ) (_ : 0 < m) (s : L.Section m), x ∈ s.locus ∧ P s.locus) :
    ∃ (m : ℕ) (_ : 0 < m) (d : ℕ) (s : Fin d → L.Section m),
      (⨆ i, (s i).locus) = ⊤ ∧ ∀ i, P (s i).locus := by
  classical
  choose m hm s hs ha using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => ((s x).locus : Set X)) (fun x => (s x).locus.isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hs x⟩)
  let M := ∏ x ∈ t, m x
  have hM : 0 < M := Finset.prod_pos (fun x _ => hm x)
  have hd (x : t) : m x.val ∣ M := Finset.dvd_prod_of_mem m x.property
  choose k hk using hd
  let u : t → L.Section M := fun x => ((s x.val).pow (k x)).cast (hk x).symm
  have hu (x : t) : (u x).locus = (s x.val).locus := by
    have hp : 0 < k x := Nat.pos_of_mul_pos_left (by rw [← hk x]; exact hM)
    exact (s x.val).locus_pow hp
  let e := Fintype.equivFin t
  refine ⟨M, hM, Fintype.card t, fun i => u (e.symm i), top_unique ?_, ?_⟩
  · intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    refine Opens.mem_iSup.mpr ⟨e ⟨y, hy⟩, ?_⟩
    simp only [e.symm_apply_apply, hu]
    exact hxy
  · intro i
    rw [hu]
    exact ha _

namespace Ample

/-- An ample line bundle admits a finite affine cover by nonvanishing
loci of global sections of a single positive power. -/
theorem exists_affine_cover (h : L.Ample) :
    ∃ (m : ℕ) (_ : 0 < m) (d : ℕ) (s : Fin d → L.Section m),
      (⨆ i, (s i).locus) = ⊤ ∧ ∀ i, IsAffineOpen (s i).locus := by
  let : CompactSpace X := h.1
  exact L.exists_cover_of_pointwise IsAffineOpen h.2

/-- The same finite family gives affine covers in every positive
multiple of the chosen degree, by taking powers of its sections. -/
theorem exists_affine_cover_pow (h : L.Ample) :
    ∃ (m : ℕ) (_ : 0 < m) (d : ℕ) (s : Fin d → L.Section m), ∀ k : ℕ, 0 < k →
      (⨆ i, ((s i).pow k).locus) = ⊤ ∧ ∀ i, IsAffineOpen ((s i).pow k).locus := by
  obtain ⟨m, hm, d, s, hs, ha⟩ := h.exists_affine_cover
  refine ⟨m, hm, d, s, fun k hk => ?_⟩
  simpa only [Section.locus_pow _ hk] using And.intro hs ha

/-- A version with the target tensor degree specified by divisibility. -/
theorem exists_affine_cover_of_dvd (h : L.Ample) :
    ∃ (m : ℕ) (_ : 0 < m) (d : ℕ), ∀ n : ℕ, 0 < n → m ∣ n →
      ∃ s : Fin d → L.Section n, (⨆ i, (s i).locus) = ⊤ ∧ ∀ i, IsAffineOpen (s i).locus := by
  obtain ⟨m, hm, d, s, hs⟩ := h.exists_affine_cover_pow
  refine ⟨m, hm, d, ?_⟩
  rintro n hn ⟨k, rfl⟩
  exact ⟨fun i => (s i).pow k, hs k (Nat.pos_of_mul_pos_left hn)⟩

end Ample
end UniformSkoda.Polarization.Bundle
