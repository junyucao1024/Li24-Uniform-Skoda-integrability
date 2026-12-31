module

public import UniformSkoda.Polarization.Degrees
public import UniformSkoda.Polarization.AmpleRefine
public import UniformSkoda.Polarization.TwistedExtension

/-!
# High powers of an ample line bundle embed a complex scheme

After choosing a finite cover by trivializing affine nonvanishing
opens, each of them is realized with generating ratios in every
sufficiently high degree. The local generating families combine to
yield a single immersion into a finite projective space.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Polarization.Bundle

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι}
    (σ : X ⟶ ground) {m d : ℕ}

theorem embedding_of_generating_cover (s : Fin d → L.Section m)
    (hc : ⨆ i, (s i).locus = ⊤) (ha : ∀ i, IsAffineOpen (s i).locus)
    (hg : ∀ i, (s i).Generates σ) : Nonempty (Embedding L σ m) := by
  unfold Section.Generates at hg
  choose r t ht using hg
  exact embedding_of_generators σ s hc ha r t ht

variable [Finite ι] [QuasiSeparatedSpace X] [LocallyOfFiniteType σ]

/-- Each open in the cover is independent of the large degree. -/
theorem Ample.exists_eventual_cover (h : L.Ample) :
    ∃ (d : ℕ) (V : Fin d → X.Opens), (⨆ i, V i) = ⊤ ∧ (∀ i, IsAffineOpen (V i)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ i, ∃ s : L.Section n, s.locus = V i ∧ s.Generates σ := by
  obtain ⟨m, hm, d, s, hs, ha, hu⟩ := h.exists_trivial_cover
  refine ⟨d, fun i => (s i).locus, hs, ha, eventually_all.mpr ?_⟩
  intro i
  obtain ⟨j, hj⟩ := hu i
  obtain ⟨p, _, t, ht⟩ := (s i).exists_twist j hj
  exact Section.eventually_generates_on_locus σ hm (s i) (ha i) t ht.ge

/-- Simultaneous generating ratios in any high degree. -/
theorem Ample.eventually_generating_finite (h : L.Ample) :
    ∀ᶠ m : ℕ in atTop, ∃ (d : ℕ) (s : Fin d → L.Section m),
      (⨆ i, (s i).locus) = ⊤ ∧ (∀ i, IsAffineOpen (s i).locus) ∧
      ∀ i, (s i).Generates σ := by
  obtain ⟨d, V, hV, ha, he⟩ := h.exists_eventual_cover σ
  filter_upwards [he] with m hm
  choose s hs hg using hm
  exact ⟨d, s, (congrArg iSup (funext hs)).trans hV,
    fun i => by rw [hs]; exact ha i, hg⟩

theorem Ample.eventually_embedding_finite (h : L.Ample) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Embedding L σ m) := by
  filter_upwards [h.eventually_generating_finite σ] with m hm
  obtain ⟨d, s, hc, ha, hg⟩ := hm
  exact embedding_of_generating_cover σ s hc ha hg

end UniformSkoda.Polarization.Bundle
