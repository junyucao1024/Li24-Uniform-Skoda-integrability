module

public import UniformSkoda.Modification.Puncture
public import UniformSkoda.Descent.Estimate

/-!
# From a labelled principalization to a smooth reduced family

Apply the lattice subdivision to the actual multiplicities. On the open
neighbourhood carrying the new Kähler metric the projection to the
original family has all the properties needed by the graph argument.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric Reduction Toroidal
open scoped Topology ENNReal Manifold ContDiff

universe u v

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n N : ℕ}
    {G : Type v} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {M : AnalyticManifold.{u} ℂ G} {U : Set M} {t : M → ℂ}
    {F : X → U} {S : Ground E X I (n+1)}

/-- The geometry of the first, possibly nonreduced, modification. -/
structure Resolution (S : Ground E X I (n+1)) (M : AnalyticManifold.{u} ℂ G) {U : Set M}
    (t : M → ℂ) (F : X → U) : Prop where
  hol : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G) ω (Subtype.val ∘ F)
  comm : ∀ x, t (F x) = S.π x
  inverse : ∀ x, S.π x ≠ 0 → HasAnalyticLeftInverseAt E G (Subtype.val ∘ F) x
  bij : ∀ s, s ≠ 0 → BijOn F (S.fibre s) ((fun y : U => t y) ⁻¹' {s})

namespace Resolution

variable [Fintype I] (h : Resolution S M t F) (R : S.Prepared) (D : Cells S.weight N)
    (hd : D.Reduced)

include h in
theorem cover (ht : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ) ω t) :
    letI := R.atlas.charted D
    letI := R.atlas.manifold D
    Cover (R.reduced D hd).family M t N (F ∘ R.frames.down D ∘ Subtype.val) := by
  let := R.atlas.charted D
  let := R.atlas.manifold D
  let L := R.lift D
  let p := R.frames.down D
  have hπ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ω R.frames.π := by
    have hh : R.frames.π = t ∘ Subtype.val ∘ F := funext fun x => (h.comm x).symm
    rw [hh]
    exact ht.comp h.hol
  have hp : ContMDiff 𝓘(ℂ,Disc (n+1)) 𝓘(ℂ,E) ω p := R.link.hol_down D
  have he (x) : S.π (p x) = L.π x ^ N := R.frames.commutes D x
  have hmap {s : ℂ} {x : R.frames.Space D} (hx : L.π x = s) : p x ∈ S.fibre (s ^ N) :=
    (he x).trans (congrArg (· ^ N) hx)
  refine ⟨D.pos,h.hol.comp (hp.comp contMDiff_subtypeVal),
    fun x => (h.comm _).trans (he x.val),?_,?_,?_⟩
  · intro x hx
    have hn : L.π x.val ≠ 0 := hx
    have hi := h.inverse _ ((he _).trans_ne (pow_ne_zero _ hn))
    have hi' := R.link.left_inverse D (q := x.val) hπ hn
    exact (hi.comp hi' (hp _).continuousAt).comp (left_inverse_open x) continuousAt_subtypeVal
  · intro s hs x hx y hy heq
    exact Subtype.ext (R.frames.down_inj D hs hx hy
      ((h.bij _ (pow_ne_zero N hs)).injOn (hmap (x := x.val) hx) (hmap (x := y.val) hy) heq))
  · filter_upwards [self_mem_nhdsWithin,R.onto D,L.stays] with s hs ho hstay
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (h.bij _ (pow_ne_zero N hs)).surjOn hy
    rw [← ho] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨⟨z,hstay hz⟩,hz,rfl⟩

theorem pullback {A : FSFamily U}
    (hp : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ u, A.Normalized s u →
      S.K.Normalized (S.fibre s) s (u ∘ F)) :
    letI := R.atlas.charted D
    letI := R.atlas.manifold D
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, A.Normalized (τ ^ N) u →
      (R.reduced D hd).family.Normalized τ (u ∘ F ∘ R.frames.down D ∘ Subtype.val) := by
  let := R.atlas.charted D
  let := R.atlas.manifold D
  filter_upwards [(tendsto_pow_punctured D.pos).eventually hp,R.pullback D,
    (R.reduced D hd).normalized] with τ h₁ h₂ h₃
  exact fun u hu => h₃ _ (h₂ _ (h₁ u hu))

variable [MeasurableSpace U] [BorelSpace U]

include h in
theorem estimate (B : Modification M U t (n+1)) (A : FSFamily U)
    (Ω : CanonicalForm M U t (n+1)) (ht : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ) ω t)
    (hA : A.π = fun y : U => t y)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : U => t y) ⁻¹' closedBall 0 ρ))
    (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (A.fibre s).Nonempty)
    (hn : S.Normal)
    (hpull : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ u, A.Normalized s u →
      S.K.Normalized (S.fibre s) s (u ∘ F)) :
    Ω.Estimate A := by
  obtain ⟨R⟩ := S.prepare hn
  obtain ⟨N,D,hd⟩ := S.weight.semistable_cells
  let := R.atlas.charted D
  let := R.atlas.manifold D
  let := Fintype.ofFinite (R.frames.Label D)
  exact (h.cover R D hd ht).estimate B A Ω ht hA hp hne
    (R.reduced D hd).kahler (pullback R D hd hpull)

end Resolution

end UniformSkoda.Descent
