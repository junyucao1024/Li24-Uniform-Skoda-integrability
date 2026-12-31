module

public import UniformSkoda.Orbifold.Transition
import UniformSkoda.Coordinates

/-!
# The complex analytic quotient atlas for Li §3.2

The separated finite base change constructed from an analytic
modification has a quotient atlas all the way across the intersections
of the central components. Each chart is a quotient of a polydisc by a
finite group of rotations, and each pair of representatives of a point
admits an equivariant biholomorphic change on invariant open sets.
Any two lifts through the same chart differ by a fixed deck element
locally, which in particular applies to compositions on triple overlaps.
Properness gives a finite such atlas covering all sufficiently small
fibres, including the central fibre.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda

open Kummer

namespace Orbifold

open Isotropy Reduction

variable {Y : Type*} [TopologicalSpace Y]

/-- Compatibility conditions for a family of finite diagonal quotient
charts. The exponents are fixed once per chart, simultaneously on all
its overlaps. -/
structure IsQuotientAtlas (A : Set (Chart Y)) (e : ∀ c ∈ A, Exponents c.p) : Prop where
  quotient : ∀ c (hc : c ∈ A),
    ∃ H : DiscQuotient (e c hc) c.q ≃ₜ ↥(c.map '' ball 0 1),
      ∀ z : Disc c.p c.q, (H ⟦z⟧).val = c.map z.val
  rigidity : ∀ (c d : Chart Y) (hd : d ∈ A) {z w w' F G},
    IsLift c d z w F → IsLift c d z w' G →
      ∃ ζ : DeckGroup (e d hd), G =ᶠ[𝓝 z] rotate ζ.val ∘ F
  transition : ∀ c (hc : c ∈ A) d (hd : d ∈ A) (z : Disc c.p c.q) (w : Disc d.p d.q),
    c.map z.val = d.map w.val →
      ∃ (T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q))
        (φ : Isotropy (e c hc) z ≃* Isotropy (e d hd) w),
        IsTransition c d z.val w.val T ∧ Slice (e c hc) z T.source ∧ Slice (e d hd) w T.target ∧
          ∀ ζ, ∀ v ∈ T.source, T (act ζ v) = act (φ ζ) (T v)

theorem IsQuotientAtlas.mono {A A' : Set (Chart Y)} {e : ∀ c ∈ A, Exponents c.p}
    (h : IsQuotientAtlas A e) (h' : A' ⊆ A) :
    IsQuotientAtlas A' (fun c hc => e c (h' hc)) where
  quotient c hc := h.quotient c (h' hc)
  rigidity c d hd := h.rigidity c d (h' hd)
  transition c hc d hd := h.transition c (h' hc) d (h' hd)

section Overlaps

variable {A : Set (Chart Y)} {e : ∀ c ∈ A, Exponents c.p}
    {c d k : Chart Y} {x : Ambient c.p c.q} {y : Ambient d.p d.q}

/-- The deck element comparing a lift with a chart change is unique.
Use the open target of the change to test the rotations on a punctured
point, even if the two germs agree at a point with stabilizer. -/
theorem IsQuotientAtlas.unique_rotation (h : IsQuotientAtlas A e) (hd : d ∈ A)
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}
    {G : Ambient c.p c.q → Ambient d.p d.q} {y' : Ambient d.p d.q}
    (ht : IsTransition c d x y T) (hg : IsLift c d x y' G) :
    ∃! ζ : DeckGroup (e d hd), G =ᶠ[𝓝 x] rotate ζ.val ∘ T := by
  obtain ⟨ζ, hζ⟩ := h.rigidity c d hd ht.isLift hg
  refine ⟨ζ, hζ, fun η hη => ?_⟩
  have hy := T.map_source ht.source
  have hs : Tendsto T.symm (𝓝 (T x)) (𝓝 x) := by
    simpa only [T.left_inv ht.source] using (T.symm.continuousAt hy).tendsto
  have he : rotate η.val =ᶠ[𝓝 (T x)] rotate ζ.val := by
    filter_upwards [hs.eventually (hη.symm.trans hζ), T.open_target.eventually_mem hy] with v hv hv'
    simpa only [Function.comp_apply, T.right_inv hv'] using hv
  obtain ⟨v, hv, hn⟩ := mem_closure_iff_nhds.mp
    (Branches.subset_closure_punctured (ht.subset_target hy)) _ he
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply Units.ext
  exact mul_right_cancel₀ (hn.2 i) (congrFun (congrArg Prod.fst hv) i)

/-- On a triple overlap, successive changes and the direct change
agree up to a unique fixed deck transformation of the last chart. -/
theorem IsQuotientAtlas.triple_overlap (h : IsQuotientAtlas A e) (hk : k ∈ A)
    {z z' : Ambient k.p k.q}
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}
    {U : OpenPartialHomeomorph (Ambient d.p d.q) (Ambient k.p k.q)}
    {V : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient k.p k.q)}
    (ht : IsTransition c d x y T) (hu : IsTransition d k y z U)
    (hv : IsTransition c k x z' V) :
    ∃! ζ : DeckGroup (e k hk), U ∘ T =ᶠ[𝓝 x] rotate ζ.val ∘ V :=
  h.unique_rotation hk hv (hu.isLift.comp ht.isLift)

end Overlaps

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
    {π : X → ℂ} (R : Ramification π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] {n : ℕ}

/-- Record the exponents coming from a presentation of the lifted chart.
This allows one choice per chart before comparing different charts. -/
private inductive Presented : (c : Chart R.Space) → Exponents c.p → Prop
  | ofKummer (a : Kummer π R.N) (ha : a.d ∈ R.atlas) :
      Presented (R.chart a ha) (R.exponents ha)

omit [NormedSpace ℂ E] [ChartedSpace E X] in
private theorem presented_quotient {c : Chart R.Space} {e : Exponents c.p}
    (hc : Presented R c e) :
    ∃ H : DiscQuotient e c.q ≃ₜ ↥(c.map '' ball 0 1),
      ∀ z : Disc c.p c.q, (H ⟦z⟧).val = c.map z.val := by
  cases hc with
  | ofKummer a ha => exact R.chart_quotient a ha

omit [NormedSpace ℂ E] [ChartedSpace E X] in
private theorem presented_rigidity {c d : Chart R.Space} {e : Exponents d.p}
    (hd : Presented R d e) {z w w' F G}
    (hf : IsLift c d z w F) (hg : IsLift c d z w' G) :
    ∃ ζ : DeckGroup e, G =ᶠ[𝓝 z] rotate ζ.val ∘ F := by
  cases hd with
  | ofKummer b hb =>
    refine lifts_differ_by_rotation R (a := b) hb hf.analytic hg.analytic ?_
    filter_upwards [hf.maps, hg.maps] with v hv hv'
    exact ⟨hv.2.1, hv'.2.1, hv.2.2.symm.trans hv'.2.2⟩

private theorem presented_transition (h : ∀ a ∈ R.atlas, AnalyticChart E n a)
    {c d : Chart R.Space} {e : Exponents c.p} {e' : Exponents d.p}
    (hc : Presented R c e) (hd : Presented R d e') (z : Disc c.p c.q) (w : Disc d.p d.q)
    (he : c.map z.val = d.map w.val) :
    ∃ (T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q))
      (φ : Isotropy e z ≃* Isotropy e' w), IsTransition c d z.val w.val T ∧
      Slice e z T.source ∧ Slice e' w T.target ∧
      ∀ ζ, ∀ v ∈ T.source, T (act ζ v) = act (φ ζ) (T v) := by
  cases hc with
  | ofKummer a ha =>
    cases hd with
    | ofKummer b hb =>
      obtain ⟨F, hf⟩ := exists_lift R (a := a) (b := b) h ha hb z.property w.property he
      obtain ⟨G, hg, hgf, hfg⟩ := exists_inverse R (a := a) (b := b) h ha hb hf
      obtain ⟨φ, hφ⟩ := lift_isotropy_equiv R (a := a) (b := b) ha hb hf hg hgf hfg
      obtain ⟨T, hT⟩ := transition_of_germs hf hg hgf hfg φ hφ
      exact ⟨T, φ, hT⟩

/-- The explicit Kummer charts of an analytic monomial atlas form a
complex analytic quotient atlas, including at crossings. -/
theorem analytic_quotient_atlas (h : ∀ a ∈ R.atlas, AnalyticChart E n a) :
    ∃ e, IsQuotientAtlas R.charts e := by
  have hp (c) (hc : c ∈ R.charts) : ∃ e, Presented R c e := by
    obtain ⟨a, ha, rfl⟩ := hc
    exact ⟨R.exponents ha, .ofKummer a ha⟩
  choose e he using hp
  exact ⟨e, fun c hc => presented_quotient R (he c hc),
    fun _ d hd => presented_rigidity R (he d hd),
    fun c hc d hd => presented_transition R h (he c hc) (he d hd)⟩

end Orbifold

namespace Reduction.Modification.Uniformization

open Orbifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold ℂ E} {S : Set M} {t : M → ℂ}
    {B : Modification M S t n} (L : B.Uniformization)

/-- The quotient atlas is obtained from the analytic modification
without any hypotheses on the crossings. -/
theorem analytic_quotient_atlas : ∃ e, IsQuotientAtlas L.model.atlas e := by
  rw [L.atlas_eq]
  exact Orbifold.analytic_quotient_atlas L.R L.analytic

/-- Every pair of representatives of the same point admits a local
biholomorphic change of coordinates, also on the crossing locus. -/
theorem exists_chart_transition {c d : Chart L.R.Space}
    (hc : c ∈ L.model.atlas) (hd : d ∈ L.model.atlas)
    {z : Ambient c.p c.q} {w : Ambient d.p d.q} (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : c.map z = d.map w) : ∃ T, IsTransition c d z w T := by
  obtain ⟨_, ha⟩ := L.analytic_quotient_atlas
  obtain ⟨T, _, hT, _⟩ := ha.transition c hc d hd ⟨z, hz⟩ ⟨w, hw⟩ he
  exact ⟨T, hT⟩

/-- One finite family of compatible quotient charts covers a whole
neighbourhood of the central fibre over the base. -/
theorem finite_analytic_quotient_atlas :
    ∃ A : Finset (Chart L.R.Space), (↑A : Set (Chart L.R.Space)) ⊆ L.model.atlas ∧
      (∃ e, IsQuotientAtlas (↑A : Set (Chart L.R.Space)) e) ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), L.model.fibre u ⊆ ⋃ c ∈ A, c.map '' ball 0 1 := by
  obtain ⟨_, ha⟩ := L.analytic_quotient_atlas
  obtain ⟨A, hA, hc⟩ := L.model.finite_atlas
  have hsub : (↑A : Set (Chart L.R.Space)) ⊆ L.model.atlas := fun c h => hA c h
  refine ⟨A, hsub, ⟨_, ha.mono hsub⟩, L.model.eventually_subset_of_central ?_ ?_⟩
  · exact isOpen_iUnion fun c => isOpen_iUnion fun _ => c.opens _ isOpen_ball (Subset.refl _)
  · exact hc.trans (iUnion₂_mono fun c _ =>
      c.small_subset_core.trans (image_mono c.coreDomain_subset))

end Reduction.Modification.Uniformization

end UniformSkoda

namespace UniformSkoda.Reduction.Projective.AlgebraicFamily

open KaehlerDifferential Orbifold UniformSkoda.Paper

variable {n d k : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    (F : AlgebraicFamily s d k) (A : CurveChart s)

/-- Starting with the projective family, obtain a proper ramified
model with a finite complex analytic quotient atlas near zero. Its
central equation upstairs is a reduced coordinate product. The two
projective parametrizations are holomorphic across the crossing locus. -/
theorem exists_analytic_quotient_model
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hconn : ∀ q, IsConnected (F.fibre q)) :
    ∃ B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1),
      ∃ L : B.Uniformization, ∃ H : L.Punctured ≃ₜ F.puncturedBaseChange A L.R.N,
        (∀ x, (H x).val = (L.model.π x.val, point (L.map x.val).val)) ∧
        (∀ K : Set ℂ, IsCompact K → MapsTo (fun τ : ℂ => τ ^ L.R.N) K A.U →
          IsCompact (L.model.π ⁻¹' K)) ∧
        ∃ C : Finset (Chart L.R.Space), (↑C : Set (Chart L.R.Space)) ⊆ L.model.atlas ∧
          (∃ e, IsQuotientAtlas (↑C : Set (Chart L.R.Space)) e) ∧
          (∀ᶠ u in 𝓝 (0 : ℂ), L.model.fibre u ⊆ ⋃ c ∈ C, c.map '' ball 0 1) ∧
          ∀ c ∈ C, c.p + c.q = n ∧ ∀ z ∈ ball 0 1,
            L.model.π (c.map z) = c.a * ∏ j, z.1 j ∧
            ∀ i : Fin d, point (L.map (c.map z)).val ∈ patch i →
              AnalyticAt ℂ (fun w => directAffine i (L.map (c.map w)).val.val) z ∧
              AnalyticAt ℂ (fun w =>
                directAffine i (L.model.π (c.map w), point (L.map (c.map w)).val)) z := by
  obtain ⟨B, L, H, hH, hp, _⟩ := F.exists_holomorphic_ramified_model A hs hr hconn
  obtain ⟨C, hc, he, hcov⟩ := L.finite_analytic_quotient_atlas
  refine ⟨B, L, H, hH, hp, C, hc, he, hcov, ?_⟩
  intro c h
  have hm := hc (show c ∈ (↑C : Set (Chart L.R.Space)) from h)
  refine ⟨Nat.succ.inj (L.chart_dimension c hm), fun z hz => ?_⟩
  exact ⟨L.model.equation c hm z hz, fun _ hi => F.analyticAt_model_chart A L c hm hz hi⟩

end UniformSkoda.Reduction.Projective.AlgebraicFamily
