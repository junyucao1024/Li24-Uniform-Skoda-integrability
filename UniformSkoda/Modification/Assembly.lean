module

public import UniformSkoda.Modification.Positive

/-!
# Kähler potentials on the modification and domination on a compact set

Choose one coefficient for all the relatively positive patches. Retain a
full extra copy of the background. This gives the strict inequality for
every coefficient in the interval [0,1], including the reciprocal of the
ramification index.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable {E' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace Y] [ChartedSpace E' Y] {K : Background E X} {f : Y → X}

/-- Framewise domination. The uncorrected potential itself can be
pulled back. No regularity of that potential is needed beyond the disc
test and upper semicontinuity. -/
structure Dominates (K : Background E X) (L : Background E' Y) (f : Y → X) : Prop where
  hol : ∀ y ∈ L.domain, ContMDiffAt 𝓘(ℂ,E') 𝓘(ℂ,E) ω f y
  compare : ∀ W ∈ L.frames, ∃ V ∈ K.frames, MapsTo f W.domain V.domain ∧
    ∀ y ∈ W.domain, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Strict E' (fun z => W.pot z - t * V.pot (f z)) y

/-- Smoothness on a holomorphic parametrization. -/
@[expose] def SmoothAt (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [ChartedSpace E' Y] (φ : Y → ℝ) (y : Y) : Prop :=
  ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {g : G → Y} {u : G}, g u = y →
    ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E') ω g u → ContDiffAt ℝ ∞ (φ ∘ g) u

/-- Data of one relative potential, before choosing a common coefficient. -/
structure Patch (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [ChartedSpace E' Y] (K : Background E X) (f : Y → X) where
  region : Set Y
  isOpen : IsOpen region
  origin : Snc.Frame X
  mem : origin ∈ K.frames
  maps : MapsTo f region origin.domain
  rel : Y → ℝ
  continuous : ContinuousOn rel region
  smooth : ∀ y ∈ region, SmoothAt E' rel y
  ample : ∀ y ∈ region, ∃ N : ℝ, ∀ᶠ z in 𝓝 y, ∀ c ≥ N,
    Strict E' (fun w => rel w + c * origin.pot (f w)) z

namespace Patch

variable (P Q : Patch E' K f) (N : ℝ)

@[expose] def inner : Set Y := P.region ∩ interior
  {z | ∀ c ≥ N, Strict E' (fun w => P.rel w + c * P.origin.pot (f w)) z}

@[expose] def frame (hf : Continuous f) : Snc.Frame Y where
  domain := P.inner N
  isOpen := P.isOpen.inter isOpen_interior
  pot w := P.rel w + (N+1) * P.origin.pot (f w)
  continuous := (P.continuous.mono inter_subset_left).add
    (continuousOn_const.mul (P.origin.continuous.comp hf.continuousOn
      (fun _ h => P.maps h.1)))

theorem enlarged (hf : Continuous f) {y : Y} (hy : y ∈ (P.frame N hf).domain) :
    Strict E' (P.frame N hf).pot y :=
  (interior_subset hy.2) (N + 1) (by linarith)

theorem dominates (hf : Continuous f) {y : Y} (hy : y ∈ (P.frame N hf).domain)
    (t : ℝ) (ht : t ≤ 1) :
    Strict E' (fun z => (P.frame N hf).pot z - t * P.origin.pot (f z)) y := by
  have he : (fun z => (P.frame N hf).pot z - t * P.origin.pot (f z)) =
      fun z => P.rel z + (N+1-t) * P.origin.pot (f z) := by
    funext z
    rw [frame]; dsimp; ring
  rw [he]
  intro G _ _ g z h hg
  exact (interior_subset hy.2) (N+1-t) (by linarith) (f := g) h hg

theorem compatible (hf : Continuous f) {y : Y}
    (h : ContMDiffAt 𝓘(ℂ,E') 𝓘(ℂ,E) ω f y)
    (hy : y ∈ (P.frame N hf).domain ∩ (Q.frame N hf).domain)
    (ha : Agree E' P.rel Q.rel y) :
    Agree E' (P.frame N hf).pot (Q.frame N hf).pot y := by
  intro G _ _ g u e hg v
  subst y
  have hp := (P.smooth _ hy.1.1 rfl hg).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hq := (Q.smooth _ hy.2.1 rfl hg).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h₁ := (K.strict _ P.mem _ (P.maps hy.1.1) rfl
    (h.comp u hg)).1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h₂ := (K.strict _ Q.mem _ (Q.maps hy.2.1) rfl
    (h.comp u hg)).1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  refine (levi_sum_mul hp h₁ (N+1) v).trans (Eq.trans ?_ (levi_sum_mul hq h₂ (N+1) v).symm)
  rw [ha rfl hg v,K.agree _ P.mem _ Q.mem _ ⟨P.maps hy.1.1,Q.maps hy.2.1⟩ rfl
    (h.comp u hg) v]

end Patch

theorem assemble {J : Type*} (P : J → Patch E' K f)
    (hf : Continuous f) (ha : ∀ y, ContMDiffAt 𝓘(ℂ,E') 𝓘(ℂ,E) ω f y)
    (hag : ∀ i j y, y ∈ (P i).region ∩ (P j).region → Agree E' (P i).rel (P j).rel y)
    {T : Set Y} (hc : IsCompact T) (hcov : ∀ y ∈ T, ∃ i, y ∈ (P i).region) :
    ∃ L : Background E' Y, T ⊆ L.domain ∧ Dominates K L f := by
  let U (N : ℝ) := ⋃ i, (P i).inner N
  have ho : ∀ N, IsOpen (U N) :=
    fun _ => isOpen_iUnion fun i => (P i).isOpen.inter isOpen_interior
  have hm : Monotone U := by
    intro a b hab
    exact iUnion_mono fun i => inter_subset_inter_right _
      (interior_mono fun _ h c hc => h c (hab.trans hc))
  have hs : T ⊆ ⋃ N, U N := by
    intro y hy
    obtain ⟨i,hi⟩ := hcov y hy
    obtain ⟨N,hN⟩ := (P i).ample y hi
    exact mem_iUnion.mpr ⟨N,mem_iUnion.mpr ⟨i,hi,mem_interior_iff_mem_nhds.mpr hN⟩⟩
  obtain ⟨N,hN⟩ := hc.elim_directed_cover U ho hs hm.directed_le
  let L : Background E' Y := {
    frames := range fun i => (P i).frame N hf
    strict := by
      rintro _ ⟨i,rfl⟩ y hy
      exact (P i).enlarged N hf hy
    agree := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ y hy
      exact (P i).compatible (P j) N hf (ha y) hy (hag i j y ⟨hy.1.1,hy.2.1⟩) }
  refine ⟨L,?_,fun y _ => ha y,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hN hy)
    exact ⟨_,⟨i,rfl⟩,hi⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(P i).mem,fun _ h => (P i).maps h.1,
    fun _ h t _ ht => (P i).dominates N hf h t ht⟩

end UniformSkoda.Toroidal
