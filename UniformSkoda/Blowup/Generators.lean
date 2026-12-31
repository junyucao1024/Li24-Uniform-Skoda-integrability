module

public import UniformSkoda.Principal.Generator
public import UniformSkoda.Blowup.Local
public import UniformSkoda.Modification.Cutoff
public import UniformSkoda.Modification.Vertical
public import Hironaka.Manifold.BlowUp.Unique

/-!
# Changing generators of the centre ideal

Represent the generator of another row by analytic combinations of the
chosen row. The coefficients only have to be defined near the point.
The same formula will apply to the unit row away from the centre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Blowup

open Manifold IsManifold TopologicalSpace Toroidal Reduction UniformSkoda.TestFunction Principal
open scoped Manifold ContDiff

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : AnalyticManifold.{u} ℂ E} {J : AnalyticManifold.IdealSheaf X}
    {π : AnalyticMap Y X} {x : X} {y : Y} {n c : ℕ}
    {ψ : E ≃L[ℂ] (Fin n → ℂ)}

/-- Generators at every point of an open coordinate neighbourhood,
with the same analytic representatives at all its points. -/
@[expose] def Generates (J : AnalyticManifold.IdealSheaf X) {I : Type}
    (g : I → X → ℂ) (x : X) : Prop :=
  ∃ s : I → Stalk X x, J.stalkIdeal x = Ideal.span (range s) ∧
    ∀ i, stalkToGerm 𝓘(ℂ,E) ω X x (s i) = (g i : (𝓝 x).Germ ℂ)

variable {I A : Type} {g : I → X → ℂ} {h : A → X → ℂ}

theorem Generates.hol (hg : Generates J g x) (i : I) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (g i) x := by
  obtain ⟨s,_,hs⟩ := hg
  obtain ⟨u,hu,W,hw,hU⟩ := (mem_range_stalkToGerm_iff 𝓘(ℂ,E) ω X x
    (g i : (𝓝 x).Germ ℂ)).mp ⟨s i,hs i⟩
  exact (hU.contMDiffAt (W.isOpen.mem_nhds hw)).congr_of_eventuallyEq (Germ.coe_eq.mp hu)

theorem Generates.eq_zero (hg : Generates J g x) : x ∈ J.support ↔ ∀ i, g i x = 0 := by
  obtain ⟨s,hj,hs⟩ := hg
  rw [IdealSheaf.mem_support,hj]
  constructor
  · intro hn i
    by_contra h
    exact hn (top_unique ((Ideal.span_singleton_eq_top.mpr ((unit_iff (hs i)).mpr h)).ge.trans
      (Ideal.span_mono (singleton_subset_iff.mpr (mem_range_self i)))))
  · intro h he
    have hsub : Ideal.span (range s) ≤ IsLocalRing.maximalIdeal (Stalk X x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact fun hi => (unit_iff (hs i)).mp hi (h i)
    exact (IsLocalRing.maximalIdeal.isMaximal (Stalk X x)).ne_top
      (top_unique (he.ge.trans hsub))

theorem Generates.combination [Fintype I] (hg : Generates J g x)
    (hh : Generates J h x) (a : A) :
    ∃ u : I → X → ℂ, (∀ i, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (u i) x) ∧
      ∀ᶠ z in 𝓝 x, h a z = ∑ i, u i z * g i z := by
  obtain ⟨s,hj,hs⟩ := hg
  obtain ⟨t,hk,ht⟩ := hh
  have hm : t a ∈ Ideal.span (range s) := by
    rw [← hj,hk]
    exact Ideal.subset_span (mem_range_self _)
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  have hr (i : I) : ∃ u : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω u x ∧
      stalkToGerm 𝓘(ℂ,E) ω X x (c i) = (u : (𝓝 x).Germ ℂ) := by
    obtain ⟨u,hu,W,hw,hU⟩ := (mem_range_stalkToGerm_iff 𝓘(ℂ,E) ω X x
      (stalkToGerm 𝓘(ℂ,E) ω X x (c i))).mp ⟨c i,rfl⟩
    exact ⟨u,hU.contMDiffAt (W.isOpen.mem_nhds hw),hu⟩
  choose u hu hu' using hr
  refine ⟨u,hu,?_⟩
  have e : h a =ᶠ[𝓝 x] ∑ i, u i * g i := by
    apply Germ.coe_eq.mp
    rw [← ht,← hc]
    change _ = Germ.coeRingHom (𝓝 x) _
    simp only [map_sum,map_mul,hs,hu']
    rfl
  filter_upwards [e] with y hy
  simpa only [Finset.sum_apply,Pi.mul_apply] using hy

theorem generates_one (hx : x ∉ J.support) :
    Generates J (fun _ : Option Empty => fun _ => (1 : ℂ)) x := by
  refine ⟨fun _ => 1,?_,?_⟩
  · have hj : J.stalkIdeal x = ⊤ := not_ne_iff.mp hx
    rw [hj,range_const,Ideal.span_singleton_eq_top.mpr isUnit_one]
  intro i
  rw [map_one]
  exact (map_one (Germ.coeRingHom (𝓝 x))).symm

end UniformSkoda.Blowup
