module

public import UniformSkoda.Blowup.Generators

/-!
# Projective coordinates for a smooth centre blowup

Use one distinguished generator and its affine ratios. In the complement
of the centre the generating system consists of the single function one.
These data give a holomorphic embedding into a product in either case.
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

@[expose] def direction {I : Type} (z : I → ℂ) : Option I → ℂ
  | none => 1
  | some i => z i

theorem hol_direction {I : Type} [Fintype I] (i : Option I) :
    ContDiff ℂ ω (fun z : I → ℂ => direction z i) := by
  cases i <;> simp only [direction] <;> fun_prop

structure System (J : AnalyticManifold.IdealSheaf X) (π : AnalyticMap Y X) where
  I : Type
  [finite : Fintype I]
  e : OpenPartialHomeomorph X E
  chart : e ∈ maximalAtlas 𝓘(ℂ,E) ω X
  U : Set X
  open_U : IsOpen U
  source : U ⊆ e.source
  cutoff : Cutoff E U
  g : Option I → X → ℂ
  spans : ∀ x ∈ U, Generates J g x
  region : Set Y
  isOpen : IsOpen region
  active : ∀ y ∈ region, cutoff.ρ (π y) ≠ 0
  ratio : Y → I → ℂ
  hol : ∀ y ∈ region, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,I → ℂ) ω ratio y
  inverse : ∀ y ∈ region, HasAnalyticLeftInverseAt E (E × (I → ℂ))
    (fun z => (e (π z),ratio z)) y
  equation : ∀ y ∈ region, ∀ i, g i (π y) = g none (π y) * direction (ratio y) i

attribute [instance] System.finite

namespace System

variable (S : System J π)

abbrev Vertical := S.I → ℂ
abbrev Product := E × S.Vertical

@[expose] def read (y : Y) : S.Product := (S.e (π y),S.ratio y)
@[expose] def pivot (y : Y) : ℂ := S.g none (π y)

theorem used (hy : y ∈ S.region) : π y ∈ S.U := S.cutoff.active (S.active _ hy)
theorem mem (hy : y ∈ S.region) : π y ∈ S.e.source := S.source (S.used hy)

theorem hol_read (hy : y ∈ S.region) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,S.Product) ω S.read y :=
  ((contMDiffAt_of_mem_maximalAtlas S.chart (S.mem hy)).comp y
    (π.contMDiff y)).prodMk_space (S.hol y hy)

theorem hol_pivot (hy : y ∈ S.region) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω S.pivot y :=
  ((S.spans _ (S.used hy)).hol none).comp y (π.contMDiff y)

theorem pivot_ne (hy : y ∈ S.region) (hn : π y ∉ J.support) : S.pivot y ≠ 0 := by
  intro he
  apply hn
  rw [(S.spans _ (S.used hy)).eq_zero]
  intro i
  rw [S.equation y hy i,show S.g none (π y) = 0 from he,zero_mul]

theorem pull_coord {A : Type} {g : A → X → ℂ} (hy : y ∈ S.region)
    (hg : Generates J g (π y)) (a : A) :
    ∃ u : Option S.I → X → ℂ, (∀ i, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (u i) (π y)) ∧
      ∀ᶠ z in 𝓝 y, g a (π z) =
        S.pivot z * ∑ i, u i (π z) * direction (S.ratio z) i := by
  obtain ⟨u,hu,he⟩ := (S.spans _ (S.used hy)).combination hg a
  refine ⟨u,hu,?_⟩
  filter_upwards [S.isOpen.eventually_mem hy,π.contMDiff.continuous.continuousAt.eventually he]
    with z hz hz'
  rw [hz',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [S.equation z hz i,mul_left_comm]
  rfl

theorem divide (T : System J π) (hy : y ∈ S.region) (hy' : y ∈ T.region) :
    ∃ h : Y → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω h y ∧
      ∀ᶠ z in 𝓝 y, T.pivot z = S.pivot z * h z := by
  obtain ⟨u,hu,he⟩ := S.pull_coord hy (T.spans _ (T.used hy')) none
  refine ⟨fun z => ∑ i, u i (π z) * direction (S.ratio z) i,?_,he⟩
  have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Option S.I → ℂ) ω
      (fun z => fun i => u i (π z)) y :=
    contMDiffAt_pi_module_iff.mpr fun i => (hu i).comp y (π.contMDiff y)
  let p := fun z : (Option S.I → ℂ) × S.Vertical => ∑ i, z.1 i * direction z.2 i
  have hp : ContDiff ℂ ω p := by
    apply ContDiff.sum
    exact fun i _ => (by fun_prop : ContDiff ℂ ω (fun z : (Option S.I → ℂ) × S.Vertical =>
      z.1 i)).mul ((hol_direction i).comp contDiff_snd)
  exact hp.contDiffAt.contMDiffAt.comp y (h₁.prodMk_space (S.hol _ hy))

end System

end UniformSkoda.Blowup
