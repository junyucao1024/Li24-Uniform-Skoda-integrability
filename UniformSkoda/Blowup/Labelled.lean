module

public import UniformSkoda.Blowup.Succession
public import UniformSkoda.Reduction.Modification

/-!
# A weighted model carrying both branch labels and a dominating metric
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
variable {M : AnalyticManifold.{u} ℂ E} {U : Set M} {t : M → ℂ} {d : ℕ}

theorem monomial {I : Type*} {C : I → Set X} {m : I → ℕ} {p : X → ℂ}
    (h : Adapted X d p C m x) (hx : p x = 0) : MonomialAt E d p x := by
  obtain ⟨φ,e,he,hx',s,l,a,_,ha,hn,hg⟩ := h
  let β (i : Fin d) := if hi : i ∈ s then m (l ⟨i,hi⟩) else 0
  apply centered_monomial_chart φ e he hx' hx β a ha hn
  filter_upwards [hg] with y hy
  rw [hy.1,← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)]
  have hh : (∏ i : {j // ¬j ∈ s}, φ (e y) i.val ^ β i.val) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [β,i.property]
  rw [hh,mul_one]
  apply congrArg (a y * ·)
  apply Finset.prod_congr (by ext; simp)
  intro i _
  simp [β,i.property]

structure Labelled (B : Modification M U t d) : Prop where
  metric : Liftable (Disc d) E (Subtype.val ∘ B.f)
  labels : ∃ (I : Type u) (C : I → Set B.X) (m : I → ℕ),
    ∀ x, B.π x = 0 → Adapted B.X d B.π C m x

/-- Label and dominate on the very same principalization. A compact
subset of the smooth strict transform suffices for the choice of labels. -/
theorem principalize {Z : AnalyticManifold.{u} ℂ (Disc d)} {g : Z → M}
    (ht : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ω t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : U => t y) ⁻¹' Metric.closedBall 0 ρ))
    (hg : ContMDiff 𝓘(ℂ,Disc d) 𝓘(ℂ,E) ω g) (hpr : IsProperMap g)
    (hr : ∀ z, g z ∈ U) (hd : Dense {z | t (g z) ≠ 0})
    (hb : BijOn g {z | t (g z) ≠ 0} (U \ {x | t x = 0}))
    (hi : ∀ z, t (g z) ≠ 0 → HasAnalyticLeftInverseAt (Disc d) E g z)
    (hl : Liftable (Disc d) E g) : ∃ B : Modification M U t d, Labelled B := by
  let φ := ContinuousLinearEquiv.refl ℂ (Disc d)
  obtain ⟨P,I,hP,hiso,hgen⟩ := exists_principal_succession φ (ht.comp hg) hd
  obtain ⟨ρ,hρ,hk⟩ := hp
  let K : Compacts Z := ⟨_,hpr.isCompact_preimage (hk.image continuous_subtypeVal)⟩
  obtain ⟨ι,C,m,hc⟩ := labelled P K φ hP (π := t ∘ g) hgen
  let f (x : P.space) : U := ⟨g (P.map x),hr _⟩
  have hc' (x : P.space) (hx : t (f x) = 0) :
      Adapted P.space d (t ∘ Subtype.val ∘ f) C m x := by
    apply hc
    refine ⟨f x,?_,rfl⟩
    change t (f x) ∈ Metric.closedBall 0 ρ
    rw [hx]
    exact Metric.mem_closedBall_self hρ.le
  have hbij : BijOn (g ∘ P.map) {x | t (f x) ≠ 0} (U \ {x | t x = 0}) :=
    hb.comp hiso.2
  have hbij' : BijOn f {x | t (f x) ≠ 0} {y : U | t y ≠ 0} := by
    refine ⟨fun _ h => h,fun _ h₁ _ h₂ he => hbij.injOn h₁ h₂ (congrArg Subtype.val he),?_⟩
    intro y hy
    obtain ⟨x,hx,e⟩ := hbij.surjOn (show y.val ∈ U \ {x | t x = 0} from ⟨y.property,hy⟩)
    exact ⟨x,hx,Subtype.ext e⟩
  have hi' (x : P.space) (hx : t (f x) ≠ 0) :
      HasAnalyticLeftInverseAt (Disc d) E (Subtype.val ∘ f) x :=
    (hi _ hx).comp (f := P.map) (HasAnalyticLeftInverseAt.of_localDiffeomorph
      (hiso.1 ⟨x,hx⟩)) P.map.contMDiff.continuous.continuousAt
  exact ⟨⟨P.space,f,hg.comp P.map.contMDiff,hpr.comp hP.isProperMap,hbij',hi',
    fun x hx => monomial (hc' x hx) hx⟩,hl.comp (extension P) P.map.contMDiff.continuous,
    ι,C,m,hc'⟩

theorem of_equations (ψ : E ≃L[ℂ] (Fin n → ℂ)) (ht : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ω t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : U => t y) ⁻¹' Metric.closedBall 0 ρ))
    (hd : n - c = d) (J : AnalyticManifold.IdealSheaf M) (hJ : J.support = U)
    (hreg : U \ {x | t x = 0} ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (U \ {x | t x = 0}) c) :
    ∃ B : Modification M U t d, Labelled B := by
  subst U d
  obtain ⟨A,Y,hY,_,hg,hpr,hr,hD,hb,hi⟩ := exists_smooth_factorization ψ ht J hreg had
  apply principalize ht hp hg hpr _ hD hb hi (strict_transform A hY)
  intro z
  exact closure_minimal sdiff_subset J.isClosed_support (hr ▸ mem_range_self z)

end UniformSkoda.Blowup
