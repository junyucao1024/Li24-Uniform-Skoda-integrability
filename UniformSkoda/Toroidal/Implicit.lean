module

public import UniformSkoda.Toroidal.Rank
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Implicit coordinates with distinguished boundary parameters
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open scoped ContDiff

abbrev Disc (d : ℕ) := Fin d → ℂ

namespace Implicit

variable {Z F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

abbrev Kernel (L : Z →L[ℂ] F) := ↥(LinearMap.ker L.toLinearMap)

omit [FiniteDimensional ℂ F] in
theorem rank_eq (L : Z →L[ℂ] F) (h : Function.Surjective L) :
    Module.finrank ℂ Z = Module.finrank ℂ F + Module.finrank ℂ (Kernel L) := by
  have he := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at he
  exact he.symm

theorem complete_map (L : Z →L[ℂ] F) (h : Function.Surjective L) :
    ∃ P : Z →L[ℂ] Kernel L, ∃ A : Z ≃L[ℂ] F × Kernel L, L.prod P = A.toContinuousLinearMap := by
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨p,hp⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let P := p.toContinuousLinearMap
  let T := (L.prod P).toLinearMap
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro z hz
    have he : (L z,P z) = 0 := hz
    let u : K := ⟨z,congrArg Prod.fst he⟩
    have hu : p z = u := LinearMap.congr_fun hp u
    exact congrArg Subtype.val (show u = 0 from hu.symm.trans (congrArg Prod.snd he))
  have he : Module.finrank ℂ Z = Module.finrank ℂ (F × Kernel L) := by
    rw [Module.finrank_prod,rank_eq L h]
  exact ⟨P,(LinearEquiv.ofInjectiveOfFinrankEq T hi he).toContinuousLinearEquiv,rfl⟩

theorem inverse {g : Z → F} {x : Z} (hg : AnalyticAt ℂ g x) (h₀ : g x = 0)
    (h : Function.Surjective (fderiv ℂ g x)) :
    ∃ (a : Z → Kernel (fderiv ℂ g x)) (v : F × Kernel (fderiv ℂ g x) → Z),
      AnalyticAt ℂ a x ∧ a x = 0 ∧ AnalyticAt ℂ v 0 ∧ v 0 = x ∧
      (∀ᶠ y in 𝓝 x, v (g y, a y) = y) ∧
      ∀ᶠ u in 𝓝 0, (g (v u), a (v u)) = u := by
  have := FiniteDimensional.completeSpace ℂ Z
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨P,A,he⟩ := complete_map _ h
  let a := fun y => P y - P x
  let G := fun y => (g y,a y)
  have hG : G x = 0 := Prod.ext h₀ (sub_self _)
  have ha : ContDiffAt ℂ ω a x := P.contDiff.contDiffAt.sub contDiffAt_const
  have hd : HasFDerivAt G A.toContinuousLinearMap x := by
    rw [← he]
    exact hg.differentiableAt.hasFDerivAt.prodMk (P.hasFDerivAt.sub_const _)
  have hc : ContDiffAt ℂ ω G x := hg.contDiffAt.prodMk ha
  let v := hc.localInverse hd (by simp)
  have hs := hc.hasStrictFDerivAt hd (by simp)
  refine ⟨a,v,ha.analyticAt,sub_self _,?_,?_,hs.eventually_left_inverse,?_⟩
  · rw [← hG]; exact (hc.to_localInverse hd (by simp)).analyticAt
  · rw [← hG]; exact hs.localInverse_apply_image
  rw [← hG]
  exact hs.eventually_right_inverse

variable {J : Type*} [Fintype J] {d : ℕ}

/-- Arrange the distinguished coordinates first, with any linear
coordinates on the remaining kernel. -/
theorem coordinate_equiv (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (h : Fintype.card J + Module.finrank ℂ K = d) :
    ∃ (e : ((J → ℂ) × K) ≃L[ℂ] Disc d) (ι : J ↪ Fin d),
      ∀ z i, e z (ι i) = z.1 i := by
  let n := Module.finrank ℂ K
  let σ : J ⊕ Fin n ≃ Fin d := Fintype.equivOfCardEq (by simp [n,h])
  let p := LinearEquiv.prodCongr (LinearEquiv.refl ℂ (J → ℂ))
    (Module.finBasis ℂ K).equivFun
  let q := (LinearEquiv.sumPiEquivProdPi ℂ J (Fin n) (fun _ => ℂ)).symm
  let e := ((p.trans q).trans (LinearEquiv.funCongrLeft ℂ ℂ σ.symm)).toContinuousLinearEquiv
  refine ⟨e,⟨fun i => σ (.inl i),σ.injective.comp Sum.inl_injective⟩,fun z i => ?_⟩
  change q (p z) (σ.symm (σ (.inl i))) = _
  rw [σ.symm_apply_apply]
  rfl

/-- A local parametrization of the zero locus of the first block. The
second block is retained verbatim among its coordinates. -/
structure Param (g : Z → F × (J → ℂ)) (x : Z) (d : ℕ) where
  chart : Z → Disc d
  inverse : Disc d → Z
  index : J ↪ Fin d
  hol : AnalyticAt ℂ chart x
  atCentre : chart x = 0
  invHol : AnalyticAt ℂ inverse 0
  fromCentre : inverse 0 = x
  left : ∀ᶠ y in 𝓝 x, (g y).1 = 0 → inverse (chart y) = y
  right : ∀ᶠ u in 𝓝 0, (g (inverse u)).1 = 0 ∧ chart (inverse u) = u
  coordinate : ∀ z i, chart z (index i) = (g z).2 i

theorem exists_param {g : Z → F × (J → ℂ)} {x : Z} (hg : AnalyticAt ℂ g x)
    (h₀ : g x = 0) (h : Function.Surjective (fderiv ℂ g x))
    (hd : Module.finrank ℂ Z = Module.finrank ℂ F + d) : Nonempty (Param g x d) := by
  have := FiniteDimensional.completeSpace ℂ F
  let L := fderiv ℂ g x
  have he : Fintype.card J + Module.finrank ℂ (Kernel L) = d := by
    have hr := rank_eq L h
    rw [Module.finrank_prod,Module.finrank_pi] at hr
    omega
  obtain ⟨e,ι,hι⟩ := coordinate_equiv _ he
  obtain ⟨a,v,ha,hax,hv,hv0,hl,hr⟩ := inverse hg h₀ h
  let i := fun z => e ((g z).2,a z)
  let b := fun u => (((0 : F),(e.symm u).1), (e.symm u).2)
  have hb : b 0 = 0 := by simp [b]
  have hc : ContDiff ℂ ω b := by unfold b; fun_prop
  refine ⟨⟨i,v ∘ b,ι,?_,?_,?_,?_,?_,?_,fun _ _ => hι _ _⟩⟩
  · exact (e.analyticAt _).comp ((analyticAt_snd.comp hg).prod ha)
  · simp [i,h₀,hax]
  · exact hv.comp_of_eq hc.contDiffAt.analyticAt hb
  · rw [Function.comp_apply,hb,hv0]
  · filter_upwards [hl] with z hz
    intro he
    have hb' : b (i z) = (g z,a z) := by simp [b,i,← he]
    rw [Function.comp_apply,hb',hz]
  have hb' : Tendsto b (𝓝 0) (𝓝 0) := hb ▸ hc.continuous.continuousAt.tendsto
  filter_upwards [hb'.eventually hr] with u hu
  have hf := congrArg (fun q => q.1.1) hu
  have hs := congrArg (fun q => (q.1.2,q.2)) hu
  refine ⟨hf,?_⟩
  change e ((g (v (b u))).2,a (v (b u))) = u
  exact (congrArg e hs).trans (e.apply_symm_apply u)

end Implicit

end UniformSkoda.Toroidal
