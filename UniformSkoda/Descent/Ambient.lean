module

public import UniformSkoda.Blowup.Labelled
public import UniformSkoda.Reduction.ProjectiveModel
public import UniformSkoda.Examples.ConicKahlerPullback

/-!
# Projective and base Kähler potentials on the smooth ambient manifold

Add the squared norm of the base parameter. It is constant on a fibre,
and makes the product metric strictly positive even in the parameter
direction before either resolution.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open Manifold IsManifold TopologicalSpace Reduction Reduction.Projective
open Toroidal hiding Vec
open UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {U : Opens ℂ} {d k n c m : ℕ} {i j : Fin d} {x : bundle U d}

@[expose] def readCoords (i : Fin d) (u : ℂ × Vec d) := Function.update u.2 i u.1

theorem hol_readCoords (i : Fin d) : ContDiff ℂ ω (readCoords i) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [readCoords,Function.update_self]
    exact contDiff_fst
  simp only [readCoords,Function.update_of_ne h]
  fun_prop

@[expose] def both (i : Fin d) (x : bundle U d) : ℂ × Vec d := (parameter x,lift i (point x))

theorem hol_lift (hx : point x ∈ patch i) :
    ContMDiffAt 𝓘(ℂ,Vec d) 𝓘(ℂ,Vec d) ω (lift i ∘ point) x :=
  (contMDiffOn_homogeneousLift U i).contMDiffAt ((affineOpen U i).isOpen.mem_nhds hx)

theorem left_inverse_both (hx : point x ∈ patch i) :
    HasAnalyticLeftInverseAt (Vec d) (ℂ × Vec d) (both i) x := by
  let M : AnalyticManifold ℂ (Vec d) := { carrier := Total d }
  obtain ⟨g,hg,he⟩ := HasAnalyticLeftInverseAt.of_localDiffeomorph
    (isLocalDiffeomorph_inclusion M (Projective.over U d) x)
  let k := (affine i).symm ∘ readCoords i
  have hk : ∀ᶠ z in 𝓝 x, k (both i z) = z.val := by
    filter_upwards [(affineOpen U i).isOpen.eventually_mem hx] with z hz
    exact (affine i).left_inv hz
  refine ⟨g ∘ k,?_,?_⟩
  · refine hg.comp_of_eq ?_ hk.self_of_nhds
    exact (contMDiffAt_symm_of_mem_maximalAtlas (affine_mem i)
      ((affine i).map_source hx)).comp (both i x) (hol_readCoords i).contDiffAt.contMDiffAt
  filter_upwards [hk,he] with z hz hz'
  exact (congrArg g hz).trans hz'

@[expose] def ambientFrame (U : Opens ℂ) (m : ℕ) (i : Fin d) :
    Snc.Frame (bundle U d) where
  domain := affineOpen U i
  isOpen := (affineOpen U i).isOpen
  pot x := fsPotential m (lift i (point x)) + ‖parameter x‖ ^ 2
  continuous := (continuousOn_fsPotential
    (contMDiffOn_homogeneousLift U i).continuousOn (fun _ hx => lift_ne_zero hx) m).add
    ((contMDiff_parameter U d).continuous.norm.pow 2).continuousOn

theorem strict_frame (hm : 0 < m) (hx : point x ∈ patch i) :
    Strict (Vec d) (ambientFrame U m i).pot x := by
  intro H _ _ g z e hg
  subst x
  have hf := contMDiffAt_iff_contDiffAt.mp ((hol_lift hx).comp z hg)
  have ht := contMDiffAt_iff_contDiffAt.mp (((contMDiff_parameter U d) _).comp z hg)
  have hn := lift_ne_zero hx
  refine ⟨(contDiffAt_fsWithBase m hf ht hn).of_le (by simp),?_,?_⟩
  · intro v
    change 0 ≤ levi (fsWithBase m ((lift i ∘ point) ∘ g) (parameter ∘ g)) z v
    rw [levi_fsWithBase m (hf.of_le (by simp)) (ht.of_le (by simp)) hn]
    exact add_nonneg (levi_fsPotential_nonneg _ hn _) (by positivity)
  intro he v hv
  obtain ⟨k,hk,h⟩ := left_inverse_both hx
  have ha : ContMDiffAt 𝓘(ℂ,Vec d) 𝓘(ℂ,ℂ × Vec d) ω (both i) (g z) :=
    (contMDiff_parameter U d _).prodMk_space (hol_lift hx)
  exact levi_fsWithBase_pos hm (hf.of_le (by simp)) (ht.of_le (by simp)) i
    ((hg.continuousAt.eventually ((affineOpen U i).isOpen.eventually_mem hx)).mono
      fun _ h' => lift_self h') (Embedded.injective_param hg he ha hk h) hv

theorem agree_frame (m : ℕ) (hi : point x ∈ patch i) (hj : point x ∈ patch j) :
    Agree (Vec d) (ambientFrame U m i).pot (ambientFrame U m j).pot x := by
  intro H _ _ g z e hg v
  subst x
  let f := (lift i ∘ point) ∘ g
  let a := fun y => (f y j)⁻¹
  have hf := contMDiffAt_iff_contDiffAt.mp ((hol_lift hi).comp z hg)
  have ht := contMDiffAt_iff_contDiffAt.mp (((contMDiff_parameter U d) _).comp z hg)
  have hn : f z j ≠ 0 := (lift_ne_zero_iff hi).mpr hj
  have ha : AnalyticAt ℂ a z :=
    ((contDiff_apply ℂ _ j).contDiffAt.comp z hf).analyticAt.inv hn
  have he : ∀ᶠ y in 𝓝 z, lift j (point (g y)) = a y • f y :=
    (hg.continuousAt.eventually ((affineOpen U i).isOpen.eventually_mem hi)).mono
      fun _ h => change_lift j h
  exact (levi_fsWithBase_smul m (hf.of_le (by simp)) (ht.of_le (by simp))
    (lift_ne_zero hi) ha (inv_ne_zero hn) he v).symm

@[expose] def ambient (U : Opens ℂ) (d : ℕ) (hm : 0 < m) :
    Background (Vec d) (bundle U d) where
  frames := range (ambientFrame U m (d := d))
  strict := by
    rintro _ ⟨i,rfl⟩ x hx
    exact strict_frame hm hx
  agree := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ x hx
    exact agree_frame m hx.1 hx.2

theorem ambient_covers (hm : 0 < m) (x : bundle U d) : x ∈ (ambient U d hm).domain := by
  obtain ⟨i,hi⟩ := Projective.cover (point x)
  exact ⟨ambientFrame U m i,mem_range_self _,hi⟩

end UniformSkoda.Descent
