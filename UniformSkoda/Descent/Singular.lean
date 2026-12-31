module

public import UniformSkoda.Descent.Ambient
public import UniformSkoda.Modification.Pullback
public import UniformSkoda.Forms.FSPoleLog

/-!
# The original normalized singular potentials on the ambient bundle

Test only on discs with image in the original fibre. The auxiliary
extension off the support is never evaluated on such a disc. The base
term contributes a constant, also for discs lying in the pole set.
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

open PshLines InnerProductSpace

variable {D : Equations U d k} {hm : 0 < m} {s : ℂ} {u : D.zeroLocus → EReal}

theorem original_disc (hu : (D.fsFamily m hm).Normalized s u)
    {Ω : Set ℂ} (ho : IsOpen Ω) {g : ℂ → D.zeroLocus} (hg : ContinuousOn g Ω)
    (ha : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,Vec d) ω (Subtype.val ∘ g) Ω)
    (hs : MapsTo g Ω ((D.fsFamily m hm).fibre s))
    (hi : ∀ z ∈ Ω, point (g z).val ∈ patch i) :
    CircleSubmeanOn (fun z => u (g z) +
      (((ambientFrame U m i).pot (g z).val / logLength s : ℝ) : EReal)) Ω := by
  let v := fun z => lift i (point (g z).val)
  have hv : (D.fsFamily m hm).DiscLift g Ω v := by
    refine ⟨?_,fun _ hz => ⟨lift_ne_zero (hi _ hz),mk_lift (hi _ hz)⟩⟩
    intro z hz
    have hv := (hol_lift (hi _ hz)).comp z (ha.contMDiffAt (ho.mem_nhds hz))
    exact (contMDiffAt_iff_contDiffAt.mp hv).analyticAt.differentiableAt.differentiableWithinAt
  have hp := hu.discNormalized.psh ho hg hs hv
  apply CircleSubmeanOn.congr (circleSubmeanOn_of_psh
    (hp.add_harmonic (harmonicOnNhd_const (‖s‖ ^ 2 / logLength s))))
  intro z hz
  have he : parameter (g z).val = s := hs hz
  simp only [ambientFrame,he,add_div,EReal.coe_add,add_assoc]
  rfl

theorem ambient_normalized (hu : (D.fsFamily m hm).Normalized s u) :
    (ambient U d hm).Normalized (Subtype.val '' (D.fsFamily m hm).fibre s) s
      (Function.extend Subtype.val u 0) := by
  let v := Function.extend Subtype.val u 0
  have hv (x) : v x.val = u x := Subtype.val_injective.extend_apply u 0 x
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ b hb
    change v x.val < b at hb
    rw [hv] at hb
    change ∀ᶠ y in 𝓝[Subtype.val '' (D.fsFamily m hm).fibre s] x.val, v y < b
    rw [← Topology.IsInducing.subtypeVal.map_nhdsWithin_eq,eventually_map]
    simpa only [hv] using hu.1 x hx b hb
  · rw [← image_comp,show v ∘ Subtype.val = u from funext hv,hu.2.1]
  rintro _ ⟨i,rfl⟩ Ω ho f hf hmap
  by_cases hn : Ω.Nonempty
  swap
  · exact fun z _ hr h => (hn ⟨z,h (Metric.mem_closedBall_self hr.le)⟩).elim
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,_,_⟩ := (hmap hz).1
  have hh (z) (hz : z ∈ Ω) : ∃ x ∈ (D.fsFamily m hm).fibre s, x.val = f z :=
    (hmap hz).1
  let g (z) := if h : z ∈ Ω then (hh z h).choose else x
  have he : EqOn (Subtype.val ∘ g) f Ω := by
    intro z hz
    simp only [Function.comp_apply,g,dite_eq_left hz]
    exact (hh z hz).choose_spec.2
  have ha := hf.congr he
  have hg : ContinuousOn g Ω := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ha.continuousOn
  have hs : MapsTo g Ω ((D.fsFamily m hm).fibre s) := by
    intro z hz
    rw [show g z = _ from dite_eq_left hz]
    exact (hh z hz).choose_spec.1
  have hi (z) (hz : z ∈ Ω) : point (g z).val ∈ patch i := by
    rw [show (g z).val = f z from he hz]
    exact (hmap hz).2
  apply (original_disc hu ho hg ha hs hi).congr
  intro z hz
  simp only [← show (g z).val = f z from he hz,Subtype.val_injective.extend_apply]

end UniformSkoda.Descent
