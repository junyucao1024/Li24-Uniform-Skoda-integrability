module

public import UniformSkoda.Modification.Assembly
public import UniformSkoda.Snc.FibrePotential
public import UniformSkoda.Kahler.LeviCriterion
public import PshLines.PshAddition
import UniformSkoda.Forms.FSPoleLog

/-!
# Pullback of a normalized singular potential under a ramified modification

Keep the potential itself. The discrepancy of the two local corrections
is a smooth plurisubharmonic function on the whole testing disc. This
argument includes discs contained in a pole set.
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

open PshLines

namespace Background

/-- The same class as on an SNC family, also used at intermediate steps
where the central fibre need not be reduced. -/
@[expose] def Normalized (K : Background E X) (T : Set X) (s : ℂ) (u : X → EReal) : Prop :=
  UpperSemicontinuousOn u T ∧ sSup (u '' T) = 0 ∧
    ∀ V ∈ K.frames, ∀ Ω : Set ℂ, IsOpen Ω → ∀ g : ℂ → X,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E) ω g Ω → MapsTo g Ω (T ∩ V.domain) →
        CircleSubmeanOn (fun z => u (g z) + ((V.pot (g z) / logLength s : ℝ) : EReal)) Ω

theorem normalized_iff {I : Type*} {d : ℕ} {S : Snc.Family E X I d}
    (he : S.frames = K.frames) (s : ℂ) (u : X → EReal) :
    S.Normalized s u ↔ K.Normalized (S.fibre s) s u := by
  rw [Snc.Family.Normalized,Normalized,he]

theorem Normalized.corrected {T : Set X} {u : X → EReal} {s : ℂ} (hu : K.Normalized T s u)
    {V : Snc.Frame X} (hv : V ∈ K.frames) {Ω : Set ℂ} (ho : IsOpen Ω) {g : ℂ → X}
    (hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E) ω g Ω) (hm : MapsTo g Ω (T ∩ V.domain)) :
    PlurisubharmonicOn (fun z => u (g z) +
      ((V.pot (g z) / logLength s : ℝ) : EReal)) Ω := by
  have hc := hg.continuousOn
  have hs : ContinuousOn (fun z => V.pot (g z) / logLength s) Ω :=
    (V.continuous.comp hc fun _ hz => (hm hz).2).div_const _
  apply HolomorphicDiscPshOn.psh _ ho
  refine ⟨?_,upperSemicontinuousOn_add_coe (hu.1.comp hc fun _ hz => (hm hz).1) hs,?_⟩
  · intro z hz
    have h : u (g z) ≤ 0 := (le_sSup (mem_image_of_mem u (hm hz).1)).trans_eq hu.2.1
    exact EReal.add_ne_top (h.trans_lt EReal.zero_lt_top).ne (EReal.coe_ne_top _)
  intro U hU k hk hk'
  have ha : ContDiffOn ℂ ω k U :=
    fun z hz => (hk.analyticAt (hU.mem_nhds hz)).contDiffAt.contDiffWithinAt
  exact hu.2.2 V hv U hU (g ∘ k) (hg.comp ha.contMDiffOn hk') (hm.comp hk')

end Background

namespace Dominates

variable {L : Background E' Y} {T : Set X} {U : Set Y} {s : ℂ} {M : ℕ} {u : X → EReal}

theorem correction {V : Snc.Frame X} {W : Snc.Frame Y}
    (hd : ∀ y ∈ W.domain, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Strict E' (fun z => W.pot z - t * V.pot (f z)) y)
    (hM : 0 < M) (hs : 0 < logLength s)
    {Ω : Set ℂ} (ho : IsOpen Ω) {g : ℂ → Y} (hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E') ω g Ω)
    (hm : MapsTo g Ω W.domain) :
    PlurisubharmonicOn (fun z => (((W.pot (g z) - (M : ℝ)⁻¹ * V.pot (f (g z))) /
      logLength s : ℝ) : EReal)) Ω := by
  apply MongeAmpere.psh_of_levi ho
  intro z hz
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp := hd _ (hm hz) _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    (inv_le_one_of_one_le₀ hm') rfl (hg.contMDiffAt (ho.mem_nhds hz))
  have hc := hp.1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  refine ⟨hc.div_const _,fun v => ?_⟩
  exact (div_nonneg (hp.2.1 v) hs.le).trans_eq (levi_div_const hc _ _).symm

theorem pullback (h : Dominates K L f) (hf : Continuous f) (him : f '' U = T)
    (hM : 0 < M) (hs : 0 < logLength s) (hu : K.Normalized T (s ^ M) u) :
    L.Normalized U s (u ∘ f) := by
  have ht : MapsTo f U T := mapsTo_iff_image_subset.mpr him.le
  refine ⟨hu.1.comp hf.continuousOn ht,by rw [image_comp,him,hu.2.1],?_⟩
  intro W hw Ω ho g hg hm
  obtain ⟨V,hv,hmap,hcmp⟩ := h.compare W hw
  have hh : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E) ω (f ∘ g) Ω :=
    fun z hz => ((h.hol _ ⟨W,hw,(hm hz).2⟩).comp z (hg.contMDiffAt
      (ho.mem_nhds hz))).contMDiffWithinAt
  have hp := hu.corrected hv ho hh fun z hz => ⟨ht (hm hz).1,hmap (hm hz).2⟩
  have hc := correction hcmp hM hs ho hg (fun _ hz => (hm hz).2)
  apply CircleSubmeanOn.congr (circleSubmeanOn_of_psh (hp.add hc))
  intro z _
  simp only [Function.comp_apply,add_assoc,← EReal.coe_add,logLength_pow]
  congr 2
  ring

end Dominates

end UniformSkoda.Toroidal
