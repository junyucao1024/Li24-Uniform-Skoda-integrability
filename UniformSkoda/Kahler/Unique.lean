module

public import UniformSkoda.Kahler

/-!
# Uniqueness of the metric in the adapted polydiscs

The resulting matrices do not depend on how one selects potential
domains at the points of the charts. Outside the closed polydiscs no
coefficients are prescribed.
-/

public section
noncomputable section

open Metric UniformSkoda.TestFunction UniformSkoda.Kahler
open scoped ComplexOrder ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {G H : S.AmbientMetric}

/-- Pointwise compatibility with each local potential wherever it
is defined, including for frames which meet just part of the chart. -/
@[expose] def AmbientMetric.Realizes (G : S.AmbientMetric) : Prop :=
  (∀ x, ∃ V ∈ S.frames, x ∈ V.domain) ∧
  ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain →
      ContDiffAt ℝ ∞ (V.pot ∘ P.map) z ∧
      ∀ v, levi (V.pot ∘ P.map) z v = 4 * G.lengthSq P z v

theorem KahlerPotentials.realizes (h : S.KahlerPotentials) : h.metric.Realizes :=
  ⟨h.cover, fun P V hv z hz hm =>
    ⟨h.smooth P V hv z hz hm, h.length_eq P hz hv hm⟩⟩

theorem AmbientMetric.Realizes.kahler (h : G.Realizes) : S.KahlerPotentials where
  cover := h.1
  smooth P V hv z hz hm := (h.2 P V hv z hz hm).1
  positive P V hv z hz hm v hne := by
    rw [(h.2 P V hv z hz hm).2]
    exact mul_pos (by norm_num) ((G.hermitian P hz).pos hne)
  agree P V W hv hw z hz hm hn v :=
    ((h.2 P V hv z hz hm).2 v).trans ((h.2 P W hw z hz hn).2 v).symm

theorem kahlerPotentials_iff : S.KahlerPotentials ↔ ∃ G : S.AmbientMetric, G.Realizes :=
  ⟨fun h => ⟨h.metric, h.realizes⟩, fun ⟨_, h⟩ => h.kahler⟩

theorem AmbientMetric.Realizes.gram_eq (hg : G.Realizes) (hh : H.Realizes)
    (P : S.Polydisc) {z : Ambient P.p P.q} (hz : z ∈ closedBall 0 1) :
    G.gram P z = H.gram P z := by
  obtain ⟨V, hv, hm⟩ := hg.1 (P.map z)
  apply ext_length (G.positive P z hz).isHermitian (H.positive P z hz).isHermitian
  intro y
  obtain ⟨v, rfl⟩ := coordinates.surjective y
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    (((hg.2 P V hv z hz hm).2 v).symm.trans ((hh.2 P V hv z hz hm).2 v))

end UniformSkoda.Snc.Family
