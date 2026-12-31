module

public import UniformSkoda.Integration.TransferEReal
public import UniformSkoda.TestFunction.Lemma

/-!
# Transfer to an adjacent component using a good test

Li §2.3, Proposition 2.4. On a nonzero fibre, the source is the
open stratum region for one component. The target is the compact
positive-trace patch of an adjacent component from Lemma 2.1.
The hypotheses left to the integration-by-parts argument are the
integrability and signed lower bound of the trace pairing.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Snc.Family.GoodTest

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X]
    {n : ℕ} {S : Family E X I (n + 1)} {G : S.AmbientMetric}
    {μ : ℂ → Measure X} {i j : I} {h v U : X → ℝ} {u : X → EReal}
    {δ C₂ C₃ C₄ C₅ C D ε : ℝ} {ρ : Finset I → ℝ} {t : ℂ}
    (hv : GoodTest G μ i h v δ C₂ C₃ C₄ C₅ ρ t)

include hv

/-- The possible negative part of the trace is confined to the source. -/
theorem trace_source (hμ : μ t (S.fibre t)ᶜ = 0) :
    ∀ᵐ x ∂μ t, -C₅ ≤ G.fibreTrace v x ∧
      (x ∉ S.fibre t ∩ S.region ρ {i} → 0 ≤ G.fibreTrace v x) := by
  have hf : ∀ᵐ x ∂μ t, x ∈ S.fibre t := ae_iff.mpr hμ
  filter_upwards [hf] with x hx
  obtain ⟨_, _, _, _, _, ha, hhigh, hlow⟩ := hv.1 x hx
  exact ⟨ha, fun hx' => hhigh (le_of_not_ge fun hle => hx' ⟨hx, hlow hle⟩)⟩

/-- No target or adjacency is required for the absolute integral bound. -/
theorem transfer_integrals (h₅ : 0 ≤ C₅) (hμ : μ t (S.fibre t)ᶜ = 0)
    (hu : ∀ᵐ x ∂μ t, U x ≤ 0)
    (hi : Integrable (fun x => U x * G.fibreTrace v x) (μ t))
    (hd : -D ≤ ∫ x, U x * G.fibreTrace v x ∂μ t)
    (hl : IntegrableOn U (S.fibre t ∩ S.region ρ {i}) (μ t))
    (hc : -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, U x ∂μ t) :
    (∫ x, max (-(U x * G.fibreTrace v x)) 0 ∂μ t) ≤ D + C₅ * C ∧
      (∫ x, |U x * G.fibreTrace v x| ∂μ t) ≤ D + 2 * C₅ * C := by
  have hs := hv.trace_source hμ
  exact Integration.transfer_integrals h₅ hu (hs.mono fun _ h => h.1)
    (hs.mono fun _ h => h.2) hi hd hl hc

variable [BorelSpace X]

/-- The selected subset is inside the compact patch of Lemma 2.1.
Any positive slack in the threshold suffices. -/
theorem transfer_measure_pos (h₂ : 0 < C₂) (h₃ : 0 < C₃) (h₅ : 0 ≤ C₅)
    (hμ : μ t (S.fibre t)ᶜ = 0) (hu : ∀ᵐ x ∂μ t, U x ≤ 0)
    (hi : Integrable (fun x => U x * G.fibreTrace v x) (μ t))
    (hd : -D ≤ ∫ x, U x * G.fibreTrace v x ∂μ t)
    (hl : IntegrableOn U (S.fibre t ∩ S.region ρ {i}) (μ t))
    (hc : -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, U x ∂μ t)
    (hε : 0 < ε) (hij : i ≠ j) (hadj : (S.component i ∩ S.component j).Nonempty) :
    ∃ T : Set X, IsCompact T ∧ T ⊆ S.fibre t ∩ S.region ρ {j} ∧
      ENNReal.ofReal C₂ ≤ μ t T ∧ (∀ x ∈ T, C₃ ≤ G.fibreTrace v x) ∧
      0 < μ t {x | x ∈ T ∧ -(D + C₅ * C + ε) / (C₂ * C₃) ≤ U x} := by
  obtain ⟨T, hT, hsub, hmass, htrace⟩ := hv.2 j hij hadj
  have ht : ∀ x ∈ T, C₃ ≤ G.fibreTrace v x := fun x hx => (htrace x hx).2.2
  have hn := (hv.transfer_integrals h₅ hμ hu hi hd hl hc).1
  exact ⟨T, hT, hsub, hmass, ht,
    Integration.transfer_measure_pos h₃ h₂ hε hT.measurableSet hmass ht hi hn⟩

/-- Real-valued transfer with a point in the adjacent region. -/
theorem transfer (h₂ : 0 < C₂) (h₃ : 0 < C₃) (h₅ : 0 ≤ C₅)
    (hμ : μ t (S.fibre t)ᶜ = 0) (hu : ∀ᵐ x ∂μ t, U x ≤ 0)
    (hi : Integrable (fun x => U x * G.fibreTrace v x) (μ t))
    (hd : -D ≤ ∫ x, U x * G.fibreTrace v x ∂μ t)
    (hl : IntegrableOn U (S.fibre t ∩ S.region ρ {i}) (μ t))
    (hc : -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, U x ∂μ t)
    (hij : i ≠ j) (hadj : (S.component i ∩ S.component j).Nonempty) :
    (∫ x, |U x * G.fibreTrace v x| ∂μ t) ≤ D + 2 * C₅ * C ∧
      ∃ x ∈ S.fibre t ∩ S.region ρ {j}, -(D + C₅ * C + 1) / (C₂ * C₃) ≤ U x := by
  obtain ⟨_, _, hsub, _, _, hp⟩ :=
    hv.transfer_measure_pos h₂ h₃ h₅ hμ hu hi hd hl hc zero_lt_one hij hadj
  obtain ⟨x, hx, he⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact ⟨(hv.transfer_integrals h₅ hμ hu hi hd hl hc).2, x, hsub hx, he⟩

/-- Singular normalized potentials. Finiteness is needed only on
the target region, and the point produced has a finite value. -/
theorem transfer_ereal_on (h₂ : 0 < C₂) (h₃ : 0 < C₃) (h₅ : 0 ≤ C₅)
    (hμ : μ t (S.fibre t)ᶜ = 0) (hu : S.Normalized t u)
    (hfin : ∀ᵐ x ∂(μ t).restrict (S.fibre t ∩ S.region ρ {j}), ((u x).toReal : EReal) = u x)
    (hi : Integrable (fun x => (u x).toReal * G.fibreTrace v x) (μ t))
    (hd : -D ≤ ∫ x, (u x).toReal * G.fibreTrace v x ∂μ t)
    (hl : IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t))
    (hc : -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t)
    (hij : i ≠ j) (hadj : (S.component i ∩ S.component j).Nonempty) :
    (∫ x, |(u x).toReal * G.fibreTrace v x| ∂μ t) ≤ D + 2 * C₅ * C ∧
      ∃ x ∈ S.fibre t ∩ S.region ρ {j}, ((u x).toReal : EReal) = u x ∧
        ((-(D + C₅ * C + 1) / (C₂ * C₃) : ℝ) : EReal) ≤ u x := by
  obtain ⟨T, hT, hsub, hmass, htrace⟩ := hv.2 j hij hadj
  have hnonpos : ∀ᵐ x ∂μ t, u x ≤ 0 := by
    have hf : ∀ᵐ x ∂μ t, x ∈ S.fibre t := ae_iff.mpr hμ
    exact hf.mono fun x hx => (le_sSup (mem_image_of_mem u hx)).trans_eq hu.2.1
  have hs := hv.trace_source hμ
  obtain ⟨habs, x, hx, hux, hle⟩ := Integration.transfer_ereal h₅ h₃ h₂ hnonpos
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2) hT.measurableSet hmass
    (fun x hx => (htrace x hx).2.2)
    (hfin.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))) hi hd hl hc
  exact ⟨habs, x, hsub hx, hux, hle⟩

/-- Common form for integration by parts, with finiteness almost
everywhere on the whole fibre. -/
theorem transfer_ereal (h₂ : 0 < C₂) (h₃ : 0 < C₃) (h₅ : 0 ≤ C₅)
    (hμ : μ t (S.fibre t)ᶜ = 0) (hu : S.Normalized t u)
    (hfin : ∀ᵐ x ∂μ t, ((u x).toReal : EReal) = u x)
    (hi : Integrable (fun x => (u x).toReal * G.fibreTrace v x) (μ t))
    (hd : -D ≤ ∫ x, (u x).toReal * G.fibreTrace v x ∂μ t)
    (hl : IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t))
    (hc : -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t)
    (hij : i ≠ j) (hadj : (S.component i ∩ S.component j).Nonempty) :
    (∫ x, |(u x).toReal * G.fibreTrace v x| ∂μ t) ≤ D + 2 * C₅ * C ∧
      ∃ x ∈ S.fibre t ∩ S.region ρ {j}, ((u x).toReal : EReal) = u x ∧
        ((-(D + C₅ * C + 1) / (C₂ * C₃) : ℝ) : EReal) ≤ u x :=
  hv.transfer_ereal_on h₂ h₃ h₅ hμ hu (ae_restrict_of_ae hfin) hi hd hl hc hij hadj

/-- The supremum bound in (3), simultaneously for every neighbour. -/
theorem transfer_sup (h₂ : 0 < C₂) (h₃ : 0 < C₃) (h₅ : 0 ≤ C₅)
    (hμ : μ t (S.fibre t)ᶜ = 0) (hu : S.Normalized t u)
    (hfin : ∀ᵐ x ∂μ t, ((u x).toReal : EReal) = u x)
    (hi : Integrable (fun x => (u x).toReal * G.fibreTrace v x) (μ t))
    (hd : -D ≤ ∫ x, (u x).toReal * G.fibreTrace v x ∂μ t)
    (hl : IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t))
    (hc : -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t) :
    ∀ j, i ≠ j → (S.component i ∩ S.component j).Nonempty →
      ((-(D + C₅ * C + 1) / (C₂ * C₃) : ℝ) : EReal) ≤
        sSup (u '' (S.fibre t ∩ S.region ρ {j})) := by
  intro j hij hadj
  obtain ⟨_, x, hx, _, hux⟩ := hv.transfer_ereal h₂ h₃ h₅ hμ hu hfin hi hd hl hc hij hadj
  exact hux.trans (le_sSup (mem_image_of_mem _ hx))

end UniformSkoda.Snc.Family.GoodTest
