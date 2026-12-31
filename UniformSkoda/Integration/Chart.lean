module

public import UniformSkoda.Integration.Smooth
public import UniformSkoda.Integration.Partition

/-!
# Weak trace inequality on one fibre chart

Write `β = 1 / |log |t||`. The PSH correction is `β φ`. Its trace
contributes `4 n β` in the convention for the real Levi trace. The
positive factor `2^n n!` in the graph measure is retained explicitly.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda.Integration
open scoped Topology ContDiff Distributions

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {t : ℂ} {u : X → EReal} {f : X → ℝ}

namespace AmbientMetric

/-- Pair a normalized potential with the trace of a smooth test, adding
the contribution of the background metric. -/
@[expose] def pairing (G : S.AmbientMetric) (t : ℂ) (u : X → EReal)
    (f : X → ℝ) (x : X) : ℝ :=
  (u x).toReal * G.fibreTrace f x + (logLength t)⁻¹ * (f x * (4 * n))

theorem exists_testPartition (hg : G.HasPotentials) (ht : t ≠ 0)
    (hc : IsCompact (S.fibre t))
    (hcov : ∀ x ∈ S.fibre t, ∃ P : S.Polydisc, P.Framed ∧
      x ∈ P.graphParam t '' P.graphDomain t) :
    Nonempty (S.GraphPartition t (G.TestDomain t)) := by
  apply S.exists_graphPartition ht hc
  intro x hx
  obtain ⟨P, ⟨V, hV, hm⟩, z, hz, hzx⟩ := hcov x hx
  obtain ⟨U, ho, hu, hs, hsplit⟩ :=
    (hg.graph P hV hm t).exists_cone (P.isOpen_graphDomain t) hz
  exact ⟨P, V, U, ⟨hV, hm, hsplit⟩, ho, hs, z, hu, hzx⟩

private theorem pairing_eq (G : S.AmbientMetric) (P : S.Polydisc) (ht : t ≠ 0)
    (u : X → EReal) (hf : S.SmoothAlong t f) (ψ : 𝓓(P.graphOpen t, ℝ))
    (he : ∀ z ∈ P.graphDomain t, ψ z = f (P.graphParam t z))
    {z : Fin n → ℂ} (hz : z ∈ P.graphDomain t) :
    G.graphDensity P t z * G.pairing t u f (P.graphParam t z) =
      ((2 : ℝ) ^ n * n.factorial) *
        localPairing (G.graphGram P t) (logLength t)⁻¹
          (fun w => (u (P.graphParam t w)).toReal) ψ z := by
  have hloc : (fun w => (ψ w : ℂ)) =ᶠ[𝓝 z]
      (fun w => (f (P.graphParam t w) : ℂ)) := by
    filter_upwards [(P.isOpen_graphDomain t).eventually_mem hz] with w hw
    rw [he w hw]
  have hcontract : contract (G.graphGram P t z).adjugate ψ z =
      contract (G.graphGram P t z).adjugate (f ∘ P.graphParam t) z := by
    simp only [contract, dd_local hloc, Function.comp_apply]
    rfl
  have hcz : ContDiffAt ℝ 2 (f ∘ P.map) (P.graph t z) :=
    (hf P (P.graph_mem hz) (P.graphParam_mem hz)).of_le (by simp)
  rw [localPairing, hcontract, G.contract_graph P ht hz f hcz, he z hz, graphDensity, pairing]
  simp only [Nat.add_sub_cancel]
  ring

/-- The partition functions are already absorbed into `f`. An ambient
extension and the compactly supported graph test agree on the chart. -/
theorem pairing_graph (hg : G.HasPotentials) (ht : t ≠ 0) (P : S.Polydisc)
    {V : Frame X} {U : Set (Fin n → ℂ)} (hd : G.TestDomain t P V U)
    (hu : P.GraphPsh V t u) (hf : S.SmoothAlong t f)
    (ψ : 𝓓(P.graphOpen t, ℝ)) (hψ : ∀ z, 0 ≤ ψ z) (hs : tsupport ψ ⊆ U)
    (he : ∀ z ∈ P.graphDomain t, ψ z = f (P.graphParam t z)) :
    IntegrableOn (fun z => G.graphDensity P t z * G.pairing t u f (P.graphParam t z))
      (P.graphDomain t) MeasureTheory.volume ∧
    0 ≤ ∫ z in P.graphDomain t, G.graphDensity P t z * G.pairing t u f (P.graphParam t z) := by
  have hae : ∀ᵐ z ∂MeasureTheory.volume.restrict (P.graphDomain t),
      (P.graphPotential V t u z).toReal = (u (P.graphParam t z)).toReal +
        (logLength t)⁻¹ * (V.pot ∘ P.graphParam t) z := by
    filter_upwards [hu.toReal_ae] with z hz
    simpa only [Polydisc.graphCorrection, Function.comp_apply, div_eq_inv_mul] using hz
  have hp := local_pairing (U := P.graphOpen t) (u := fun z => (u (P.graphParam t z)).toReal)
    (hg.graph P hd.1 hd.2.1 t) hd.2.2 hu.psh hu.corrected_locallyIntegrableOn
    hu.corrected_ae_finite hae ψ hψ hs
  have e z (hz : z ∈ P.graphDomain t) := G.pairing_eq P ht u hf ψ he hz
  refine ⟨(hp.1.const_mul ((2 : ℝ) ^ n * n.factorial)).congr
    ((ae_restrict_mem (P.isOpen_graphDomain t).measurableSet).mono
      (fun z hz => (e z hz).symm)), ?_⟩
  rw [setIntegral_congr_fun (P.isOpen_graphDomain t).measurableSet e,
    integral_const_mul]
  exact mul_nonneg (by positivity) hp.2

end AmbientMetric

namespace GraphPartition

variable {B : S.Polydisc → Frame X → Set (Fin n → ℂ) → Prop}
    (D : S.GraphPartition t B)

/-- Extend the product of a partition function and a graph test by
zero across the chart boundary. -/
@[expose] def piece (j : Fin D.n) (f : X → ℝ) (hf : S.SmoothAlong t f) :
    𝓓((D.P j).graphOpen t, ℝ) where
  toFun z := D.σ j z * f ((D.P j).graphParam t z)
  contDiff' := D.σ_mul_contDiff j ((hf.graph (D.P j)).mono (D.subset j))
  hasCompactSupport' := (D.σ_hasCompactSupport j).mul_right
    (f' := f ∘ (D.P j).graphParam t)
  tsupport_subset' := tsupport_mul_subset_left.trans
    ((D.σ_tsupport_subset j).trans (D.subset j))

theorem piece_nonneg (j : Fin D.n) (hf : S.SmoothAlong t f)
    (hpos : ∀ x ∈ S.fibre t, 0 ≤ f x) (z) : 0 ≤ D.piece j f hf z := by
  by_cases hz : z ∈ (D.P j).graphDomain t
  · exact mul_nonneg (D.σ_nonneg j z) (hpos _ ((D.P j).graphParam_mem hz))
  · exact (image_eq_zero_of_notMem_tsupport
      (fun h => hz ((D.piece j f hf).tsupport_subset h))).ge

theorem smooth_mul (j : Fin D.n) (hf : S.SmoothAlong t f) :
    S.SmoothAlong t (D.f j * f) :=
  SmoothAlong.mul (fun P _z hz hx => D.ambient_smooth j P hz hx) hf

theorem pairing_off (j : Fin D.n) (G : S.AmbientMetric) (u : X → EReal) (f : X → ℝ)
    {x : X} (hx : x ∈ S.fibre t)
    (hnot : x ∉ (D.P j).graphParam t '' (D.P j).graphDomain t) :
    G.pairing t u (D.f j * f) x = 0 := by
  have hz := D.zero_near j x hx (fun h => hnot
    (image_mono ((D.compact_subset j).trans (D.subset j)) h))
  have hzero : D.f j * f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz] with y hy
    simp [hy]
  rw [AmbientMetric.pairing, G.fibreTrace_zero_of_local hzero, hzero.self_of_nhds]
  simp

theorem pairing_sum (G : S.AmbientMetric) (u : X → EReal) (hf : S.SmoothAlong t f)
    {x : X} (hx : x ∈ S.fibre t) :
    G.pairing t u f x = ∑ j, G.pairing t u (D.f j * f) x := by
  have hsum : ∀ᶠ y in 𝓝 x, f y = ∑ j, (D.f j * f) y := by
    filter_upwards [D.sum_near x hx] with y hy
    simp only [Pi.mul_apply, ← Finset.sum_mul, hy, one_mul]
  simp only [AmbientMetric.pairing, G.fibreTrace_sum hx (fun j => D.smooth_mul j hf) hsum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hsum.self_of_nhds]

end GraphPartition
end UniformSkoda.Snc.Family
