module

public import UniformSkoda.Propagation
public import UniformSkoda.BoxSkoda
public import UniformSkoda.PolarWeight

/-!
# Uniform control on logarithmic scales

Li, Lemma 2.6 and Corollary 2.8. The ultrafilter argument is eliminated
*before* the choice of a potential or a depth. Any prescribed chart can be
added to the finite cover, so the bounds hold in every fixed chart.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Model

variable {X : Type*} [TopologicalSpace X] [T2Space X] {M : Model X} {c : Chart X}

omit [T2Space X] in
/-- Convert estimates along ultrafilters to a single uniform constant.
The admissibility predicate may include additional disc tests outside
the coordinate atlas. -/
theorem uniform_slice_point_of_ultrafilter {U : ℂ → (X → EReal) → Prop}
    (hlim : ∀ (l : Ultrafilter ℕ) (t : ℕ → ℂ) (u : ℕ → X → EReal),
      Tendsto t (l : Filter ℕ) (𝓝[≠] (0 : ℂ)) →
      (∀ᶠ i in (l : Filter ℕ), U (t i) (u i)) → AllSlices l t u c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, U t u →
      ∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-H) := by
  classical
  by_contra h
  have hbad (n : ℕ) : ∃ t : ℂ, ∃ u : X → EReal,
      t ≠ 0 ∧ dist t 0 < 1 / ((n : ℝ) + 1) ∧ U t u ∧
      ¬ (∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-(n : ℝ))) := by
    have hfreq := not_eventually.mp (fun he => h ⟨n, Nat.cast_nonneg n, he⟩)
    have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 ∧ dist t 0 < 1 / ((n : ℝ) + 1) :=
      (eventually_mem_nhdsWithin).and
        ((eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds _ (by positivity))))
    obtain ⟨t, ht, ht', hε⟩ := (hfreq.and_eventually hnear).exists
    obtain ⟨u, hu⟩ := not_forall.mp ht
    exact ⟨t, u, ht', hε, not_imp.mp hu⟩
  choose t u hfail using hbad
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, .of_forall fun n =>
      (hfail n).1⟩
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)] with n hn
    exact (hfail n).2.1.trans hn
  obtain ⟨H, -, hh⟩ := hlim l t u (ht.mono_left (Ultrafilter.of_le _))
    (.of_forall fun n => (hfail n).2.2.1)
  have hlarge : ∀ᶠ (n : ℕ) in (l : Filter ℕ), H ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)).eventually (eventually_ge_atTop H)
  obtain ⟨n, hn, hH⟩ := (hh.and hlarge).exists
  apply (hfail n).2.2.2
  intro r hr
  obtain ⟨z, hz, hw, hzu⟩ := hn r hr
  exact ⟨z, hz, hw, (EReal.coe_le_coe_iff.mpr (neg_le_neg hH)).trans hzu⟩

/-- One lower point in every angular slice, uniformly for all small fibres
and all normalized potentials, including potentials with poles. -/
theorem uniform_slice_point (hc : c ∈ M.atlas) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-H) := by
  classical
  obtain ⟨s, ha, hs⟩ := M.finite_atlas
  have ha' : ∀ d ∈ insert c s, d ∈ M.atlas := by
    simpa only [Finset.forall_mem_insert] using And.intro hc ha
  have hs' : M.fibre 0 ⊆ ⋃ d ∈ insert c s, d.small :=
    hs.trans fun _ hx => by
      obtain ⟨d, hd, hy⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨d, Finset.mem_insert_of_mem hd, hy⟩
  apply uniform_slice_point_of_ultrafilter
  exact fun _ _ _ ht hu => M.allSlices_at_ultrafilter ht hu ha' hs' c (Finset.mem_insert_self _ _)

/-- Li, Lemma 2.6 and Corollary 2.8 on the full-angle boxes with fixed
transverse radius. Their logarithmic volume is independent of the centre. -/
theorem uniform_boxes (hc : c ∈ M.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ r, (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
        (∫⁻ z in logBox c.p c.q, (u (c.lift t (shift c.q r + z))).abs) ≤ ENNReal.ofReal A ∧
        (∫⁻ z in logBox c.p c.q, Skoda.exponentialWeight α
          (u (c.lift t (shift c.q r + z)))) ≤ ENNReal.ofReal A := by
  obtain ⟨H, hH, hs⟩ := M.uniform_slice_point hc
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  obtain ⟨α, A, hα, hA, hbox⟩ := box_skoda c.p c.q hp hH
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_ge_atTop 1), hs] with t ht hL hslice
  intro u hu
  exact hbox (c.length t) (logLength t) hL (u ∘ c.lift t) (hu.tubePsh ht hc hP)
    (hslice u hu) (c.lift_angular t u)

end UniformSkoda.Model
