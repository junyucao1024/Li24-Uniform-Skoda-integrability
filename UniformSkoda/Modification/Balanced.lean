module

public import UniformSkoda.Modification.Branch

/-!
# Balanced coordinates over the generic exceptional divisor

The product of the rescaled coordinates is one, first off the central
fibre and then throughout a neighbourhood by density. This supplies
units at the central point itself, with a fixed choice of the constant
root associated to the initial chart.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace X] [ChartedSpace E X]
  {I : Type*} {d : ℕ}


theorem hol_near [IsManifold 𝓘(ℂ,E) ω X] {x : X} {f : X → ℂ}
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f x) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f y := by
  let e := chartAt E x
  have hs : x ∈ e.source := mem_chart_source _ _
  have he : e ∈ maximalAtlas 𝓘(ℂ,E) ω X := subset_maximalAtlas (chart_mem_atlas _ _)
  have ha := (contMDiffAt_iff_contDiffAt.mp (h.comp_of_eq
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hs)) (e.left_inv hs))).analyticAt
  filter_upwards [e.open_source.eventually_mem hs,
    (e.continuousAt hs).eventually ha.eventually_analyticAt] with y hy h'
  apply (h'.contDiffAt.contMDiffAt.comp y
    (contMDiffAt_of_mem_maximalAtlas he hy)).congr_of_eventuallyEq
  filter_upwards [e.eventually_left_inverse hy] with z hz
  exact congrArg f hz.symm

variable {p : ℕ}

theorem balanced_product {M : ℕ} {τ a c : ℂ}
    (ha : a * c ^ (p+1) = 1) (hM : p+1 ∣ M) (ht : τ ≠ 0)
    (f y : Option (Fin p) → ℂ) (hf : τ ^ M = a * ∏ j, f j)
    (hy : ∀ j, f j = c * τ ^ (M / (p+1)) * y j) : ∏ j, y j = 1 := by
  simp only [hy,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_option,Fintype.card_fin] at hf
  rw [← pow_mul,Nat.div_mul_cancel hM,← mul_assoc,← mul_assoc,ha,one_mul] at hf
  exact mul_left_cancel₀ (pow_ne_zero M ht) (hf.symm.trans (mul_one _).symm)

namespace Ground.Prepared

variable {S : Ground E X I d} [Fintype I] (R : S.Prepared)
  {M : ℕ} (D : Cells S.weight M)

include D in
theorem degree (hd : D.Reduced) {i : I} (hm : S.m i = p+1) : p+1 ∣ M := by
  simpa only [S.multiplicity,hm] using D.dvd hd (inc i)

/-- The quotient units are defined on the smooth resolved family. In
particular a further subdivision does not change their valuation. -/
theorem balanced (hd : D.Reduced) {q : R.frames.Space D} {i : I}
    (h : S.Alone (R.frames.down D q) i) (hm : S.m i = p+1)
    {a : ℂ} (ha : a ≠ 0) (f : Option (Fin p) → X → ℂ)
    (hf : ∀ j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (f j) (R.frames.down D q))
    (hz : ∀ j, ∀ᶠ x in 𝓝 (R.frames.down D q), x ∈ S.C i → f j x = 0)
    (he : ∀ᶠ x in 𝓝 (R.frames.down D q), S.π x = a * ∏ j, f j x) :
    letI := R.atlas.charted D
    ∃ c : ℂ, ∃ y : Option (Fin p) → R.frames.Space D → ℂ,
      a * c ^ (p+1) = 1 ∧
      (∀ j, ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ) ω (y j) q) ∧
      ∀ᶠ z in 𝓝 q, (∏ j, y j z) = 1 ∧ ∀ j,
        f j (R.frames.down D z) = c * (R.frames.base D z) ^ (M / (p+1)) * y j z := by
  let := R.atlas.charted D
  have := R.atlas.manifold D
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (Nat.succ_pos p)
  have hc' : c ≠ 0 := fun e => inv_ne_zero ha (by rw [← hc,e,zero_pow (Nat.succ_ne_zero p)])
  have ha' : a * c ^ (p+1) = 1 := by rw [hc,mul_inv_cancel₀ ha]
  choose g hg h' using fun j => R.divide D hd h (hf j) (hz j)
  let y := fun j z => g j z / c
  have hy (j) : ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ) ω (y j) q := (hg j).div_const c
  have hf' : ∀ᶠ z in 𝓝 q, ∀ j,
      f j (R.frames.down D z) = c * (R.frames.base D z) ^ (M / (p+1)) * y j z := by
    filter_upwards [eventually_all.mpr h'] with z hz j
    rw [hz j,hm]
    unfold y
    field_simp
  have he' : ∀ᶠ z in 𝓝 q, R.frames.base D z ≠ 0 → (∏ j, y j z) = 1 := by
    filter_upwards [hf',(R.frames.continuous_down D).continuousAt.eventually he]
      with z h₁ h₂ ht
    exact balanced_product ha' (degree D hd hm) ht (fun j => f j (R.frames.down D z)) _
      ((R.frames.commutes D z).symm.trans h₂) h₁
  refine ⟨c,y,ha',hy,?_⟩
  filter_upwards [hf',he'.eventually_nhds,eventually_all.mpr (fun j => hol_near (hy j))]
    with z h₁ h₂ h₃
  refine ⟨agree_at_closure (f := fun z => ∏ j, y j z) (g := fun _ => 1)
    (R.frames.dense_base D z) ?_ continuousAt_const h₂,h₁⟩
  exact tendsto_finsetProd (f := y) _ (fun i _ => (h₃ i).continuousAt)

end Ground.Prepared

end UniformSkoda.Toroidal
