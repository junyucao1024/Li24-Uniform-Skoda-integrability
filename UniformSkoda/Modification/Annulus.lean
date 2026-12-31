module

public import UniformSkoda.Modification.Balanced

/-!
# A fixed annular patch about the barycentre

At the marked point on the exceptional divisor all normal ratios are
one. This identity persists on the normalized branch by continuity from
the punctured locus. Consequently the patch can be chosen with logarithmic
width one in the original, prescribed coordinates.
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


variable {p : ℕ}

@[expose] def Aligned (f : Option (Fin p) → X → ℂ) (x : X) : Prop :=
  ∃ r : X → ℂ, ∀ i, ∃ u : X → ℂ, ContinuousAt u x ∧ u x = 1 ∧
    ∀ᶠ y in 𝓝 x, f i y = r y * u y

theorem annular_log {τ c a u : ℂ} {M : ℕ} (ht : τ ≠ 0) (hM : p+1 ∣ M)
    (hc : a * c ^ (p+1) = 1) (hn : u ≠ 0) :
    logLength (c * τ ^ (M / (p+1)) * u) -
        logLength (τ ^ M / a) / ((p : ℝ) + 1) = logLength u := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (by rw [hc]; exact one_ne_zero)
  let v := c * τ ^ (M / (p+1))
  have he : v ^ (p+1) = τ ^ M / a := by
    rw [eq_div_iff ha]
    unfold v
    rw [mul_pow,← pow_mul,Nat.div_mul_cancel hM,mul_comm _ a,← mul_assoc,hc,one_mul]
  have hv : v ≠ 0 := fun e => div_ne_zero (pow_ne_zero M ht) ha
    (by rw [← he,e,zero_pow (Nat.succ_ne_zero p)])
  change logLength (v * u) - _ = _
  rw [← he,logLength_pow,Nat.cast_add,Nat.cast_one,
    mul_div_cancel_left₀ _ (by positivity : (p : ℝ) + 1 ≠ 0)]
  rw [logLength,logLength,logLength,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hn)]
  ring

theorem units_near {f : X → ℂ} {x : X} (hf : ContinuousAt f x) (hn : ‖f x‖ = 1) :
    ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ |logLength (f y)| ≤ 1 := by
  have h : f x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hl := (hf.norm.log (norm_ne_zero_iff.mpr h)).neg.abs
  exact (hf.eventually_ne h).and ((hl.eventually_lt continuousAt_const
    (by simp [hn] : |-Real.log ‖f x‖| < 1)).mono fun _ hy => hy.le)

namespace Ground.Prepared

variable {S : Ground E X I d} [Fintype I] (R : S.Prepared)
  {M : ℕ} (D : Cells S.weight M) {f : Option (Fin p) → X → ℂ}

theorem unit_norm {q : R.frames.Space D} (h : Aligned f (R.frames.down D q))
    {y : Option (Fin p) → R.frames.Space D → ℂ} (hy : ∀ j, ContinuousAt (y j) q)
    (hp : ∏ j, y j q = 1) {c : ℂ} (hc : c ≠ 0)
    (he : ∀ᶠ z in 𝓝 q, ∀ j,
      f j (R.frames.down D z) = c * (R.frames.base D z) ^ (M / (p+1)) * y j z)
    (j : Option (Fin p)) : ‖y j q‖ = 1 := by
  obtain ⟨r,hr⟩ := h
  choose b hb hb' hg using hr
  have hd := (R.frames.continuous_down D).continuousAt (x := q)
  have h' (k) : y k q = y j q := by
    have e : y k q * b j (R.frames.down D q) = y j q * b k (R.frames.down D q) := by
      apply agree_at_closure (R.frames.dense_base D q)
        ((hy k).mul ((hb j).comp hd)) ((hy j).mul ((hb k).comp hd))
      filter_upwards [he,hd.eventually (hg j),hd.eventually (hg k)] with z hz hj hk
      intro hne
      apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero (M / (p+1))
        (show R.frames.base D z ≠ 0 from hne)))
      simp only [Pi.mul_apply,Function.comp_apply,← mul_assoc,← hz,hk,hj]
      ring
    rwa [hb',hb',mul_one,mul_one] at e
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.succ_ne_zero p)).mp
  have ht := congrArg norm hp
  rw [norm_prod,norm_one] at ht
  simp only [h',Finset.prod_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin] at ht
  rwa [one_pow]

theorem annulus (hd : D.Reduced) {q : R.frames.Space D} {i : I}
    (h : S.Alone (R.frames.down D q) i) (hm : S.m i = p+1)
    {a : ℂ} (ha : a ≠ 0)
    (hf : ∀ j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (f j) (R.frames.down D q))
    (hz : ∀ j, ∀ᶠ x in 𝓝 (R.frames.down D q), x ∈ S.C i → f j x = 0)
    (he : ∀ᶠ x in 𝓝 (R.frames.down D q), S.π x = a * ∏ j, f j x)
    (hl : Aligned f (R.frames.down D q)) :
    ∀ᶠ z in 𝓝 q, R.frames.base D z ≠ 0 → ∀ j,
      |logLength (f j (R.frames.down D z)) -
        logLength (R.frames.base D z ^ M / a) / ((p : ℝ) + 1)| ≤ 1 := by
  let := R.atlas.charted D
  obtain ⟨c,y,hc,hy,hg⟩ := R.balanced D hd h hm ha f hf hz he
  have hn : c ≠ 0 := fun e => one_ne_zero (α := ℂ)
    (by rw [← hc,e,zero_pow (Nat.succ_ne_zero p),mul_zero])
  have hu := R.unit_norm D hl (fun j => (hy j).continuousAt) hg.self_of_nhds.1
    hn (hg.mono fun _ hv => hv.2)
  filter_upwards [hg,eventually_all.mpr
    (fun j => units_near (hy j).continuousAt (hu j))] with z h₁ h₂ ht j
  rw [h₁.2 j,annular_log ht (degree D hd hm) hc (h₂ j).1]
  exact (h₂ j).2

end Ground.Prepared

end UniformSkoda.Toroidal
