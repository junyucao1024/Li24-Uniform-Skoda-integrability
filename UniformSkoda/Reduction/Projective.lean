module

public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Topology and affine representatives of complex projective space

Use Mathlib's quotient of the nonzero vectors. The open quotient map gives
second countability. The diagonal is closed by the two-by-two minors, and
the unit sphere maps continuously onto the projective space.
-/

public section

open Set Topology Filter Metric
open scoped Topology

namespace UniformSkoda.Reduction.Projective

/-- The homogeneous coordinate vector space. -/
abbrev Vec (d : ℕ) := Fin d → ℂ

/-- The projective space of lines in the homogeneous coordinate space. -/
abbrev Point (d : ℕ) := Projectivization ℂ (Vec d)

variable {d : ℕ}

private theorem eq_iff_minors (a b : Vec d) (ha : a ≠ 0) (hb : b ≠ 0) :
    Projectivization.mk ℂ a ha = Projectivization.mk ℂ b hb ↔
    ∀ i j, a i * b j = a j * b i := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨z, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (b i)]
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra! hn
      exact hb (funext hn)
    refine ⟨a j / b j, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj]
    exact (h i j).symm

scoped instance instT2 (d : ℕ) : T2Space (Point d) := by
  let q : {v : Vec d // v ≠ 0} → Point d := Projectivization.mk' ℂ
  have hq : IsOpenQuotientMap q := Projectivization.isOpenQuotientMap_mk'
  rw [t2_iff_isClosed_diagonal, ← (hq.prodMap hq).isQuotientMap.isClosed_preimage]
  have h : Prod.map q q ⁻¹' diagonal (Point d) =
      ⋂ i : Fin d, ⋂ j : Fin d,
        {w : {v : Vec d // v ≠ 0} × {v : Vec d // v ≠ 0} |
          w.1.val i * w.2.val j = w.1.val j * w.2.val i} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    exact eq_iff_minors _ _ w.1.property w.2.property
  rw [h]
  have hc (i : Fin d) : Continuous (fun w : {v : Vec d // v ≠ 0} => w.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (((hc i).comp continuous_fst).mul ((hc j).comp continuous_snd))
      (((hc j).comp continuous_fst).mul ((hc i).comp continuous_snd))

scoped instance instSecondCountable (d : ℕ) : SecondCountableTopology (Point d) :=
  (Projectivization.isOpenQuotientMap_mk' (K := ℂ) (V := Vec d)).secondCountableTopology

scoped instance instCompact (d : ℕ) : CompactSpace (Point d) := by
  let S := sphere (0 : Vec d) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hn (v : S) : v.val ≠ 0 := by
    have h : dist v.val 0 = 1 := v.property
    intro h0
    simp [h0] at h
  let f : S → Point d := fun v => Projectivization.mk ℂ v.val (hn v)
  have hf : Continuous f := Projectivization.continuous_mk continuous_subtypeVal hn
  have hsurj : Function.Surjective f := by
    intro x
    let r : ℂ := (‖x.rep‖ : ℂ)⁻¹
    have hv : r • x.rep ∈ S := by
      change dist (r • x.rep) 0 = 1
      rw [dist_zero_right, norm_smul, show ‖r‖ = ‖x.rep‖⁻¹ by
        simp only [r, norm_inv, Complex.norm_real, norm_norm]]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.rep_ne_zero)
    refine ⟨⟨r • x.rep, hv⟩, ?_⟩
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ (hn _) x.rep_ne_zero).mpr ⟨r, rfl⟩).trans x.mk_rep
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  rw [← isCompact_univ_iff, ← hsurj.range_eq]
  exact isCompact_range hf

/-- Affine open of lines on which the given coordinate does not vanish. -/
@[expose] def patch (i : Fin d) : Set (Point d) := {x | x.rep i ≠ 0}

/-- The holomorphic representative on the `i`-th affine open, normalized
to have coordinate `i` equal to one. -/
@[expose] noncomputable def lift (i : Fin d) (x : Point d) : Vec d := (x.rep i)⁻¹ • x.rep

theorem mk_mem_patch_iff (i : Fin d) (v : Vec d) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ patch i ↔ v i ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ _
  rw [← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact and_iff_right a.ne_zero

theorem open_patch (i : Fin d) : IsOpen (patch i) := by
  rw [← (Projectivization.isQuotientMap_mk' (K := ℂ) (V := Vec d)).isOpen_preimage]
  have h : (Projectivization.mk' ℂ) ⁻¹' patch i = {v : {v : Vec d // v ≠ 0} | v.val i ≠ 0} := by
    ext v
    exact mk_mem_patch_iff _ _ _
  rw [h]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtypeVal) continuous_const

theorem cover (x : Point d) : ∃ i, x ∈ patch i := by
  by_contra hn
  apply x.rep_ne_zero
  exact funext fun i => not_not.mp fun h => hn ⟨i, h⟩

theorem lift_mk (i : Fin d) (v : Vec d) (hv : v ≠ 0) :
    lift i (Projectivization.mk ℂ v hv) = (v i)⁻¹ • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [lift, ← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]

theorem lift_self {i : Fin d} {x : Point d} (hx : x ∈ patch i) : lift i x i = 1 := by
  rw [lift, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx]

theorem lift_ne_zero {i : Fin d} {x : Point d} (hx : x ∈ patch i) : lift i x ≠ 0 := by
  intro h
  have he := lift_self hx
  simp [h] at he

theorem mk_lift {i : Fin d} {x : Point d} (hx : x ∈ patch i) :
    Projectivization.mk ℂ (lift i x) (lift_ne_zero hx) = x :=
  ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ x.rep_ne_zero).mpr ⟨_, rfl⟩).trans x.mk_rep

theorem lift_ne_zero_iff {i j : Fin d} {x : Point d} (hx : x ∈ patch i) :
    lift i x j ≠ 0 ↔ x ∈ patch j := by
  simpa only [mk_lift hx] using (mk_mem_patch_iff j (lift i x) (lift_ne_zero hx)).symm

theorem change_lift {i : Fin d} (j : Fin d) {x : Point d} (hx : x ∈ patch i) :
    lift j x = (lift i x j)⁻¹ • lift i x := by
  simpa only [mk_lift hx] using lift_mk j (lift i x) (lift_ne_zero hx)

theorem continuousAt_lift {i : Fin d} {x : Point d} (hx : x ∈ patch i) :
    ContinuousAt (lift i) x := by
  let q : {v : Vec d // v ≠ 0} → Point d := Projectivization.mk' ℂ
  have hq : IsOpenQuotientMap q := Projectivization.isOpenQuotientMap_mk'
  let v : {v : Vec d // v ≠ 0} := ⟨x.rep, x.rep_ne_zero⟩
  have hmap : Filter.map q (𝓝 v) = 𝓝 x := (hq.map_nhds_eq v).trans (congrArg _ x.mk_rep)
  change Tendsto (lift i) (𝓝 x) (𝓝 (lift i x))
  rw [← hmap, tendsto_map'_iff]
  have he : lift i ∘ q = fun w => (w.val i)⁻¹ • w.val :=
    funext fun w => lift_mk i w.val w.property
  have hlim : ContinuousAt (lift i ∘ q) v := by
    rw [he]
    exact (((continuous_apply i).comp continuous_subtypeVal).continuousAt.inv₀ hx).smul
      continuous_subtypeVal.continuousAt
  simpa only [Function.comp_apply, show q v = x from x.mk_rep] using hlim.tendsto

end UniformSkoda.Reduction.Projective
