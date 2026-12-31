module

public import UniformSkoda.Modification.Background

/-!
# Adding a large multiple of the fixed background form

On the compact sphere of directions we only need the relative form to be
strictly positive on the kernel of the background form. The threshold is
uniform in a neighbourhood. No non-degeneracy away from the kernel is
required of the relative form.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Metric UniformSkoda.TestFunction
open scoped ContDiff

theorem compact_threshold {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (P : X → ℝ → Prop)
    (h : ∀ x ∈ K, ∃ N : ℝ, ∀ᶠ y in 𝓝 x, ∀ t ≥ N, P y t) :
    ∃ N : ℝ, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ t ≥ N, P y t := by
  let U := fun N => interior {x | ∀ t ≥ N, P x t}
  have ho (N : ℝ) : IsOpen (U N) := isOpen_interior
  have hs : K ⊆ ⋃ N, U N := by
    intro x hx
    obtain ⟨N,hN⟩ := h x hx
    exact mem_iUnion.mpr ⟨N,mem_interior_iff_mem_nhds.mpr hN⟩
  have hm : Monotone U := fun _ _ he => interior_mono fun _ hx t ht => hx t (he.trans ht)
  obtain ⟨N,hN⟩ := hc.elim_directed_cover U ho hs hm.directed_le
  exact ⟨N,fun _ hx => mem_interior_iff_mem_nhds.mp (hN hx)⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {f g : G → ℝ} {x : G}

theorem levi_const_mul (hf : ContDiffAt ℝ 2 f x) (c : ℝ) (v : G) :
    levi (fun z => c * f z) x v = c * levi f x v := by
  let φ := fun u : ℝ => c * u
  have hs : ContDiffAt ℝ 2 φ (f x) := contDiffAt_const.mul contDiffAt_id
  have hd : deriv φ = fun _ => c :=
    funext fun s => by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).deriv
  change levi (φ ∘ f) x v = _
  rw [levi_scalar hs hf,hd,deriv_const,zero_mul,zero_add]

theorem levi_sum_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (c : ℝ) (v : G) :
    levi (fun z => f z + c * g z) x v = levi f x v + c * levi g x v :=
  (levi_add hf (contDiffAt_const.mul hg) v).trans
    (congrArg (levi f x v + ·) (levi_const_mul hg c v))

theorem levi_hom (f : G → ℝ) (x : G) (v : G) (c : ℝ) :
    levi f x (c • v) = c ^ 2 * levi f x v := by
  unfold levi second
  rw [smul_comm Complex.I c v]
  have hs (L : G →L[ℝ] ℝ) (w : G) : (c • L) w = c * L w := rfl
  simp only [map_smul,hs,smul_eq_mul]
  ring

theorem continuousAt_levi (hf : ContDiffAt ℝ 2 f x) (v : G) :
    ContinuousAt (fun z : G × G => levi f z.1 z.2) (x,v) := by
  have h := ((hf.fderiv_right (m := 1) (by decide)).fderiv_right
    (m := 0) (by decide)).continuousAt
  have hh := h.comp_of_eq (continuousAt_fst (p := (x,v))) rfl
  have hi : ContinuousAt (fun z : G × G => Complex.I • z.2) (x,v) := by fun_prop
  exact ((hh.clm_apply continuousAt_snd).clm_apply continuousAt_snd).add
    ((hh.clm_apply hi).clm_apply hi)

theorem positive_multiple [FiniteDimensional ℂ G]
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hg' : ∀ᶠ y in 𝓝 x, ∀ v, 0 ≤ levi g y v)
    (hk : ∀ v, v ≠ 0 → levi g x v = 0 → 0 < levi f x v) :
    ∃ N : ℝ, ∀ᶠ y in 𝓝 x, ∀ c ≥ N, ∀ v, v ≠ 0 →
      0 < levi (fun z => f z + c * g z) y v := by
  have := FiniteDimensional.proper ℂ G
  have hc := isCompact_sphere (0 : G) 1
  let P := fun z : G × G => fun c : ℝ => 0 < levi f z.1 z.2 + c * levi g z.1 z.2
  have h : ∀ v ∈ sphere 0 1, ∃ N : ℝ, ∀ᶠ z in 𝓝 (x,v), ∀ c ≥ N, P z c := by
    intro v hv
    have hn : v ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨N,hN⟩ : ∃ N : ℝ, P (x,v) N := by
      rcases (hg'.self_of_nhds v).eq_or_lt with he|hp
      · exact ⟨0,by simpa [P] using hk v hn he.symm⟩
      exact ⟨(1 - levi f x v) / levi g x v,by
        dsimp [P];rw [div_mul_cancel₀ _ hp.ne'];linarith⟩
    have ht := (continuousAt_levi hf v).add ((continuousAt_const (y := N)).mul
      (continuousAt_levi hg v))
    refine ⟨N,?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds hN),continuousAt_fst.eventually hg']
      with z hz hz'
    exact fun c h => lt_of_lt_of_le hz (add_le_add_right
      (mul_le_mul_of_nonneg_right h (hz' z.2)) _)
  have H : ∀ z ∈ ({x} ×ˢ sphere (0 : G) 1), ∃ N : ℝ, ∀ᶠ y in 𝓝 z, ∀ c ≥ N, P y c := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = x at hu
    subst u;exact h v hv
  obtain ⟨N,hN⟩ := compact_threshold (isCompact_singleton.prod hc) P H
  have h' := hc.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun u v => ∀ c ≥ N, P (u,v) c) (fun v hv => hN (x,v) ⟨rfl,hv⟩)
  refine ⟨N,?_⟩
  filter_upwards [h',hf.eventually (by decide),hg.eventually (by decide)] with y hy hyf hyg
  intro c hc v hv
  have hn := norm_pos_iff.mpr hv
  have he : ‖v‖⁻¹ • v ∈ sphere (0 : G) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hp := hy _ he c hc
  dsimp [P] at hp
  rw [levi_hom,levi_hom,mul_left_comm c,← mul_add] at hp
  rw [levi_sum_mul hyf hyg]
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end UniformSkoda.Toroidal
