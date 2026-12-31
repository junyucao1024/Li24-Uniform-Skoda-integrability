module

public import UniformSkoda.MongeAmpere.Weight
public import CalabiYau.Geometry.Kahler.Basic

/-!
# Gluing the Kähler metric on the fibre

The chosen chart at each point is adapted to the projective embedding.
The value of the two-form is independent of the affine patch. Smoothness
and closedness follow locally by extending a single germ.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold 𝓘(ℂ, Space n) ω M] {j : M → Point d}
  {m : ℕ} {t : ℂ} {Ω : KahlerForm n M} {i : Fin d} {x : M}

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

/-- Compatibility of the given complex charts and the projective map. -/
@[expose] def Compatible (n : ℕ) [ChartedSpace (Space n) M] (j : M → Point d) : Prop :=
  Continuous j ∧ ∀ x : M, Adapted j (chartAt (Space n) x)

/-- On every standard affine patch this form is the complex Hessian of
the rescaled logarithmic weight. -/
@[expose] def IsFS (j : M → Point d) (m : ℕ) (t : ℂ) (Ω : KahlerForm n M) : Prop :=
  ∀ x i, j x ∈ patch i → Ω x = mddbar n (weight j m t i) x

namespace Compatible

variable (hj : Compatible n j)

include hj

section
omit [IsManifold 𝓘(ℂ, Space n) ω M]
theorem weight_smooth (hi : j x ∈ patch i) (m : ℕ) (t : ℂ) :
    ContDiffAt ℝ ∞ (weight j m t i ∘ (χ x).symm) (χ x x) := by
  have hm := mem_chart_source (Space n) x
  exact (hj.2 x).smooth hj.1 ((chartAt (Space n) x).map_source hm)
    (by rwa [(chartAt (Space n) x).left_inv hm]) m t

theorem smooth (hi : j x ∈ patch i) (m : ℕ) (t : ℂ) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (weight j m t i) x :=
  contMDiffAt_iff_source.mpr (hj.weight_smooth hi m t).contMDiffAt.contMDiffWithinAt

theorem positive (hi : j x ∈ patch i) (hm : 0 < m) (ht : 0 < logLength t) :
    (mddbar n (weight j m t i) x).IsPositive := by
  have hd := (hj.weight_smooth hi m t).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  refine ⟨isOneOne_ddbar hd, fun v hv => ?_⟩
  rw [mddbar, ddbar_eval hd]
  have hs := mem_chart_source (Space n) x
  apply half_pos
  exact (hj.2 x).positive hj.1 ((chartAt (Space n) x).map_source hs)
    (by rwa [(chartAt (Space n) x).left_inv hs]) hm ht hv

theorem agree {k : Fin d} (hi : j x ∈ patch i) (hk : j x ∈ patch k) (m : ℕ) (t : ℂ) :
    mddbar n (weight j m t k) x = mddbar n (weight j m t i) x := by
  have hd := (hj.weight_smooth hi m t).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have hd' := (hj.weight_smooth hk m t).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  refine form_ext (isOneOne_ddbar hd') (isOneOne_ddbar hd) (fun v => ?_)
  unfold mddbar
  rw [ddbar_eval hd', ddbar_eval hd]
  have hs := mem_chart_source (Space n) x
  refine congrArg (· / 2) ?_
  exact (hj.2 x).agree hj.1 ((chartAt (Space n) x).map_source hs)
    (by rwa [(chartAt (Space n) x).left_inv hs])
    (by rwa [(chartAt (Space n) x).left_inv hs]) m t v

end

variable [CompactSpace M] [T2Space M]

theorem exists_form (hm : 0 < m) (ht : 0 < logLength t) :
    ∃ Ω : KahlerForm n M, IsFS j m t Ω := by
  choose k hk using fun x => Projective.cover (j x)
  let G : FormField (Space n) M 2 := fun x => mddbar n (weight j m t (k x)) x
  have he (x : M) (i : Fin d) (hi : j x ∈ patch i) :
      G x = mddbar n (weight j m t i) x := hj.agree hi (hk x) m t
  have hl : LocallyPotential G := by
    intro x
    have hu := hj.1.continuousAt.eventually ((open_patch _).eventually_mem (hk x))
    obtain ⟨f, hf, heq⟩ := extend_smooth_germ (hu.mono fun _ hy => hj.smooth hy m t)
    refine ⟨f, hf, ?_⟩
    filter_upwards [hu, heq.eventuallyEq_nhds] with y hy hy'
    exact (he y _ hy).trans (mddbar_congr hy').symm
  let Ω : KahlerForm n M :=
    { toFormField := G
      isPositive' := fun x => hj.positive (hk x) hm ht
      isClosed' := hl.closed
      isSmooth' := hl.smooth }
  exact ⟨Ω, he⟩

end Compatible

theorem IsFS.unique {Ω' : KahlerForm n M} (h : IsFS j m t Ω) (h' : IsFS j m t Ω') :
    Ω = Ω' := by
  apply KahlerForm.ext
  intro y
  obtain ⟨l, hl⟩ := Projective.cover (j y)
  exact (h _ _ hl).trans (h' _ _ hl).symm

end UniformSkoda.MongeAmpere
