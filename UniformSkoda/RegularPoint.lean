module

public import UniformSkoda.Model

/-!
# Points with a controlled deficit

Li, §2.3 (Proposition 2.4). Along a filter of nearby fibres, compare a
family of potentials with a common level `b`. Both the upper error and the
deficit are measured in units of `1 / logLength t`. The constants can depend
on a fixed neighbourhood but are independent of the index of the fibre.
-/

public section
open Set Filter
open scoped Topology

namespace UniformSkoda.Model

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (M : Model X)
    (l : Filter ι) (t : ι → ℂ) (u : ι → X → EReal) (b : ι → ℝ)

/-- Every neighbourhood eventually contains a point on each nearby fibre
with bounded scaled deficit from the level `b`. -/
@[expose] def GoodAt (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ D : ℝ, ∀ᶠ n in l, ∃ y ∈ M.fibre (t n) ∩ U,
    ((b n - D / logLength (t n) : ℝ) : EReal) ≤ u n y

/-- In some neighbourhood the scaled excess over `b` is uniformly bounded
above on the nearby fibres. -/
@[expose] def UpperAt (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ C : ℝ, ∀ᶠ n in l, ∀ y ∈ M.fibre (t n) ∩ U,
    u n y ≤ ((b n + C / logLength (t n) : ℝ) : EReal)

theorem isClosed_goodAt : IsClosed {x | M.GoodAt l t u b x} := by
  apply closure_subset_iff_isClosed.mp
  intro x hx U hU
  obtain ⟨y, hy, hg⟩ := mem_closure_iff_nhds.mp hx {y | U ∈ 𝓝 y}
    (eventually_mem_nhds_iff.mpr hU)
  exact hg U hy

theorem isOpen_upperAt : IsOpen {x | M.UpperAt l t u b x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U, hU, C, hC⟩
  exact mem_of_superset (eventually_mem_nhds_iff.mpr hU : {y | U ∈ 𝓝 y} ∈ 𝓝 x)
    (fun _ hy => ⟨U, hy, C, hC⟩)

end UniformSkoda.Model
