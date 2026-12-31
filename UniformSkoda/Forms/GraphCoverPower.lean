module

public import UniformSkoda.Forms.GraphChart

/-!
# Relative graphs in a power chart

Li §§3.1–3.2. Over a nonzero parameter all independent powers have
holomorphic local inverses. Composing such an inverse with the product
fibre and the ambient power map gives a graph through the specified
point of the original fibre. The monomial equation gives a nonzero
partial derivative in the dependent direction.
-/

public section
noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace UniformSkoda.GraphChart

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n p q N : ℕ}
  {m e : Option (Fin p) → ℕ} {a b τ : ℂ}

/-- The graph chart exists at each point supplied by the independent
power parametrization. No choice of a global branch of roots is needed. -/
theorem exists_of_power (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hdim : p + q + 1 = n + 1) (f : Ambient p q → S)
    (hinj : InjOn f (Branches.punctured p q))
    (hf : ∀ w ∈ Branches.punctured p q, ParametrizesAt M f w ∧ t (f w) ≠ 0)
    (hbase : ∀ w ∈ Branches.punctured p q, t (f w) = a * ∏ i, w.1 i ^ m i)
    (hm : 0 < m none) (he : ∀ i, 0 < e i) (hem : ∀ i, e i * m i = N)
    (hab : b ^ N = a) (hb : b ≠ 0) (hτ : τ ≠ 0)
    {z : LogSpace p q} (hz : z ∈ independentDomain p q (τ / b)) :
    ∃ D : GraphChart M S t n (τ ^ N),
      f (powerCoordinates e (cartesianFibre (τ / b) z)) ∈ (D.f ∘ D.σ) '' D.U := by
  obtain ⟨W, r, hzW, hW, hsub, hr, hrd⟩ := local_inverse_independentPowers he hz
  let U := independentPowers e '' W
  let σ := powerCoordinates e ∘ cartesianFibre (τ / b) ∘ r
  obtain ⟨hd, hmaps, hproj, heq⟩ := powerFibre_graph he hem hab hb hτ hsub hr hrd
  have hσ (y) (hy : y ∈ U) : t (f (σ y)) = τ ^ N :=
    (hbase _ (hmaps hy)).trans (heq y hy)
  have hne (y) (hy : y ∈ U) : basePartial (fun x : S => t x) f (σ y) ≠ 0 := by
    rw [basePartial_eq (t := fun x : S => t x) (f := f) (w := σ y)
      (Branches.isOpen_punctured p q) (hmaps hy) hbase]
    apply left_ne_zero_of_mul (b := (σ y).1 none)
    rw [weightedVerticalDerivative_mul a hm, ← hbase (σ y) (hmaps hy), hσ y hy]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hτ)
  let D : GraphChart M S t n (τ ^ N) := ⟨p, q, Nat.succ.inj hdim, f, Branches.punctured p q,
    Branches.isOpen_punctured p q, hinj, hf, contDiffOn_parametrized_base ht hf, U,
    isOpenMap_independentPowers he W hW, σ, hd, hmaps, hproj, hσ, hne⟩
  refine ⟨D, independentPowers e z, mem_image_of_mem _ hzW, ?_⟩
  change f (σ (independentPowers e z)) = _
  simp only [σ, Function.comp_apply, hr hzW]

end UniformSkoda.GraphChart
