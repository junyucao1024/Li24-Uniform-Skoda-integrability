module

public import UniformSkoda.TestFunction.MetricMatrix
public import UniformSkoda.TestFunction.Pointwise
public import UniformSkoda.Snc.Family

/-!
# A Hermitian metric on the adapted charts

Only continuity and strict positivity of the metric are needed for the
differential estimates in Lemma 2.1. The transition law is imposed on
the total space before restriction to the fibres.
-/

public section
noncomputable section

open Set Metric Matrix
open scoped ComplexOrder

namespace UniformSkoda.TestFunction

variable {p q : ℕ}

/-- Ambient coordinates indexed by the divisorial and transverse variables. -/
@[expose] def coords : Ambient p q →ₗ[ℂ] (Option (Fin p) ⊕ Fin q → ℂ) where
  toFun v := Sum.elim v.1 v.2
  map_add' v w := by ext i; cases i <;> rfl
  map_smul' c v := by ext i; cases i <;> rfl

@[simp] theorem coords_inl (v : Ambient p q) (i : Option (Fin p)) :
    coords v (.inl i) = v.1 i := rfl

@[simp] theorem coords_inr (v : Ambient p q) (i : Fin q) :
    coords v (.inr i) = v.2 i := rfl

theorem coords_injective : Function.Injective (coords (p := p) (q := q)) := by
  intro v w he
  exact Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun i => congrFun he (.inr i))

end UniformSkoda.TestFunction

namespace UniformSkoda.Snc.Family

open UniformSkoda.TestFunction

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}

/-- Compatible positive Hermitian matrices in ambient coordinates. The
values outside the closed polydiscs are arbitrary. -/
structure AmbientMetric (S : Family E X I d) where
  gram : ∀ P : S.Polydisc, Ambient P.p P.q →
    Matrix (Option (Fin P.p) ⊕ Fin P.q) (Option (Fin P.p) ⊕ Fin P.q) ℂ
  continuous : ∀ P, ContinuousOn (gram P) (closedBall 0 1)
  positive : ∀ P z, z ∈ closedBall 0 1 → (gram P z).PosDef
  overlap : ∀ (P R : S.Polydisc) (z : Ambient P.p P.q) (w : Ambient R.p R.q),
    z ∈ ball 0 1 → w ∈ ball 0 1 → R.map w = P.map z → ∀ v u : Ambient P.p P.q,
      let L := fderiv ℂ (R.map.symm ∘ P.map) z
      star (coords (L v)) ⬝ᵥ (gram R w *ᵥ coords (L u)) =
        star (coords v) ⬝ᵥ (gram P z *ᵥ coords u)

namespace AmbientMetric

variable {S : Family E X I d} (G : S.AmbientMetric)

/-- The squared norm of a tangent vector in the coordinate metric. -/
@[expose] def lengthSq (P : S.Polydisc) (z : Ambient P.p P.q) : Ambient P.p P.q → ℝ :=
  matrixLength (G.gram P z) ∘ coords

theorem hermitian (P : S.Polydisc) {z : Ambient P.p P.q} (hz : z ∈ closedBall 0 1) :
    IsHermitian (G.lengthSq P z) :=
  isHermitian_matrixLength_comp (G.positive P z hz) _ coords_injective

theorem change (P R : S.Polydisc) {z : Ambient P.p P.q} {w : Ambient R.p R.q}
    (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) (he : R.map w = P.map z) (v : Ambient P.p P.q) :
    G.lengthSq R w (fderiv ℂ (R.map.symm ∘ P.map) z v) = G.lengthSq P z v :=
  congrArg Complex.re (G.overlap P R z w hz hw he v v)

theorem bounds (P : S.Polydisc) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ closedBall 0 1, ∀ v,
      ‖v‖ ^ 2 ≤ B * G.lengthSq P z v ∧ G.lengthSq P z v ≤ B * ‖v‖ ^ 2 := by
  let K := ↥(closedBall (0 : Ambient P.p P.q) 1)
  let A := fun k : K => G.gram P k.val
  have hc : Continuous A := (G.continuous P).domRestrict
  have hc' := continuous_matrixLength A (fun i j => by fun_prop)
  have hQ : Continuous (Function.uncurry (fun k : K => G.lengthSq P k.val)) := by
    have hcoord : Continuous (coords (p := P.p) (q := P.q)) :=
      coords.continuous_of_finiteDimensional
    exact hc'.comp (continuous_fst.prodMk (hcoord.comp continuous_snd))
  obtain ⟨B, hB, hb⟩ := uniform_metric_bounds _ hQ (fun k => G.hermitian P k.property)
  exact ⟨B, hB, fun z hz => hb ⟨z, hz⟩⟩

end AmbientMetric
end UniformSkoda.Snc.Family
