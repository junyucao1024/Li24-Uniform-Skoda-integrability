module

public import UniformSkoda.Blowup.Coefficients

/-!
# A nonvanishing projective lift and its vertical Levi form
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Blowup

open Manifold IsManifold TopologicalSpace Toroidal Reduction UniformSkoda.TestFunction Principal
open scoped Manifold ContDiff

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : AnalyticManifold.{u} ℂ E} {J : AnalyticManifold.IdealSheaf X}
    {π : AnalyticMap Y X} {x : X} {y : Y} {n c : ℕ}
    {ψ : E ≃L[ℂ] (Fin n → ℂ)}

universe v
variable {B : Type v} [Fintype B] {S : B → System J π} {b : B}

structure Lift (S : B → System J π) (b : B) (y : Y) where
  mem : y ∈ (S b).region
  f : (S b).Product → Index S → ℂ
  smooth : ∀ᶠ p in 𝓝 ((S b).read y), ContDiffAt ℝ ∞ f p
  divides : ∀ᶠ z in 𝓝 y, raw S z = (S b).pivot z • f ((S b).read z)
  vertical : ContDiffAt ℂ 2 (fun v => f ((S b).e (π y),v)) ((S b).ratio y)
  affine : ∀ v i, f ((S b).e (π y),v) ⟨b,i⟩ =
    (S b).cutoff.ρ (π y) * direction v i

theorem nonempty_lift (hy : y ∈ (S b).region) : Nonempty (Lift S b y) := by
  choose u hu he hv using coefficients S hy
  let f : (S b).Product → Index S → ℂ := fun p k =>
    ∑ i, u k i p.1 * direction p.2 i
  refine ⟨⟨hy,f,?_,?_,?_,fun v i => hv ⟨b,i⟩ i rfl v⟩⟩
  · have hp : ContinuousAt (@Prod.fst E (S b).Vertical) ((S b).read y) :=
      continuousAt_fst
    filter_upwards [hp.eventually (eventually_all.mpr hu)] with p hp
    apply contDiffAt_pi.mpr
    intro k
    exact ContDiffAt.sum fun i _ => ((hp k i).comp p contDiffAt_fst).mul
      ((((hol_direction i).of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).restrict_scalars ℝ).contDiffAt.comp
        p contDiffAt_snd)
  · filter_upwards [eventually_all.mpr he] with z hz
    exact funext hz
  apply contDiffAt_pi.mpr
  intro k
  exact ContDiffAt.sum fun i _ => (contDiffAt_const (c := u k i ((S b).e (π y)))).mul
    (((hol_direction i).of_le (by simp : (2 : ℕ∞ω) ≤ ω)).contDiffAt)

namespace Lift

variable (L : Lift S b y)

@[expose] def vector : Y → Index S → ℂ := L.f ∘ (S b).read

@[expose] def potential : (S b).Product → ℝ := fsPotential 1 ∘ L.f

theorem ne : L.vector y ≠ 0 := by
  intro he
  apply (S b).active _ L.mem
  have h := (L.affine ((S b).ratio y) none).symm.trans (congrFun he ⟨b,none⟩)
  simpa only [direction,mul_one,Pi.zero_apply] using h

theorem positive (v : (S b).Vertical) (hv : v ≠ 0) :
    0 < levi (fun w => L.potential ((S b).e (π y),w)) ((S b).ratio y) v := by
  refine fs_positive ((S b).active _ L.mem) L.vertical ⟨b,none⟩ ?_ ?_ hv
  · intro z
    simpa only [direction,mul_one] using L.affine z none
  exact fun i => ⟨⟨b,some i⟩,fun z => L.affine z (some i)⟩

end Lift

end UniformSkoda.Blowup
