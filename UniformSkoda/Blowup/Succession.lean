module

public import UniformSkoda.Blowup.Metric
public import UniformSkoda.Principal.Succession
public import Hironaka.Manifold.FiniteSuccession.Functor.LocalCover

/-!
# From one blowup to a locally finite embedded resolution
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

theorem stage (S : AnalyticManifold.FiniteSuccession X) (i : Fin (S.length+1)) :
    Liftable E E (S.stageMap i) := by
  induction i using Fin.induction with
  | zero =>
    exact lift_immersion (g := @id X) contMDiff_id fun _ => ⟨id,contMDiffAt_id,Eventually.of_forall fun _ => rfl⟩
  | succ i ih =>
    exact ih.comp (lift_blowup (S.isMonoidal i)) (S.map i).contMDiff.continuous

theorem succession (S : AnalyticManifold.FiniteSuccession X) :
    Liftable E E S.composite := stage S _

theorem extension (P : AnalyticManifold.ExtensionCompatibleFamily X) :
    Liftable E E P.map := by
  intro K T hc hm
  let D : Compacts X := ⟨P.map '' T,hc.image P.map.contMDiff.continuous⟩
  refine of_open_model (local_iso P D) (Principal.injective P D)
    (fun z hz => Principal.in_range P D ⟨z,hz,rfl⟩) hc hm ?_
  have hi : Liftable E E (X.inclusion (P.nhd D)) :=
    lift_immersion (X.inclusion (P.nhd D)).contMDiff fun x =>
      HasAnalyticLeftInverseAt.of_localDiffeomorph (isLocalDiffeomorph_inclusion _ _ x)
  rw [show P.map ∘ P.toSpace D = X.inclusion (P.nhd D) ∘ (P.seq D).composite
    from funext (commutes P D)]
  exact hi.comp (succession (P.seq D)) (P.seq D).composite.contMDiff.continuous

theorem strict_transform (P : AnalyticManifold.ExtensionCompatibleFamily X)
    {Z : Set P.space} (hZ : IsClosedSubmanifold ψ Z c) :
    Liftable (Disc (n-c)) E (P.map ∘ hZ.inclusionMap) :=
  (extension P).comp
    (lift_immersion hZ.inclusionMap.contMDiff (analyticLeftInverseAt_inclusion hZ))
    hZ.inclusionMap.contMDiff.continuous

end UniformSkoda.Blowup
