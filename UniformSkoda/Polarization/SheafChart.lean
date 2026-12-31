module

public import UniformSkoda.Polarization.Bundle
public import StacksFrontier.AlgebraicGeometry.AmpleTheory.Basic

/-!
# Affine trivializations of an invertible sheaf

Use the sectionwise trivializations of Axiom Stacks. The transition from
frame `u` to frame `t` is the coordinate in frame `t` of the basis of `u`.
Computing coordinates in two successive frames gives the cocycle relation
and its inverse. The affine cover is chosen once for the original sheaf.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.NonvanishingOpen

namespace UniformSkoda.Polarization.Sheaf

variable {X : Scheme.{0}} {M : X.Modules} {U V W Y : X.Opens}

/-- Axiom's sectionwise linear trivialization of a sheaf on an open. -/
abbrev Triv (M : X.Modules) (U : X.Opens) :=
  Stacks.SheafDescent.Trivialization X.presheaf M.val U

/-- Coordinate of the basis of `u` in the frame `t`, over any common open. -/
@[expose] def transition (t : Triv M U) (u : Triv M V) (h : W ≤ U) (k : W ≤ V) :
    Γ(X, W) :=
  triv t (homOfLE h) (M.presheaf.map (homOfLE k).op (basis u))

theorem change_coordinates (t : Triv M U) (u : Triv M V) (h : W ≤ U) (k : W ≤ V)
    (s : Γ(M, W)) :
    triv t (homOfLE h) s = transition t u h k * triv u (homOfLE k) s := by
  conv_lhs => rw [Stacks.SectionProduct.eq_triv_smul_res_basis u (homOfLE k) s]
  rw [triv_smul, mul_comm]
  rfl

theorem res_transition (t : Triv M U) (u : Triv M V) (h : W ≤ U) (k : W ≤ V) (l : Y ≤ W) :
    res l (transition t u h k) = transition t u (l.trans h) (l.trans k) := by
  unfold transition
  change X.presheaf.map (homOfLE l).op _ = _
  rw [← triv_res t (homOfLE h) (homOfLE l) (homOfLE (l.trans h))]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem transition_self (t : Triv M U) (h : W ≤ U) : transition t t h h = 1 :=
  triv_res_basis t (homOfLE h)

theorem transition_mul (t : Triv M U) (u : Triv M V) (v : Triv M Y)
    (h : W ≤ U) (k : W ≤ V) (l : W ≤ Y) :
    transition t u h k * transition u v k l = transition t v h l :=
  (change_coordinates t u h k (M.presheaf.map (homOfLE l).op (basis v))).symm

/-- The transition on the whole overlap as a unit. -/
@[expose] def transitionUnit (t : Triv M U) (u : Triv M V) : Γ(X, U ⊓ V)ˣ where
  val := transition t u inf_le_left inf_le_right
  inv := transition u t inf_le_right inf_le_left
  val_inv := by rw [transition_mul, transition_self]
  inv_val := by rw [transition_mul, transition_self]

theorem res_transitionUnit (t : Triv M U) (u : Triv M V) (h : W ≤ U) (k : W ≤ V) :
    res (le_inf h k) (transitionUnit t u).val = transition t u h k :=
  res_transition t u inf_le_left inf_le_right _

variable (L : X.Modules) [IsInvertibleModule X L]

/-- A trivializing affine neighbourhood of each point in the original
scheme, supplied by Axiom Stacks. -/
theorem exists_chart (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ Nonempty (Triv L U) := by
  obtain ⟨V, hv, hx, _, ht⟩ :=
    Stacks.AmpleTheory.exists_affineOpen_trivialization L (Opens.mem_top x)
  exact ⟨V, hv, hx, ht⟩

@[expose] def chartOpen (x : X) : X.Opens := (exists_chart L x).choose

theorem chartOpen_affine (x : X) : IsAffineOpen (chartOpen L x) :=
  (exists_chart L x).choose_spec.1

theorem mem_chartOpen (x : X) : x ∈ chartOpen L x :=
  (exists_chart L x).choose_spec.2.1

theorem chartOpen_cover : ⨆ x : X, chartOpen L x = ⊤ :=
  top_unique fun x _ => (le_iSup (chartOpen L) x) (mem_chartOpen L x)

/-- A chosen sectionwise trivialization on this affine neighbourhood. -/
@[expose] def chart (x : X) : Triv L (chartOpen L x) :=
  Classical.choice (exists_chart L x).choose_spec.2.2

/-- Affine transition functions for the given invertible sheaf. -/
@[expose] def bundle : Bundle X ↥X where
  U := chartOpen L
  cover := chartOpen_cover L
  affine := chartOpen_affine L
  g i j := transitionUnit (chart L i) (chart L j)
  change i j k W hi hj hk := by
    rw [res_transitionUnit _ _ hi hj, res_transitionUnit _ _ hj hk,
      res_transitionUnit _ _ hi hk, transition_mul]

theorem bundle_transition (i j : X) (hi : W ≤ (bundle L).U i) (hj : W ≤ (bundle L).U j) :
    res (le_inf hi hj) ((bundle L).g i j).val = transition (chart L i) (chart L j) hi hj :=
  res_transitionUnit _ _ _ _

end UniformSkoda.Polarization.Sheaf
