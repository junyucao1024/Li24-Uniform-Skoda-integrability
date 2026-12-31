module

public import UniformSkoda.Forms.Overlap
public import UniformSkoda.Forms.AlgebraPullback
public import UniformSkoda.Reduction.AlgebraicFamily
public import UniformSkoda.Forms.GraphChartData

/-!
# Evaluation on a pairwise intersection of projective charts

The two normalizations of a projective point define one point of the
overlap ring. Along an analytic parametrization, differentiating that
point gives a common frame of derivations on which we can evaluate both
algebraic sections.
-/

public section
noncomputable section

open Set MvPolynomial Filter Topology
open scoped ContDiff Manifold

namespace UniformSkoda.Reduction.Projective.Overlap

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n p q : ℕ}

/-- Ambient evaluation on both patches at once. -/
@[expose] def ev (A : CurveChart s) (i j : Fin d) (x : bundle A.U d) : ComplexPoint (Poly R d) :=
  ComplexPoint.polynomialPoint (A.chart (parameter x))
    (fun l => lift (idx i j l.1) (point x) l.2)

variable (A : CurveChart s) (Q : Fin k → MvPolynomial (Fin d) R) {b : Fin k → ℕ}
  (hb : ∀ j, (Q j).IsHomogeneous (b j)) (i j : Fin d)

theorem ev_block (c : Bool) (x : bundle A.U d) (r : MvPolynomial (Fin d) R) :
    ev A i j x (block c r) = ComplexPoint.polynomialPoint
      (A.chart (parameter x)) (lift (idx i j c) (point x)) r := by
  induction r using MvPolynomial.induction_on with
  | C r => simp only [block_C, ev, ComplexPoint.polynomialPoint_C]
  | add _ _ hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X _ l hf => rw [map_mul, map_mul, map_mul, hf, block_X]; simp [ev]

theorem ev_minor (x : bundle A.U d) (l : Fin d × Fin d) :
    ev A i j x (minor l) = 0 := by
  simp only [minor, ev, map_sub, map_mul, ComplexPoint.polynomialPoint_X,
    lift, Pi.smul_apply, smul_eq_mul]
  ring

private theorem mem_idx {x : bundle A.U d} (hi : point x ∈ patch i)
    (hj : point x ∈ patch j) (c : Bool) : point x ∈ patch (idx i j c) := by
  cases c
  · exact hi
  · exact hj

local notation "S₀" => Equations.zeroLocus (Equations.ofPolynomials (U := A.U) A.chart A.holomorphic Q hb)

/-- The affine equations and the minors all vanish on the intersection. -/
theorem ideal_le_ker {x : bundle A.U d} (hx : x ∈ S₀)
    (hi : point x ∈ patch i) (hj : point x ∈ patch j) :
    ideal Q i j ≤ RingHom.ker (ev A i j x).toRingHom := by
  apply Ideal.span_le.mpr
  intro r hr
  change ev A i j x r = 0
  rcases hr with hr | ⟨l, rfl⟩
  · obtain ⟨c, g, hg, rfl⟩ := mem_iUnion.mp hr
    rw [ev_block]
    exact Equations.patchIdeal_le_ker A.chart A.holomorphic Q hb hx
      (mem_idx A i j hi hj c) hg
  · exact ev_minor A i j x l

theorem ev_base (x : bundle A.U d) : ev A i j x (C s) = parameter x := by
  rw [ev, ComplexPoint.polynomialPoint_C]
  exact A.parameter _ (parameter_mem x)

/-- The two ambient evaluations descend to a common complex point of
the localized overlap algebra at every point of the punctured family. -/
theorem exists_point {x : bundle A.U d} (hx : x ∈ S₀)
    (ht : parameter x ≠ 0) (hi : point x ∈ patch i) (hj : point x ∈ patch j) :
    ∃ e : ComplexPoint (Away Q i j s), ∀ r, e (algebraMap _ (Away Q i j s)
      (proj Q i j r)) = ev A i j x r := by
  let g := Ideal.Quotient.liftₐ (ideal Q i j) (ev A i j x)
    (fun _ hr => ideal_le_ker A Q hb i j hx hi hj hr)
  have hg (r) : g (proj Q i j r) = ev A i j x r :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ (ev A i j x)
      (fun _ hr => ideal_le_ker A Q hb i j hx hi hj hr)) r
  obtain ⟨e, he⟩ := ComplexPoint.exists_point_away (base Q i j s) g
    (by rw [base, hg, ev_base]; exact ht)
  exact ⟨e, fun r => (DFunLike.congr_fun he (proj Q i j r)).trans (hg r)⟩

/-- Each polynomial in the two tuples has holomorphic evaluation along
a full-dimensional parametrization through the overlap. -/
theorem differentiableAt_ev {S : Set (bundle A.U d)} {f : Ambient p q → S} {w}
    (hf : ParametrizesAt (bundle A.U d) f w) (hi : point (f w).val ∈ patch i)
    (hj : point (f w).val ∈ patch j) (r : Poly R d) :
    DifferentiableAt ℂ (fun z => ev A i j (f z).val r) w := by
  have hp := contMDiffAt_iff_contDiffAt.mp
    (((contMDiff_parameter A.U d) _).comp (f := Subtype.val ∘ f) w hf.1)
  have h : ComplexPoint.HolomorphicAt
      (fun z => A.chart (parameter (f z).val)) w := fun a =>
    (A.holomorphic _ (parameter_mem (f w).val) a).comp_of_eq hp.analyticAt rfl
  have hl (c : Bool) : AnalyticAt ℂ (fun z => lift (idx i j c) (point (f z).val)) w := by
    have hmem : (f w).val ∈ affineOpen A.U (idx i j c) := mem_idx A i j hi hj c
    have hv := (contMDiffOn_homogeneousLift A.U _).contMDiffAt
      ((affineOpen A.U _).isOpen.mem_nhds hmem)
    exact (contMDiffAt_iff_contDiffAt.mp (hv.comp (f := Subtype.val ∘ f) _ hf.1)).analyticAt
  exact (h.polynomialPoint (v := fun z (l : Bool × Fin d) => lift (idx i j l.1)
    (point (f z).val) l.2) (fun l => (ComplexPoint.analyticAt_proj l.2 _).comp_of_eq
      (hl l.1) rfl) r).differentiableAt

/-- Evaluations of the common polynomial algebra and its derivatives
factor through the tangent frame of a single point in the overlap. -/
theorem exists_frame (hd : p + q + 1 = n) (f : Ambient p q → S₀) {w}
    (hf : ParametrizesAt (bundle A.U d) f w) (ht : parameter (f w).val ≠ 0)
    (hi : point (f w).val ∈ patch i) (hj : point (f w).val ∈ patch j) :
    ∃ (x : ComplexPoint (Away Q i j s)) (v : Fin n → TangentDerivation x),
      (∀ r, x (algebraMap _ _ (proj Q i j r)) = ev A i j (f w).val r) ∧
      (∀ r l, v l (algebraMap _ _ (proj Q i j r)) =
        fderiv ℂ (fun z => ev A i j (f z).val r) w (ambientBasis hd l)) ∧
      x (algebraMap _ _ (base Q i j s)) = parameter (f w).val := by
  have hc := hf.1.continuousAt
  have hp : ∀ᶠ z in 𝓝 w, ∃ x : ComplexPoint (Away Q i j s),
      ∀ r, x (algebraMap _ _ (proj Q i j r)) = ev A i j (f z).val r := by
    filter_upwards [hc.eventually ((affineOpen A.U i).isOpen.eventually_mem hi),
      hc.eventually ((affineOpen A.U j).isOpen.eventually_mem hj),
      ((contMDiff_parameter A.U d).continuous.continuousAt.comp hc).eventually_ne ht]
        with z hzi hzj hzt
    exact exists_point A Q hb i j (f z).property hzt hzi hzj
  obtain ⟨x, v, hx, hv⟩ := exists_tangentFrame hd (base Q i j s) (proj Q i j)
    (proj_surjective Q i j) (ev A i j) (Subtype.val ∘ f) (differentiableAt_ev A i j hf hi hj) hp
  exact ⟨x, v, hx, hv, (hx (C s)).trans (ev_base A i j _)⟩

end UniformSkoda.Reduction.Projective.Overlap
