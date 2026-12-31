module

public import UniformSkoda.Toroidal.Frames

/-!
# Equations in an affine chart of the closed graph
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open MatrixBox

theorem agree_at_closure {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] [T2Space Z]
    {f g : A → Z} {u : Set A} {p : A} (hp : p ∈ closure u)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : ∀ᶠ q in 𝓝 p, q ∈ u → f q = g q) : f p = g p := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  exact tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt (s := u))
    hg.continuousWithinAt (eventually_nhdsWithin_iff.mpr h)

variable {r M : ℕ} {w : Weight r}

namespace Cells

variable (D : Cells w M) (s : D.tops)

@[fun_prop] theorem continuous_mono (a : Word r) : Continuous (D.mono s a) := by
  unfold mono; fun_prop

@[fun_prop] theorem continuous_project : Continuous (D.project s) := by
  unfold project; fun_prop

@[fun_prop] theorem continuous_parameter : Continuous (D.parameter s) :=
  D.continuous_mono s _

@[fun_prop] theorem continuous_ratio (k : D.Section) : Continuous (fun y => D.ratio s y k) :=
  D.continuous_mono s _

end Cells

variable {X B : Type*} [TopologicalSpace X]

namespace Frames

variable (F : Frames X B w) (D : Cells w M) [Fintype B] {b : B} {s : D.tops}
  {x : X} {p : Target X B D}

omit [Fintype B] in
theorem open_patch (b : B) (s : D.tops) : IsOpen (F.patch D b s) :=
  (isOpen_ne_fun ((F.cutoff b).comp continuous_fst) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

omit [Fintype B] in
theorem continuousAt_row (s : D.tops) (hx : F.ρ b x ≠ 0) (y : D.Affine s) :
    ContinuousAt (Function.uncurry (F.row D b s)) (x,y) := by
  apply continuousAt_pi.mpr
  intro k
  exact ((F.transition b k.1 (D.word k.2) x hx).comp_of_eq
    (continuousAt_fst (p := (x,y))) rfl).mul
    ((D.continuous_ratio s k.2).continuousAt.comp continuousAt_snd)

theorem continuousAt_plot (s : D.tops) (hx : F.ρ b x ≠ 0) (y : D.Affine s) :
    ContinuousAt (Function.uncurry (F.plot D b s)) (x,y) :=
  continuousAt_fst.prodMk (((D.continuous_parameter s).continuousAt.comp
    continuousAt_snd).prodMk ((continuousAt_line (F.row_ne D s hx y)).comp_of_eq
      (F.continuousAt_row D s hx y) rfl))

omit [Fintype B] in
theorem continuousAt_readChart (h : p ∈ F.patch D b s) :
    ContinuousAt (readChart D b s) p := by
  apply continuousAt_pi.mpr
  intro i
  exact (continuous_apply (b,⟨s,some i⟩)).continuousAt.comp
    ((continuousAt_read h.2).comp_of_eq (continuousAt_snd (p := p)).snd rfl)

theorem baseChange (hp : p ∈ F.total D) : F.π p.1 = p.2.1 ^ M :=
  agree_at_closure (f := fun q : Target X B D => F.π q.1) (g := fun q : Target X B D => q.2.1 ^ M)
    hp.2 (F.continuous.continuousAt.comp continuousAt_fst)
    (by fun_prop) (Eventually.of_forall fun _ h => h.2.2.1)

theorem plot_of_locus (s : D.tops) (hp : p ∈ F.locus D) (hx : F.ρ b p.1 ≠ 0) :
    F.plot D b s p.1 (D.torus s (input (F.f b p.1) p.2.1)) = p :=
  (F.plot_torus D s hx hp.2.1 hp.2.2.1).trans hp.2.2.2.symm

theorem read_locus (s : D.tops) (hp : p ∈ F.locus D) (hx : F.ρ b p.1 ≠ 0) :
    readChart D b s p = D.torus s (input (F.f b p.1) p.2.1) :=
  (congrArg (readChart D b s) (F.plot_of_locus D s hp hx).symm).trans (F.read_plot D s hx _)

theorem local_eq (hp : p ∈ F.total D) (h : p ∈ F.patch D b s) :
    F.f b p.1 = D.project s (readChart D b s p) := by
  refine agree_at_closure (f := fun q : Target X B D => F.f b q.1)
    (g := fun q : Target X B D => D.project s (readChart D b s q)) hp.2
    ((F.regular b _ h.1).comp continuousAt_fst)
    ((D.continuous_project s).continuousAt.comp (F.continuousAt_readChart D h)) ?_
  filter_upwards [(F.open_patch D b s).mem_nhds h] with q hq
  intro hq'
  rw [F.read_locus D s hq' hq.1,D.project_torus s hq'.2.1
    ((F.equation _ _ hq.1).trans hq'.2.2.1)]

variable [T2Space X]

theorem plot_read (hp : p ∈ F.total D) (h : p ∈ F.patch D b s) :
    F.plot D b s p.1 (readChart D b s p) = p := by
  refine agree_at_closure (f := fun q : Target X B D => F.plot D b s q.1 (readChart D b s q))
    (g := id) hp.2 ((F.continuousAt_plot D s h.1 (readChart D b s p)).comp_of_eq
      (continuousAt_fst.prodMk (F.continuousAt_readChart D h)) rfl) continuousAt_id ?_
  filter_upwards [(F.open_patch D b s).mem_nhds h] with q hq
  intro hq'
  rw [F.read_locus D s hq' hq.1,F.plot_of_locus D s hq' hq.1]; rfl

end Frames

end UniformSkoda.Toroidal
