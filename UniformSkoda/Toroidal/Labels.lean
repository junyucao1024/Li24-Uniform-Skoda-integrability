module

public import UniformSkoda.Toroidal.Manifold

/-!
# The global vertical divisors of a modification

Discard unused rays. A ray can occur in two different local equations
only with the same multiplicity, and all local branches keep their
global labels.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open MatrixBox

variable {X B : Type*} [MetricSpace X] {r M : ℕ} {w : Weight r}

namespace Frames

variable (F : Frames X B w) (D : Cells w M) [Fintype B]

/-- The union of the chart hyperplanes labelled by a given ray. -/
@[expose] def divisor (v : Vec r) : Set (F.Space D) :=
  {q | ∃ b, ∃ s : D.tops, q.val ∈ F.patch D b s ∧
    ∃ i : s.val, i.val = v ∧ readChart D b s q.val i = 0}

/-- Keep precisely the divisors which occur. -/
abbrev Label := {v : Vec r // (F.divisor D v).Nonempty}

@[expose] def component (i : F.Label D) := F.divisor D i.val

@[expose] def mult (i : F.Label D) : ℕ := (w.ht i.val / (M : ℤ)).toNat

instance finite_label : Finite (F.Label D) := by
  have h : {v : Vec r | (F.divisor D v).Nonempty} ⊆
      range (fun a : D.Ray => a.2.val) := by
    rintro v ⟨q,b,s,_,i,rfl,_⟩
    exact ⟨⟨s,i⟩,rfl⟩
  exact ((finite_range _).subset h).to_subtype

theorem in_divisor {q : F.Space D} {b : B} {s : D.tops}
    (h : q.val ∈ F.patch D b s) (v : Vec r) : q ∈ F.divisor D v ↔
    ∃ i : s.val, i.val = v ∧ readChart D b s q.val i = 0 := by
  refine ⟨?_,fun he => ⟨_,_,h,he⟩⟩
  rintro ⟨c,t,ht,j,rfl,hj⟩
  exact (F.zero_change D h ht j).mp hj

theorem positive (i : F.Label D) : 0 < F.mult D i := by
  obtain ⟨q,b,s,_,j,hj,_⟩ := i.property
  have h := D.order_pos s j
  rw [mult,← hj]
  unfold Cells.order at h
  omega

theorem reduced (h : D.Reduced) (i : F.Label D) : F.mult D i = 1 := by
  obtain ⟨q,b,s,_,j,hj,_⟩ := i.property
  rw [mult,← hj]
  change (D.order s j).toNat = 1
  rw [D.order_one s h]; rfl

theorem vertical (i : F.Label D) : F.component D i ⊆ F.base D ⁻¹' {0} := by
  rintro q ⟨b,s,h,j,_,hz⟩
  have he := congrArg (fun p => p.2.1) (F.plot_read D q.property h)
  change F.base D q = 0
  change D.parameter s _ = F.base D q at he
  rw [← he]
  exact by_contra fun hn => (D.parameter_ne_iff _ _).mp hn j hz

/-- The branch labelling of any fixed chart through a point. -/
@[expose] def labels {q : F.Space D} {b : B} {s : D.tops}
    (h : q.val ∈ F.patch D b s) :
    D.Active s (readChart D b s q.val) ↪ F.Label D where
  toFun i := ⟨i.val.val,q,b,s,h,i.val,rfl,i.property⟩
  inj' _ _ he := Subtype.ext (Subtype.ext (congrArg (fun u : F.Label D => u.val) he))

theorem label_order {q : F.Space D} {b : B} {s : D.tops}
    (h : q.val ∈ F.patch D b s) (i : D.Active s (readChart D b s q.val)) :
    F.mult D (F.labels D h i) = (D.order s i.val).toNat := rfl

theorem labels_near {q : F.Space D} {b : B} {s : D.tops}
    (h : q.val ∈ F.patch D b s) :
    ∀ᶠ p in 𝓝 q, ∀ i, p ∈ F.component D i ↔ ∃ j, F.labels D h j = i ∧
      readChart D b s p.val j.val = 0 := by
  have hc := (F.continuousAt_readChart D h).comp continuousAt_subtypeVal
  have hh : ∀ᶠ p in 𝓝 q, ∀ j : s.val, readChart D b s p.val j = 0 →
      readChart D b s q.val j = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : readChart D b s q.val j = 0
    · exact Eventually.of_forall fun _ _ => hj
    exact ((continuousAt_pi.mp hc j).eventually_ne hj).mono fun _ hn hz => (hn hz).elim
  filter_upwards [hh,continuousAt_subtypeVal.eventually ((F.open_patch D b s).eventually_mem h)]
    with p hp hp'
  intro i
  rw [component,F.in_divisor D (q := p) hp']
  exact ⟨fun ⟨j,hj,hz⟩ => ⟨⟨j,hp j hz⟩,Subtype.ext hj,hz⟩,fun ⟨j,hj,hz⟩ =>
    ⟨j.val,congrArg Subtype.val hj,hz⟩⟩

end Frames

end UniformSkoda.Toroidal
