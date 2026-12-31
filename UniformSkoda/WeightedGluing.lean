module

public import UniformSkoda.WeightedCanonical
public import UniformSkoda.WeightedOrderUnique
public import UniformSkoda.Strata

/-!
# Gluing the local orders of the canonical divisor

Li, §3.1. Agreement of orders at smooth points implies agreement over
the whole component. The component itself is connected. Any nonempty
overlap on it contains a smooth point of that same component, as a
centred chart at a crossing shows. This permits comparison on open
strata without any connectedness hypothesis on the punctured strata.
-/

public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology

namespace UniformSkoda.Model.Components

variable {X I : Type*} [TopologicalSpace X] {M : Model X} (D : M.Components I)

/-- The smooth part of one component in the chart is precisely the
punctured coordinate hyperplane with the corresponding label. -/
theorem patch_eq {c : Chart X} (hc : c ∈ M.atlas) (j : Option (Fin c.p)) :
    c.patch j = c.region ∩ D.E (D.label c j) ∩ M.regular := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    refine ⟨?_, M.patch_regular hc j hx⟩
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨⟨w, hw.1, rfl⟩, (D.exact_chart c hc w hw.1 _).mpr ⟨j, rfl, hw.2.1⟩⟩
  · rintro _ ⟨⟨⟨w, hw, rfl⟩, he⟩, hr⟩
    obtain ⟨k, hk, hk0⟩ := (D.exact_chart c hc w hw _).mp he
    have hj : w.1 j = 0 := D.inj c hc hk ▸ hk0
    refine ⟨w, ⟨hw, hj, ?_⟩, rfl⟩
    intro i hi hi0
    exact hr.2 ((M.crossing c hc w hw).mpr ⟨i, j, hi, hi0, hj⟩)

/-- Smooth points of the specified branch occur near every point of it. -/
theorem regular_meets {i : I} {U : Set X} (ho : IsOpen U)
    (h : (D.E i ∩ U).Nonempty) : (D.E i ∩ U ∩ M.regular).Nonempty := by
  obtain ⟨x, hx, hu⟩ := h
  obtain ⟨c, hc, rfl⟩ := M.centred x (D.vertical i hx)
  obtain ⟨j, rfl⟩ := (D.mem_center_iff hc i).mp hx
  obtain ⟨y, hy, hy'⟩ := c.patch_meets j (ho.mem_nhds hu)
  rw [D.patch_eq hc j] at hy'
  exact ⟨y, ⟨hy'.1.2, hy⟩, hy'.2⟩

/-- Locally assigned values agreeing on overlaps of smooth faces descend
to the global labels of the connected components. -/
theorem glue {A : Type*} (n : (c : Chart X) → Option (Fin c.p) → A)
    (hconn : ∀ i, IsPreconnected (D.E i))
    (hag : ∀ c ∈ M.atlas, ∀ j, ∀ d ∈ M.atlas, ∀ k,
      D.label c j = D.label d k → (c.patch j ∩ d.patch k).Nonempty → n c j = n d k) :
    ∃ N : I → A, ∀ c ∈ M.atlas, ∀ j, n c j = N (D.label c j) := by
  classical
  have hlocal (i : I) : ∃ a : A, ∀ c ∈ M.atlas, ∀ j, D.label c j = i → n c j = a := by
    obtain ⟨x, hx⟩ := D.nonempty i
    obtain ⟨c, hc, rfl⟩ := M.centred x (D.vertical i hx)
    obtain ⟨j, hj⟩ := (D.mem_center_iff hc i).mp hx
    let V (s : Set A) : Set X := ⋃ d ∈ M.atlas, ⋃ k, ⋃ (_ : D.label d k = i),
      ⋃ (_ : n d k ∈ s), d.region
    have ho (s) : IsOpen (V s) := isOpen_iUnion fun d =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_iUnion fun _ => d.isOpen_region
    have hin {d : Chart X} (hd : d ∈ M.atlas) {k} (hk : D.label d k = i)
        {s} (hs : n d k ∈ s) : d.region ⊆ V s :=
      fun _ h => mem_iUnion₂.mpr ⟨d, hd, mem_iUnion.mpr
        ⟨k, mem_iUnion₂.mpr ⟨hk, hs, h⟩⟩⟩
    let s : Set A := {n c j}
    have hcov : D.E i ⊆ V s ∪ V sᶜ := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := M.centred y (D.vertical i hy)
      obtain ⟨k, hk⟩ := (D.mem_center_iff hd i).mp hy
      by_cases h : n d k ∈ s
      · exact Or.inl (hin hd hk h d.centre_mem)
      · exact Or.inr (hin hd hk (mem_compl h) d.centre_mem)
    refine ⟨n c j, ?_⟩
    intro d hd k hk
    by_contra hbad
    have hmeets := hconn i _ _ (ho s) (ho sᶜ) hcov
      ⟨_, hx, hin hc hj (mem_singleton _) c.centre_mem⟩
      ⟨_, (D.mem_center_iff hd i).mpr ⟨k, hk⟩, hin hd hk (s := sᶜ) hbad d.centre_mem⟩
    obtain ⟨y, ⟨hy, hu, hv⟩, hr⟩ := D.regular_meets ((ho s).inter (ho sᶜ)) hmeets
    simp only [V, mem_iUnion, exists_prop] at hu hv
    obtain ⟨u, hu, l, hl, hn, hyu⟩ := hu
    obtain ⟨v, hv, r, hR, hn', hyv⟩ := hv
    have hp : (u.patch l ∩ v.patch r).Nonempty := by
      rw [D.patch_eq hu, D.patch_eq hv, hl, hR]
      exact ⟨y, ⟨⟨hyu, hy⟩, hr⟩, ⟨⟨hyv, hy⟩, hr⟩⟩
    exact hn' (hag u hu l v hv r (hl.trans hR.symm) hp ▸ hn)
  choose N hN using hlocal
  exact ⟨N, fun c hc j => hN _ c hc j rfl⟩

/-- Factorizations of compatible local sections give a global divisor
without imposing any prior equality of the exponents. -/
theorem global_orders (hconn : ∀ i, IsPreconnected (D.E i))
    {g : (c : Chart X) → Ambient c.p c.q → ℂ}
    (hlocal : ∀ c ∈ M.atlas, ∃ (n : Option (Fin c.p) → ℤ) (φ : Ambient c.p c.q → ℂ),
      ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧ HasOrders (g c) φ n)
    (htrans : ∀ c ∈ M.atlas, ∀ d ∈ M.atlas, ∀ w ∈ ball 0 1, ∀ v ∈ ball 0 1,
      c.map w = d.map v → c.map w ∈ M.regular → CompatibleAt M.π c d (g c) (g d) w v) :
    ∃ N : I → ℤ, ∀ c ∈ M.atlas, ∃ φ : Ambient c.p c.q → ℂ,
      ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧
        HasOrders (g c) φ (fun j => N (D.label c j)) := by
  classical
  choose! n φ hφ hn hg using hlocal
  have hag : ∀ c ∈ M.atlas, ∀ j, ∀ d ∈ M.atlas, ∀ k,
      D.label c j = D.label d k → (c.patch j ∩ d.patch k).Nonempty → n c j = n d k := by
    rintro c hc j d hd k _ ⟨_, ⟨w, hw, rfl⟩, v, hv, h⟩
    have hr := M.patch_regular hc j (show c.map w ∈ c.patch j from ⟨w, hw, rfl⟩)
    exact (htrans c hc d hd w hw.1 v hv.1 h.symm hr).order_eq hc hd hw hv
      (hg c hc) ((hφ c hc).continuousAt (isOpen_ball.mem_nhds hw.1)) (hn c hc w hw.1)
      (hg d hd) ((hφ d hd).continuousAt (isOpen_ball.mem_nhds hv.1)) (hn d hd v hv.1)
  obtain ⟨N, hN⟩ := D.glue n hconn hag
  exact ⟨N, fun c hc => ⟨φ c, hφ c hc, hn c hc, funext (hN c hc) ▸ hg c hc⟩⟩

/-- The Cartesian definition of the volume of a fibre form together with
the local coefficient factorizations supplies the divisor description in
§3.1. No global choice of orders is needed in the hypotheses. -/
theorem canonicalVolume_of_local [MeasurableSpace X] (hconn : ∀ i, IsPreconnected (D.E i))
    {g : (c : Chart X) → Ambient c.p c.q → ℂ}
    (hlocal : ∀ c ∈ M.atlas, ∃ (n : Option (Fin c.p) → ℤ) (φ : Ambient c.p c.q → ℂ),
      ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧ HasOrders (g c) φ n)
    (htrans : ∀ c ∈ M.atlas, ∀ d ∈ M.atlas, ∀ w ∈ ball 0 1, ∀ v ∈ ball 0 1,
      c.map w = d.map v → c.map w ∈ M.regular → CompatibleAt M.π c d (g c) (g d) w v)
    {vol : ℂ → Measure X} (hsupp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (M.fibre t)ᶜ = 0)
    (hvol : ∀ c ∈ M.atlas, c.InducesVolume M vol (g c)) :
    ∃ N : I → ℤ, D.CanonicalVolume vol N := by
  obtain ⟨N, hN⟩ := D.global_orders hconn hlocal htrans
  refine ⟨N, hsupp, ?_⟩
  intro c hc
  obtain ⟨φ, hφ, hn, he⟩ := hN c hc
  exact ⟨g c, φ, hφ, hn, he, hvol c hc⟩

end UniformSkoda.Model.Components
