module

public import UniformSkoda.Principal.Branches
public import UniformSkoda.Modification.Family

/-!
# A chart carrying the global labels and the actual multiplicities

The total transform may use only some of the boundary components.
Discard precisely those coordinates whose exponent vanishes. The
remaining labels are pairs of a component and its intrinsic order.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Principal

open Manifold IsManifold TopologicalSpace
open scoped Manifold ContDiff

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : AnalyticManifold.{u} ℂ E} {n : ℕ} {π : X → ℂ}
  {J : AnalyticManifold.IdealSheaf X}
  {H : HypersurfaceFamily X} {ψ : E ≃L[ℂ] (Fin n → ℂ)}
  {x : X} {e : OpenPartialHomeomorph X E} {c : {i // x ∈ H.hyp i} → Fin n}
  {I : Type*} {m : I → ℕ} {C : I → Set X}

/-- A monomial chart with global component data. Only the coordinates
appearing in the product have to be centred. -/
@[expose] def Adapted (X : AnalyticManifold.{u} ℂ E) (n : ℕ) (π : X → ℂ)
    (C : I → Set X) (m : I → ℕ) (x : X) : Prop :=
  ∃ (ψ : E ≃L[ℂ] (Fin n → ℂ)) (e : OpenPartialHomeomorph X E),
    e ∈ maximalAtlas 𝓘(ℂ,E) ω X ∧ x ∈ e.source ∧
    ∃ (s : Finset (Fin n)) (l : s ↪ I) (a : X → ℂ),
      (∀ j : s, ψ (e x) j = 0 ∧ 0 < m (l j)) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω a x ∧ a x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, π y = a y * ∏ j : s, ψ (e y) j ^ m (l j) ∧
        ∀ i, y ∈ C i ↔ ∃ j : s, l j = i ∧ ψ (e y) j = 0

/-- Near a chart centre, the intrinsic test for the order gives the
same integer all along the corresponding coordinate hyperplane. -/
theorem order_near (hH : H.IsSnc ψ) (he : H.IsSncChartAt ψ e x c)
    [Fintype {i // x ∈ H.hyp i}] (hj : Factored J H x) (ht : Generated J π) :
    ∃ (b : {i // x ∈ H.hyp i} → ℕ) (u : X → ℂ),
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, π y = u y * ∏ i, ψ (e y) (c i) ^ b i ∧
        ∀ p, y ∈ locus J H p ↔ ∃ i, 0 < b i ∧ (i.val,b i) = p ∧ ψ (e y) (c i) = 0 := by
  obtain ⟨b,hb⟩ := factorization hH he hj
  have : IsDomain (Stalk X x) := isDomain_stalk ψ he.1 he.mem_source
  obtain ⟨u,hu,hn,hf,hi⟩ := ht.unit hb (coord_germ ψ he.1 he.mem_source c b)
  refine ⟨b,u,hu,hn,?_⟩
  filter_upwards [hf,hi,only_through hH x,e.open_source.mem_nhds he.mem_source]
    with y hy hy' hT he'
  have hV := order_in_chart hH he he' b (hy' _ (coord_germ ψ he.1 he' c b))
  refine ⟨hy,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨hp,hk,hp'⟩
    let i : {i // x ∈ H.hyp i} := ⟨p.1,hT _ hp⟩
    have hm : b i = p.2 := (hV i hp).unique hp'
    exact ⟨i,hm.symm ▸ hk,Prod.ext rfl hm,(he.mem_iff i he').mp hp⟩
  · rintro ⟨i,hi,rfl,hz⟩
    have hmem := (he.mem_iff i he').mpr hz
    exact ⟨hmem,hi,hV i hmem⟩

theorem adapted (hH : H.IsSnc ψ) (hj : Factored J H x) (ht : Generated J π) :
    Adapted X n π (locus J H) Prod.snd x := by
  obtain ⟨e,c,he⟩ := hH.exists_isSncChartAt x
  let T := {i // x ∈ H.hyp i}
  let := Fintype.ofInjective c he.injective
  obtain ⟨b,u,hu,hn,hg⟩ := order_near hH he hj ht
  let T' := {i : T // 0 < b i}
  let d : T' ↪ Fin n := ⟨fun i => c i.val,he.injective.comp Subtype.val_injective⟩
  obtain ⟨s,r,hr⟩ := Toroidal.index_finset d
  let l : s ↪ H.ι × ℕ := ⟨fun j => ((r.symm j).val.val,b (r.symm j).val),by
    intro i j he
    exact r.symm.injective (Subtype.ext (Subtype.ext (congrArg Prod.fst he)))⟩
  have hc (i : T') : (r i).val = c i.val := hr _
  have hl (i : T') : l (r i) = (i.val.val,b i.val) := by
    change ((r.symm (r i)).val.val,b (r.symm (r i)).val) = _
    rw [r.symm_apply_apply]
  refine ⟨ψ,e,he.1,he.mem_source,s,l,u,?_,hu,hn,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := r.surjective j
    rw [hc,hl]
    exact ⟨(he.mem_iff i.val he.mem_source).mp i.val.property,i.property⟩
  filter_upwards [hg] with y hy
  constructor
  · rw [hy.1,← Fintype.prod_subtype_mul_prod_subtype (fun i => 0 < b i)]
    have hz : (∏ i : {j // ¬0 < b j}, ψ (e y) (c i.val) ^ b i.val) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [Nat.eq_zero_of_not_pos i.property,pow_zero]
    rw [hz,mul_one]
    apply congrArg (u y * ·)
    exact Fintype.prod_equiv r _ _ fun i => by rw [hc,hl]
  intro p
  rw [hy.2]
  constructor
  · rintro ⟨i,hi,rfl,hz⟩
    exact ⟨r ⟨i,hi⟩,hl _,by rw [hc]; exact hz⟩
  · rintro ⟨j,rfl,hz⟩
    obtain ⟨i,rfl⟩ := r.surjective j
    rw [hc] at hz
    exact ⟨i.val,i.property,(hl _).symm,hz⟩

end UniformSkoda.Principal
