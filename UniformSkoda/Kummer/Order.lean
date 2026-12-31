module

public import UniformSkoda.Kummer.Space

/-!
# Vanishing order on a normal crossings model

In the reduction of Li §3.2 we need a common multiple of the multiplicities
in all centred charts, and a chart-independent crossing locus. Along a line
transverse to every local component, the exponent is the sum of the local
multiplicities. After any differentiable coordinate change a vanishing
coordinate along that line has a continuous quotient by the line parameter.
This gives both inequalities for invariance of the order on overlaps.
-/

public section
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace UniformSkoda.MonomialChart

variable {X : Type*} [TopologicalSpace X] {π : X → ℂ}

/-- Local differentiability of the changes between monomial charts. -/
@[expose] def Compatible (s : Set (MonomialChart π)) : Prop :=
  ∀ d ∈ s, ∀ d' ∈ s, ∀ z ∈ ball 0 1, ∀ z' ∈ ball 0 1, d.c.map z = d'.c.map z' →
    ∃ f : Ambient d.c.p d.c.q → Ambient d'.c.p d'.c.q,
      DifferentiableAt ℂ f z ∧ f z = z' ∧ ∀ᶠ w in 𝓝 z, d.c.map w = d'.c.map (f w)

/-- Sum of the multiplicities of the local components passing through a point. -/
@[expose] def order (d : MonomialChart π) (z : Ambient d.c.p d.c.q) : ℕ :=
  ∑ i, if z.1 i = 0 then d.m i else 0

private theorem factor_on_curve (d : MonomialChart π) {g : ℂ → Ambient d.c.p d.c.q}
    (hg : DifferentiableAt ℂ g 0) :
    ∃ H : ℂ → ℂ, ContinuousAt H 0 ∧
      ∀ t, d.c.a * (∏ i, (g t).1 i ^ d.m i) = t ^ d.order (g 0) * H t := by
  let u (i : Option (Fin d.c.p)) (t : ℂ) := (g t).1 i
  let v (i : Option (Fin d.c.p)) := if u i 0 = 0 then dslope (u i) 0 else u i
  have hv (i) : ContinuousAt (v i) 0 := by
    have hu : DifferentiableAt ℂ (u i) 0 := differentiableAt_pi.mp hg.fst i
    unfold v
    split
    · exact continuousAt_dslope_same.mpr hu
    · exact hu.continuousAt
  refine ⟨fun t => d.c.a * ∏ i, v i t ^ d.m i, continuousAt_const.mul ?_, ?_⟩
  · exact tendsto_finsetProd (f := fun i t => v i t ^ d.m i)
      (a := fun i => v i 0 ^ d.m i) _ fun i _ => (hv i).pow _
  intro t
  rw [mul_left_comm (t ^ _), order, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change u i t ^ d.m i = t ^ (if u i 0 = 0 then d.m i else 0) * v i t ^ d.m i
  by_cases hi : u i 0 = 0
  · have h := sub_smul_dslope (u i) 0 t
    rw [sub_zero, hi, sub_zero, smul_eq_mul] at h
    rw [ite_eq_left hi, show v i = dslope (u i) 0 from ite_eq_left hi, ← mul_pow, h]
  · simp only [v, ite_eq_right hi, pow_zero, one_mul]

private theorem pow_order_le {m n : ℕ} {H : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hH : ContinuousAt H 0) (he : ∀ᶠ t in 𝓝 (0 : ℂ), t ^ m * a = t ^ n * H t) :
    n ≤ m := by
  by_contra! h
  have ht : Tendsto (fun t : ℂ => t ^ (n - m) * H t) (𝓝[≠] 0) (𝓝 0) := by
    have h' := (tendsto_id (α := ℂ) (x := 𝓝 0)).pow (n - m)
    rw [zero_pow (Nat.sub_pos_of_lt h).ne'] at h'
    simpa only [id_eq, zero_mul] using (h'.mul hH.tendsto).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  apply ha
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht he
  apply mul_left_cancel₀ (pow_ne_zero m (show t ≠ 0 from ht))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le, he]

private theorem order_le_of_transition {d d' : MonomialChart π}
    {z : Ambient d.c.p d.c.q} {z' : Ambient d'.c.p d'.c.q}
    (hz : z ∈ ball 0 1) (hz' : z' ∈ ball 0 1)
    {f : Ambient d.c.p d.c.q → Ambient d'.c.p d'.c.q} (hf : DifferentiableAt ℂ f z)
    (he : f z = z') (hmap : ∀ᶠ w in 𝓝 z, d.c.map w = d'.c.map (f w)) :
    d'.order z' ≤ d.order z := by
  let L : ℂ → Ambient d.c.p d.c.q := fun t => (fun i => if z.1 i = 0 then t else z.1 i, z.2)
  have h0 : L 0 = z := Prod.ext (funext fun i => by by_cases hi : z.1 i = 0 <;> simp [L, hi]) rfl
  have hL : DifferentiableAt ℂ L 0 := by
    refine DifferentiableAt.prodMk (differentiableAt_pi.mpr ?_) (differentiableAt_const _)
    intro i
    by_cases hi : z.1 i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop
  have hLf : DifferentiableAt ℂ (f ∘ L) 0 := (show DifferentiableAt ℂ f (L 0) by
    rwa [h0]).comp _ hL
  obtain ⟨H, hH, hfactor⟩ := factor_on_curve d' hLf
  have ha : d.c.a * (∏ i, (L 1).1 i ^ d.m i) ≠ 0 := by
    refine mul_ne_zero d.c.a_ne (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_)
    by_cases hi : z.1 i = 0 <;> simp [L, hi]
  apply pow_order_le ha hH
  have h₁ : Tendsto L (𝓝 0) (𝓝 z) := h0 ▸ hL.continuousAt.tendsto
  have h₂ : Tendsto (f ∘ L) (𝓝 0) (𝓝 z') := he ▸ hf.continuousAt.tendsto.comp h₁
  filter_upwards [h₁.eventually (isOpen_ball.eventually_mem hz),
    h₂.eventually (isOpen_ball.eventually_mem hz'), h₁.eventually hmap] with t ht ht' hm
  have h := hfactor t
  rw [Function.comp_apply, Function.comp_apply, h0, he, ← d'.equation (f (L t)) ht', ← hm,
    d.equation _ ht] at h
  rw [← h, mul_left_comm (t ^ _), order, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : z.1 i = 0 <;> simp [L, hi]

/-- The order does not depend on the monomial chart. -/
theorem order_eq {s : Set (MonomialChart π)} (hc : Compatible s)
    {d d' : MonomialChart π} (hd : d ∈ s) (hd' : d' ∈ s)
    {z : Ambient d.c.p d.c.q} {z' : Ambient d'.c.p d'.c.q}
    (hz : z ∈ ball 0 1) (hz' : z' ∈ ball 0 1) (he : d.c.map z = d'.c.map z') :
    d.order z = d'.order z' := by
  obtain ⟨f, hf, hfz, hfm⟩ := hc d hd d' hd' z hz z' hz' he
  obtain ⟨g, hg, hgz, hgm⟩ := hc d' hd' d hd z' hz' z hz he.symm
  exact le_antisymm (order_le_of_transition hz' hz hg hgz hgm)
    (order_le_of_transition hz hz' hf hfz hfm)

theorem central_iff (d : MonomialChart π) {z : Ambient d.c.p d.c.q}
    (hz : z ∈ ball 0 1) : π (d.c.map z) = 0 ↔ ∃ i, z.1 i = 0 := by
  rw [d.equation z hz, mul_eq_zero, or_iff_right d.c.a_ne, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, by_contra fun h => pow_ne_zero _ h hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ _, by rw [hi, zero_pow (d.positive i).ne']⟩

theorem order_zero (d : MonomialChart π) : d.order 0 = ∑ i, d.m i := by
  simp [order]

theorem order_le_zero (d : MonomialChart π) (z : Ambient d.c.p d.c.q) :
    d.order z ≤ d.order 0 := by
  rw [d.order_zero]
  exact Finset.sum_le_sum fun i _ => by split <;> simp

/-- Compactness bounds the multiplicities of all charts, including those
outside a chosen finite subcover. -/
theorem exists_bound (s : Set (MonomialChart π)) (hK : IsCompact (π ⁻¹' {0}))
    (hcover : ∀ x, π x = 0 → ∃ d ∈ s, d.c.map 0 = x) (hc : Compatible s) :
    ∃ B : ℕ, ∀ d ∈ s, ∀ i, d.m i ≤ B := by
  let U (d : s) := d.val.c.map '' ball 0 1
  have ho (d : s) : IsOpen (U d) := d.val.c.opens _ isOpen_ball (Subset.refl _)
  have hu : π ⁻¹' {0} ⊆ ⋃ d, U d := by
    intro x hx
    obtain ⟨d, hd, he⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨⟨d, hd⟩, 0, mem_ball_self zero_lt_one, he⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U ho hu
  refine ⟨∑ d ∈ t, d.val.order 0, ?_⟩
  intro d hd i
  have h0 : (0 : Ambient d.c.p d.c.q) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hz : π (d.c.map 0) = 0 := (d.central_iff h0).mpr ⟨none, rfl⟩
  obtain ⟨e, he, z, hz', hez⟩ := mem_iUnion₂.mp (ht (show d.c.map 0 ∈ π ⁻¹' {0} from hz))
  calc
    d.m i ≤ d.order 0 := by
      rw [d.order_zero]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = e.val.order z := order_eq hc hd e.property h0 hz' hez.symm
    _ ≤ e.val.order 0 := e.val.order_le_zero z
    _ ≤ _ := Finset.single_le_sum (f := fun c : s => c.val.order 0)
      (fun _ _ => Nat.zero_le _) he

/-- A single finite base change works on the whole atlas in Li §3.2. -/
theorem exists_ramification (s : Set (MonomialChart π)) (hK : IsCompact (π ⁻¹' {0}))
    (hcover : ∀ x, π x = 0 → ∃ d ∈ s, d.c.map 0 = x) (hc : Compatible s) :
    ∃ R : Ramification π, R.atlas = s := by
  obtain ⟨B, hB⟩ := exists_bound s hK hcover hc
  exact ⟨⟨B.factorial, Nat.factorial_pos B, s,
    fun d hd i => Nat.dvd_factorial (d.positive i) (hB d hd i)⟩, rfl⟩

/-- The common order of the parameter at each point in the chart union.
Only its values inside that union are used. -/
@[expose] def orderAt (s : Set (MonomialChart π)) (x : X) : ℕ :=
  sSup {n | ∃ d ∈ s, ∃ z ∈ ball 0 1, d.c.map z = x ∧ d.order z = n}

theorem orderAt_map {s : Set (MonomialChart π)} (hc : Compatible s)
    {d : MonomialChart π} (hd : d ∈ s) {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1) :
    orderAt s (d.c.map z) = d.order z := by
  unfold orderAt
  refine Eq.trans (congrArg sSup ?_) (sSup_singleton (a := d.order z))
  ext n
  constructor
  · rintro ⟨d', hd', z', hz', he, rfl⟩
    exact order_eq hc hd' hd hz' hz he
  · rintro (rfl : n = d.order z)
    exact ⟨d, hd, z, hz, rfl, rfl⟩

private theorem eventually_map (d : MonomialChart π) {z : Ambient d.c.p d.c.q}
    (hz : z ∈ ball 0 1) {P : X → Prop}
    (h : ∀ᶠ w in 𝓝 z, w ∈ ball 0 1 → P (d.c.map w)) :
    ∀ᶠ y in 𝓝 (d.c.map z), P y := by
  obtain ⟨V, hV, ho, hm⟩ := _root_.mem_nhds_iff.mp (h.and (isOpen_ball.eventually_mem hz))
  have hvo := d.c.opens V ho (fun _ hw => (hV hw).2)
  filter_upwards [hvo.eventually_mem (mem_image_of_mem d.c.map hm)] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact (hV hw).1 (hV hw).2

private theorem eventually_zero_subset {p q : ℕ} (z : Ambient p q) :
    ∀ᶠ w in 𝓝 z, ∀ i, w.1 i = 0 → z.1 i = 0 := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : z.1 i = 0
  · exact Eventually.of_forall fun _ _ => hi
  have h : ContinuousAt (fun w : Ambient p q => w.1 i) z := by fun_prop
  filter_upwards [h.eventually_ne hi] with w hw
  exact fun he => (hw he).elim

/-- The order of the parameter is upper semicontinuous in a chart. -/
theorem eventually_orderAt_le {s : Set (MonomialChart π)} (hc : Compatible s)
    {d : MonomialChart π} (hd : d ∈ s) {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1) :
    ∀ᶠ y in 𝓝 (d.c.map z), orderAt s y ≤ orderAt s (d.c.map z) := by
  apply eventually_map d hz
  filter_upwards [eventually_zero_subset z] with w hw hm
  rw [orderAt_map hc hd hm, orderAt_map hc hd hz]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : w.1 i = 0
  · simp [hi, hw i hi]
  · simp [hi]

private theorem locally_constant_of_no_crossing {s : Set (MonomialChart π)} (hc : Compatible s)
    {d : MonomialChart π} (hd : d ∈ s) {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1)
    (hn : ¬ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0) :
    ∀ᶠ y in 𝓝 (d.c.map z), π y = 0 → orderAt s y = orderAt s (d.c.map z) := by
  apply eventually_map d hz
  filter_upwards [eventually_zero_subset z] with w hw hm hy
  obtain ⟨i, hi⟩ := (d.central_iff hm).mp hy
  rw [orderAt_map hc hd hm, orderAt_map hc hd hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : w.1 j = 0 ↔ z.1 j = 0 := by
    refine ⟨hw j, fun hj => ?_⟩
    have hji : j = i := by_contra fun h => hn ⟨j, i, h, hj, hw i hi⟩
    rwa [hji]
  simp only [he]

private theorem not_locally_constant_of_crossing {s : Set (MonomialChart π)} (hc : Compatible s)
    {d : MonomialChart π} (hd : d ∈ s) {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1)
    {i j} (hij : i ≠ j) (hi : z.1 i = 0) (hj : z.1 j = 0) :
    ¬ ∀ᶠ y in 𝓝 (d.c.map z), π y = 0 → orderAt s y = orderAt s (d.c.map z) := by
  intro he
  let L : ℂ → Ambient d.c.p d.c.q := fun t => (fun k => if k = j then t else z.1 k, z.2)
  have h0 : L 0 = z := by
    refine Prod.ext (funext fun k => ?_) rfl
    by_cases hk : k = j <;> simp [L, hk, hj]
  have hL : Continuous L := by
    refine Continuous.prodMk (continuous_pi fun k => ?_) continuous_const
    by_cases hk : k = j <;> simp only [hk, ↓reduceIte] <;> fun_prop
  have h₁ : Tendsto L (𝓝[≠] 0) (𝓝 z) := h0 ▸ (hL.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ := (d.c.continuous.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp h₁
  obtain ⟨t, ht, hm, ht'⟩ := ((h₂.eventually he).and
    ((h₁.eventually (isOpen_ball.eventually_mem hz)).and self_mem_nhdsWithin)).exists
  have heq := ht ((d.central_iff hm).mpr ⟨i, by simp [L, hij, hi]⟩)
  change orderAt s (d.c.map (L t)) = _ at heq
  rw [orderAt_map hc hd hm, orderAt_map hc hd hz] at heq
  apply (ne_of_lt ?_) heq
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · by_cases hk : k = j
    · simp [L, hk, hj, show t ≠ 0 from ht']
    · simp [L, hk]
  · simp [L, hj, show t ≠ 0 from ht', d.positive]

/-- Crossings are exactly the points of the central fibre where the order
of the parameter on that fibre fails to be locally constant. -/
@[expose] def crossings (s : Set (MonomialChart π)) : Set X :=
  {x | π x = 0 ∧ ¬ ∀ᶠ y in 𝓝 x, π y = 0 → orderAt s y = orderAt s x}

theorem mem_crossings_iff {s : Set (MonomialChart π)} (hc : Compatible s)
    {d : MonomialChart π} (hd : d ∈ s) {z : Ambient d.c.p d.c.q} (hz : z ∈ ball 0 1) :
    d.c.map z ∈ crossings s ↔ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0 := by
  constructor
  · exact fun h => by_contra fun hn => h.2 (locally_constant_of_no_crossing hc hd hz hn)
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨(d.central_iff hz).mpr ⟨i, hi⟩,
      not_locally_constant_of_crossing hc hd hz hij hi hj⟩

/-- The local crossing predicates agree on the entire atlas. -/
theorem exists_crossings (s : Set (MonomialChart π)) (hc : Compatible s) :
    ∃ crossings : Set X, ∀ d ∈ s, ∀ z ∈ ball 0 1,
      d.c.map z ∈ crossings ↔ ∃ i j, i ≠ j ∧ z.1 i = 0 ∧ z.1 j = 0 :=
  ⟨crossings s, fun _ hd _ hz => mem_crossings_iff hc hd hz⟩

end UniformSkoda.MonomialChart
