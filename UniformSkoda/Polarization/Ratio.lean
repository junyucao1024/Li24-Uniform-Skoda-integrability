module

public import UniformSkoda.Polarization.Bundle

/-!
# Dividing two sections in the same tensor power

Construct the quotient by gluing on affine trivializations. The
denominator is invertible on its nonvanishing open, even when the
ambient ring has zero divisors. This produces the normalized
coordinates of a basepoint-free system of sections.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace UniformSkoda.Polarization.Bundle

variable {X : Scheme.{0}} {ι : Type} {W : X.Opens} (L : Bundle X ι)

theorem eq_of_res {f g : Γ(X,W)}
    (h : ∀ i : ι, res (show W ⊓ L.U i ≤ W from inf_le_left) f = res inf_le_left g) :
    f = g := by
  apply X.sheaf.eq_of_locally_eq' (fun i => W ⊓ L.U i) W
    (fun _ => homOfLE inf_le_left) _ f g h
  rw [← inf_iSup_eq, L.cover, inf_top_eq]

theorem opens_ext {V : X.Opens} (h : ∀ i, W ⊓ L.U i = V ⊓ L.U i) : W = V := by
  simpa only [← inf_iSup_eq, L.cover, inf_top_eq] using congrArg iSup (funext h)

namespace Section

variable {L} {m : ℕ} (s t u : L.Section m)

theorem isUnit_restrict (i : ι) (hi : W ≤ L.U i) (hs : W ≤ s.locus) :
    IsUnit (res hi (s.val i)) :=
  isUnit_res hi (by rw [← s.inf_locus i]; exact le_inf hi hs)

theorem exists_quotient :
    ∃ f : Γ(X, s.locus), ∀ i, res (X.basicOpen_le (s.val i)) (s.val i) *
      res (s.le_locus i) f = res (X.basicOpen_le (s.val i)) (t.val i) := by
  let U (i : ι) := X.basicOpen (s.val i)
  have hi (i : ι) : U i ≤ L.U i := X.basicOpen_le _
  have hex (i : ι) : ∃ z : Γ(X,U i), res (hi i) (s.val i) * z = res (hi i) (t.val i) := by
    obtain ⟨v, hv⟩ := s.isUnit_restrict i (hi i) (s.le_locus i)
    refine ⟨↑v⁻¹ * res (hi i) (t.val i), ?_⟩
    rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
  choose a ha using hex
  have he (i : ι) {V : X.Opens} (h : V ≤ U i) :
      res (h.trans (hi i)) (s.val i) * res h (a i) = res (h.trans (hi i)) (t.val i) := by
    simpa only [map_mul, res_res] using congrArg (res h) (ha i)
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U a := by
    intro i j
    let hl : U i ⊓ U j ≤ U i := inf_le_left
    let hr : U i ⊓ U j ≤ U j := inf_le_right
    let hl' := hl.trans (hi i)
    let hr' := hr.trans (hi j)
    change res hl (a i) = res hr (a j)
    apply (s.isUnit_restrict i hl' (hl.trans (s.le_locus i))).mul_right_inj.mp
    rw [he i hl, t.agree i j _ hl' hr', s.agree i j _ hl' hr', mul_assoc, he j hr]
  obtain ⟨f, hf, _⟩ := X.sheaf.existsUnique_gluing' U s.locus
    (fun i => homOfLE (s.le_locus i)) le_rfl a hc
  exact ⟨f, fun i => (congrArg (res (hi i) (s.val i) * ·) (hf i)).trans (ha i)⟩

/-- The function `t / s` on the open where `s` generates. -/
@[expose] def ratio : Γ(X,s.locus) := (s.exists_quotient t).choose

theorem mul_ratio (i : ι) (hi : W ≤ L.U i) (hs : W ≤ s.locus) :
    res hi (s.val i) * res hs (s.ratio t) = res hi (t.val i) := by
  have h : W ≤ X.basicOpen (s.val i) := by rw [← s.inf_locus i]; exact le_inf hi hs
  simpa only [ratio, map_mul, res_res] using congrArg (res h) ((s.exists_quotient t).choose_spec i)

/-- Ratios are characterized by local multiplication, which also
allows the denominator to be a power of an original section. -/
theorem ratio_eq_iff {f : Γ(X,s.locus)} :
    s.ratio t = f ↔ ∀ i, res (X.basicOpen_le (s.val i)) (s.val i) *
      res (s.le_locus i) f = res (X.basicOpen_le (s.val i)) (t.val i) := by
  constructor
  · rintro rfl i
    exact s.mul_ratio t i _ _
  intro h
  apply L.eq_of_res
  intro i
  let hi : s.locus ⊓ L.U i ≤ L.U i := inf_le_right
  let hs : s.locus ⊓ L.U i ≤ s.locus := inf_le_left
  apply (s.isUnit_restrict i hi hs).mul_right_inj.mp
  rw [s.mul_ratio t i hi hs]
  have h' : s.locus ⊓ L.U i ≤ X.basicOpen (s.val i) := by rw [inf_comm, s.inf_locus]
  simpa only [map_mul, res_res] using congrArg (res h') (h i).symm

@[simp] theorem ratio_self : s.ratio s = 1 := by
  apply (s.ratio_eq_iff s).mpr
  intro i
  rw [map_one, mul_one]

theorem basicOpen_ratio : X.basicOpen (s.ratio t) = s.locus ⊓ t.locus := by
  apply L.opens_ext
  intro i
  let hi : s.locus ⊓ L.U i ≤ L.U i := inf_le_right
  let hs : s.locus ⊓ L.U i ≤ s.locus := inf_le_left
  have he := congrArg X.basicOpen (s.mul_ratio t i hi hs)
  rw [X.basicOpen_mul, X.basicOpen_of_isUnit (s.isUnit_restrict i hi hs),
    basicOpen_res, basicOpen_res, ← t.inf_locus i] at he
  have hle := X.basicOpen_le (s.ratio t)
  rw [inf_eq_right.mpr inf_le_left] at he
  calc
    _ = (s.locus ⊓ L.U i) ⊓ X.basicOpen (s.ratio t) := by
      rw [inf_comm s.locus, inf_assoc, inf_eq_right.mpr hle, inf_comm]
    _ = _ := he
    _ = _ := by simp only [inf_assoc, inf_left_comm, inf_comm, inf_idem]

theorem ratio_change :
    res (show s.locus ⊓ t.locus ≤ s.locus from inf_le_left) (s.ratio t) *
      res inf_le_right (t.ratio u) = res inf_le_left (s.ratio u) := by
  apply L.eq_of_res
  intro i
  let hi : s.locus ⊓ t.locus ⊓ L.U i ≤ L.U i := inf_le_right
  let hs : s.locus ⊓ t.locus ⊓ L.U i ≤ s.locus := inf_le_left.trans inf_le_left
  let ht : s.locus ⊓ t.locus ⊓ L.U i ≤ t.locus := inf_le_left.trans inf_le_right
  apply (s.isUnit_restrict i hi hs).mul_right_inj.mp
  simp only [map_mul, res_res]
  rw [← mul_assoc, s.mul_ratio t i hi hs, t.mul_ratio u i hi ht, s.mul_ratio u i hi hs]

end Section

variable {L} {m d : ℕ}

/-- Projective coordinates associated to finitely many generating sections. -/
@[expose] def coordinates (s : Fin d → L.Section m) (hc : ⨆ i, (s i).locus = ⊤) :
    Coordinates X d where
  U i := (s i).locus
  cover := hc
  r i j := (s i).ratio (s j)
  self i := (s i).ratio_self
  domain i j := (s i).basicOpen_ratio (s j)
  change i j k := (s i).ratio_change (s j) (s k)

end UniformSkoda.Polarization.Bundle
