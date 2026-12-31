-- Adapted to Lean and Mathlib 4.37.1. See vendor-licenses/calabiyau/SOURCE.txt.
-- Extracted from https://github.com/qinz1yang/differential-geometry.git @ 7a48598d35109aa99d1cc678e2724c213cdf4ff3: DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Schauder.lean
-- Locally modified.
module
public import CalabiYau.Analysis.Parabolic.Euclidean.HeatPotential.Schauder.Time

@[expose] public section

-- and its private helpers occur in public declarations.

noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal RealInnerProductSpace BigOperators

namespace HeatEquation

open CalabiYau.Schauder

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

section Convolution

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace Real F]

variable [CompleteSpace F]

def heatD2DuhamelField (v w : V) (f : Real → V → F) : ParabolicPoint V → F :=
  fun p ↦ heatD2Duhamel p.time v w f p.space

theorem heatD2DuhamelField_holderOnWith_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (v w : V)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderOnWith (Real.toNNReal (d2DuhamelParabolicHolderConst alpha v w K)) alpha
      (heatD2DuhamelField v w f)
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) := by
  intro p hp q hq
  have hf' : ∀ r ∈ Icc (0 : Real) (max q.time p.time),
      HolderWith K alpha (f r) := by
    intro r hr
    exact hf r ⟨hr.1, hr.2.trans (max_le hq.1.2 hp.1.2)⟩
  have hreal := heatD2Duhamel_parabolic_norm_sub_le_of_holder
    halpha0 halpha1 hq.1.1 hp.1.1 f hf' v w p.space q.space
    (hmeas p.time hp.1 p.space) (hmeas p.time hp.1 q.space)
    (hmeas q.time hq.1 q.space)
  have hp_repr : parabolicPoint p.time p.space = p := by
    rcases p with ⟨⟨pt⟩, px⟩
    rfl
  have hq_repr : parabolicPoint q.time q.space = q := by
    rcases q with ⟨⟨qt⟩, qx⟩
    rfl
  have hdist : dist p q =
      max (|p.time - q.time| ^ (1 / 2 : Real)) ‖p.space - q.space‖ := by
    rw [← hp_repr, ← hq_repr, dist_parabolicPoint, dist_eq_norm]
    simp only [parabolicPoint_time, parabolicPoint_space]
  change edist (heatD2Duhamel p.time v w f p.space)
      (heatD2Duhamel q.time v w f q.space) ≤ _
  rw [edist_dist, edist_dist, hdist, ENNReal.ofNNReal_toNNReal,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) alpha.coe_nonneg,
    ← ENNReal.ofReal_mul
      (d2DuhamelParabolicHolderConst_nonneg (V := V) halpha1.le v w K)]
  simpa only [dist_eq_norm] using ENNReal.ofReal_le_ofReal hreal

theorem heatD2DuhamelField_holderWith_restrict_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (v w : V)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (Real.toNNReal (d2DuhamelParabolicHolderConst alpha v w K)) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (heatD2DuhamelField v w f)) :=
  (heatD2DuhamelField_holderOnWith_of_holder
    halpha0 halpha1 f hf v w hmeas).holderWith

def d2DuhamelJetHolderConst (alpha K : NNReal) : NNReal :=
  ∑ β : Fin 2 → Fin (Module.finrank Real V),
    Real.toNNReal (d2DuhamelParabolicHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K)

def d2DuhamelJetNormConst (alpha K : NNReal) (T : Real) : NNReal :=
  ∑ β : Fin 2 → Fin (Module.finrank Real V),
    Real.toNNReal (d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelJetNormConst_term_nonneg
    {alpha : NNReal} (halpha0 : 0 < alpha) (K : NNReal) {T : Real} (hT : 0 ≤ T)
    (β : Fin 2 → Fin (Module.finrank Real V)) :
    0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
  have halphaReal : 0 < (alpha : Real) := by exact_mod_cast halpha0
  have hconst : 0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  exact mul_nonneg hconst
    (mul_nonneg (div_nonneg (by norm_num) halphaReal.le)
      (Real.rpow_nonneg hT _))

theorem parabolicSpatialJet_two_norm_le_of_heatD2Duhamel
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {T : Real} (hT : 0 ≤ T) (u f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hrealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t)))
    (p : ParabolicPoint V)
    (hp : p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ) :
    ‖parabolicSpatialJet 2 u p‖ ≤ d2DuhamelJetNormConst (V := V) alpha K T := by
  have hbasis := continuousMultilinearMap_norm_le_sum_stdOrthonormalBasis
    (parabolicSpatialJet 2 u p)
  calc
    ‖parabolicSpatialJet 2 u p‖ ≤
        ∑ β : Fin 2 → Fin (Module.finrank Real V),
          ‖parabolicSpatialJet 2 u p
            (fun i ↦ (stdOrthonormalBasis Real V) (β i))‖ := hbasis
    _ ≤ ∑ β : Fin 2 → Fin (Module.finrank Real V),
        d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) K *
            ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
      gcongr with β
      rw [hrealize p hp]
      have hslice : ∀ r ∈ Icc (0 : Real) p.time, HolderWith K alpha (f r) := by
        intro r hr
        exact hf r ⟨hr.1, hr.2.trans hp.1.2⟩
      have hraw := heatD2Duhamel_norm_of_holder halpha0 halpha1 hp.1.1 f hslice
        ((stdOrthonormalBasis Real V) (β 0))
        ((stdOrthonormalBasis Real V) (β 1)) p.space
        (hmeas p.time hp.1 p.space β)
      refine hraw.trans ?_
      have hcoef : 0 ≤ d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) K := by
        unfold d2DuhamelHolderConst
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
          (heatC2Holder_nonneg (V := V) alpha)
      have hfactor : 0 ≤ 2 / (alpha : Real) := by
        exact div_nonneg (by norm_num) (by exact_mod_cast halpha0.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hp.1.1.le hp.1.2 (by positivity)) hfactor) hcoef
    _ = d2DuhamelJetNormConst (V := V) alpha K T := by
      unfold d2DuhamelJetNormConst
      push_cast
      apply Finset.sum_congr rfl
      intro β _
      exact (Real.coe_toNNReal _
        (d2DuhamelJetNormConst_term_nonneg (V := V) halpha0 K hT β)).symm

theorem parabolicSpatialJet_two_holderWith_restrict_of_heatD2Duhamel
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (u f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hu : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (d2DuhamelJetHolderConst (V := V) alpha K) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (parabolicSpatialJet 2 u)) := by
  apply holderWith_continuousMultilinearMap_of_stdOrthonormalBasis
    (C := fun β : Fin 2 → Fin (Module.finrank Real V) ↦
      Real.toNNReal (d2DuhamelParabolicHolderConst alpha
        ((stdOrthonormalBasis Real V) (β 0))
        ((stdOrthonormalBasis Real V) (β 1)) K))
  intro β
  have hdir := heatD2DuhamelField_holderWith_restrict_of_holder
    halpha0 halpha1 f hf
    ((stdOrthonormalBasis Real V) (β 0))
    ((stdOrthonormalBasis Real V) (β 1))
    (fun t ht x ↦ hmeas t ht x β)
  intro p q
  simp only [Set.domRestrict_apply]
  rw [hu p.1 p.2 (fun i ↦ (stdOrthonormalBasis Real V) (β i)),
    hu q.1 q.2 (fun i ↦ (stdOrthonormalBasis Real V) (β i))]
  simpa only [Set.domRestrict_apply, heatD2DuhamelField, edist_dist] using hdir p q

def heatLapDuhamel (t : Real) (f : Real → V → F) (x : V) : F :=
  ∑ i : Fin (Module.finrank Real V),
    heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) f x

def lapDuhamelParabolicHolderConst (alpha K : NNReal) : Real :=
  ∑ i : Fin (Module.finrank Real V),
    d2DuhamelParabolicHolderConst alpha ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K

def lapDuhamelNormConst (alpha K : NNReal) (T : Real) : NNReal :=
  ∑ i : Fin (Module.finrank Real V),
    Real.toNNReal (d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem lapDuhamelNormConst_term_nonneg
    {alpha : NNReal} (halpha0 : 0 < alpha) (K : NNReal) {T : Real} (hT : 0 ≤ T)
    (i : Fin (Module.finrank Real V)) :
    0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
  have halphaReal : 0 < (alpha : Real) := by exact_mod_cast halpha0
  have hconst : 0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  exact mul_nonneg hconst
    (mul_nonneg (div_nonneg (by norm_num) halphaReal.le)
      (Real.rpow_nonneg hT _))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem lapDuhamelParabolicHolderConst_nonneg {alpha : NNReal}
    (halpha : alpha ≤ 1) (K : NNReal) :
    0 ≤ lapDuhamelParabolicHolderConst (V := V) alpha K := by
  unfold lapDuhamelParabolicHolderConst
  exact Finset.sum_nonneg fun i _ ↦
    d2DuhamelParabolicHolderConst_nonneg halpha _ _ K

theorem heatLapDuhamel_norm_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {T : Real} (hT : 0 ≤ T) (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t)))
    {t : Real} (ht : t ∈ Ioc (0 : Real) T) (x : V) :
    ‖heatLapDuhamel t f x‖ ≤ lapDuhamelNormConst (V := V) alpha K T := by
  unfold heatLapDuhamel
  calc
    ‖∑ i : Fin (Module.finrank Real V),
        heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x‖ ≤
      ∑ i : Fin (Module.finrank Real V),
        ‖heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank Real V),
        d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K *
            ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
      gcongr with i
      have hslice : ∀ r ∈ Icc (0 : Real) t, HolderWith K alpha (f r) := by
        intro r hr
        exact hf r ⟨hr.1, hr.2.trans ht.2⟩
      have hraw := heatD2Duhamel_norm_of_holder halpha0 halpha1 ht.1 f hslice
        ((stdOrthonormalBasis Real V) i) ((stdOrthonormalBasis Real V) i) x
        (hmeas t ht x i)
      refine hraw.trans ?_
      have hcoef : 0 ≤ d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K := by
        unfold d2DuhamelHolderConst
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
          (heatC2Holder_nonneg (V := V) alpha)
      have hfactor : 0 ≤ 2 / (alpha : Real) := by
        exact div_nonneg (by norm_num) (by exact_mod_cast halpha0.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht.1.le ht.2 (by positivity)) hfactor) hcoef
    _ = lapDuhamelNormConst (V := V) alpha K T := by
      unfold lapDuhamelNormConst
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      exact (Real.coe_toNNReal _
        (lapDuhamelNormConst_term_nonneg (V := V) halpha0 K hT i)).symm

theorem heatLapDuhamel_parabolic_norm_sub_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {s t : Real} (hs : 0 < s) (ht : 0 < t)
    (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) (max s t), HolderWith K alpha (f r))
    (x y : V)
    (hmeas : ∀ q ∈ ({s, t} : Set Real), ∀ z ∈ ({x, y} : Set V),
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (q - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) z)
        (volume.restrict (uIoc (0 : Real) q))) :
    ‖heatLapDuhamel t f x - heatLapDuhamel s f y‖ ≤
      lapDuhamelParabolicHolderConst (V := V) alpha K *
        (max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖) ^ (alpha : Real) := by
  let D : Real := max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖
  unfold heatLapDuhamel
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin (Module.finrank Real V),
        (heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x -
        heatD2Duhamel s ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f y)‖ ≤
      ∑ i : Fin (Module.finrank Real V),
        ‖heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x -
        heatD2Duhamel s ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f y‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank Real V),
        d2DuhamelParabolicHolderConst alpha ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K * D ^ (alpha : Real) := by
      gcongr with i
      exact heatD2Duhamel_parabolic_norm_sub_le_of_holder
        halpha0 halpha1 hs ht f hf _ _ x y
        (hmeas t (by simp) x (by simp) i)
        (hmeas t (by simp) y (by simp) i)
        (hmeas s (by simp) y (by simp) i)
    _ = lapDuhamelParabolicHolderConst (V := V) alpha K *
        D ^ (alpha : Real) := by
      unfold lapDuhamelParabolicHolderConst
      exact (Finset.sum_mul Finset.univ
        (fun i : Fin (Module.finrank Real V) ↦
          d2DuhamelParabolicHolderConst alpha ((stdOrthonormalBasis Real V) i)
            ((stdOrthonormalBasis Real V) i) K)
        (D ^ (alpha : Real))).symm

def heatLapDuhamelField (f : Real → V → F) : ParabolicPoint V → F :=
  fun p ↦ heatLapDuhamel p.time f p.space

theorem heatLapDuhamelField_holderOnWith_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderOnWith (Real.toNNReal (lapDuhamelParabolicHolderConst (V := V) alpha K))
      alpha (heatLapDuhamelField f)
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) := by
  intro p hp q hq
  have hf' : ∀ r ∈ Icc (0 : Real) (max q.time p.time),
      HolderWith K alpha (f r) := by
    intro r hr
    exact hf r ⟨hr.1, hr.2.trans (max_le hq.1.2 hp.1.2)⟩
  have hreal := heatLapDuhamel_parabolic_norm_sub_le_of_holder
    halpha0 halpha1 hq.1.1 hp.1.1 f hf' p.space q.space
    (fun z hz a ha i ↦ hmeas z (by
      rcases hz with rfl | rfl
      · exact hq.1
      · exact hp.1) a i)
  have hp_repr : parabolicPoint p.time p.space = p := by
    rcases p with ⟨⟨pt⟩, px⟩
    rfl
  have hq_repr : parabolicPoint q.time q.space = q := by
    rcases q with ⟨⟨qt⟩, qx⟩
    rfl
  have hdist : dist p q =
      max (|p.time - q.time| ^ (1 / 2 : Real)) ‖p.space - q.space‖ := by
    rw [← hp_repr, ← hq_repr, dist_parabolicPoint, dist_eq_norm]
    simp only [parabolicPoint_time, parabolicPoint_space]
  change edist (heatLapDuhamel p.time f p.space) (heatLapDuhamel q.time f q.space) ≤ _
  rw [edist_dist, edist_dist, hdist, ENNReal.ofNNReal_toNNReal,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) alpha.coe_nonneg,
    ← ENNReal.ofReal_mul
      (lapDuhamelParabolicHolderConst_nonneg (V := V) halpha1.le K)]
  simpa only [dist_eq_norm] using ENNReal.ofReal_le_ofReal hreal

def heatDuhamelTimeDerivative (t : Real) (f : Real → V → F) (x : V) : F :=
  f t x + heatLapDuhamel t f x

def heatDuhamelTimeDerivativeField (f : Real → V → F) : ParabolicPoint V → F :=
  fun p ↦ heatDuhamelTimeDerivative p.time f p.space

theorem heatDuhamelTimeDerivativeField_holderWith_restrict_of_holder
    {alpha K C : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith C alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (C + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K)) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (heatDuhamelTimeDerivativeField f)) := by
  have hlap :=
    (heatLapDuhamelField_holderOnWith_of_holder halpha0 halpha1 f hf hmeas).holderWith
  intro p q
  simpa only [heatDuhamelTimeDerivativeField, heatDuhamelTimeDerivative,
    heatLapDuhamelField, Set.domRestrict_apply, Pi.add_apply, edist_dist] using
      (hsource.add hlap) p q

theorem parabolicTimeDerivative_norm_le_of_heatDuhamelTimeDerivative
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {T : Real} (hT : 0 ≤ T) (u f : Real → V → F)
    (hbound : ∀ r ∈ Icc (0 : Real) T, ∀ x : V, ‖f r x‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hrealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t)))
    (p : ParabolicPoint V)
    (hp : p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ) :
    ‖parabolicTimeDerivative u p‖ ≤
      B + lapDuhamelNormConst (V := V) alpha K T := by
  have heq : parabolicTimeDerivative u p = heatDuhamelTimeDerivativeField f p := by
    unfold parabolicTimeDerivative
    rw [(hrealize p hp).hasFDerivAt.fderiv]
    simp
  rw [heq]
  unfold heatDuhamelTimeDerivativeField heatDuhamelTimeDerivative
  exact (norm_add_le _ _).trans
    (add_le_add (hbound p.time ⟨hp.1.1.le, hp.1.2⟩ p.space)
      (heatLapDuhamel_norm_le_of_holder halpha0 halpha1 hT f hf hmeas hp.1 p.space))

theorem parabolicTimeDerivative_holderWith_restrict_of_heatDuhamelTimeDerivative
    {alpha K C : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (u f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith C alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hu : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (C + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K)) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (parabolicTimeDerivative u)) := by
  have hcand := heatDuhamelTimeDerivativeField_holderWith_restrict_of_holder
    halpha0 halpha1 f hf hsource hmeas
  have heq :
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
          (parabolicTimeDerivative u) =
        (parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
          (heatDuhamelTimeDerivativeField f) := by
    funext p
    unfold parabolicTimeDerivative
    change (fderiv Real (fun t : Real ↦ u t p.1.space) p.1.time) 1 =
      heatDuhamelTimeDerivativeField f p.1
    rw [(hu p p.2).hasFDerivAt.fderiv]
    simp
  rw [heq]
  exact hcand

theorem eParabolicC2HolderGaugeOn_le_of_heat_potential_jets
    {alpha K Csource : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (u f : Real → V → F)
    (Cspatial : Nat → NNReal) (Ctime : NNReal)
    (hspatial : ∀ j < 3,
      ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
        ‖parabolicSpatialJet j u p‖ ≤ Cspatial j)
    (htime : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicTimeDerivative u p‖ ≤ Ctime)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hspaceRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (htimeRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) u ≤
      (∑ j ∈ Finset.range 3, (Cspatial j : ENNReal)) + Ctime +
        d2DuhamelJetHolderConst (V := V) alpha K +
          (Csource + Real.toNNReal
            (lapDuhamelParabolicHolderConst (V := V) alpha K)) := by
  apply eParabolicC2HolderGaugeOn_le Cspatial Ctime
    (d2DuhamelJetHolderConst (V := V) alpha K)
    (Csource + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K)) hspatial htime
  · exact parabolicSpatialJet_two_holderWith_restrict_of_heatD2Duhamel
      halpha0 halpha1 u f hf hspaceRealize hmeas
  · exact parabolicTimeDerivative_holderWith_restrict_of_heatDuhamelTimeDerivative
      halpha0 halpha1 u f hf hsource htimeRealize (fun t ht x i => by
        simpa using hmeas t ht x (fun _ => i))

def heatPotentialC2HolderGaugeConst
    (alpha K B Csource C0 C1 : NNReal) (T : Real) : ENNReal :=
  C0 + C1 + d2DuhamelJetNormConst (V := V) alpha K T +
    (B + lapDuhamelNormConst (V := V) alpha K T) +
    d2DuhamelJetHolderConst (V := V) alpha K +
    (Csource + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K))

theorem eParabolicC2HolderGaugeOn_le_of_heat_potential_lower_jets
    {alpha K B Csource C0 C1 : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (hT : 0 ≤ T) (u f : Real → V → F)
    (hzero : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 0 u p‖ ≤ C0)
    (hone : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 1 u p‖ ≤ C1)
    (hbound : ∀ r ∈ Icc (0 : Real) T, ∀ x : V, ‖f r x‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hspaceRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (htimeRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) u ≤
      heatPotentialC2HolderGaugeConst (V := V)
        alpha K B Csource C0 C1 T := by
  let Cspatial : Nat → NNReal := fun j =>
    match j with
    | 0 => C0
    | 1 => C1
    | _ => d2DuhamelJetNormConst (V := V) alpha K T
  have hspatial : ∀ j < 3,
      ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
        ‖parabolicSpatialJet j u p‖ ≤ Cspatial j := by
    intro j hj p hp
    interval_cases j
    · exact hzero p hp
    · exact hone p hp
    · exact parabolicSpatialJet_two_norm_le_of_heatD2Duhamel
        halpha0 halpha1.le hT u f hf hspaceRealize hmeas p hp
  have htime : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicTimeDerivative u p‖ ≤
        B + lapDuhamelNormConst (V := V) alpha K T :=
    fun p hp => parabolicTimeDerivative_norm_le_of_heatDuhamelTimeDerivative
      halpha0 halpha1.le hT u f hbound hf htimeRealize
        (fun t ht x i => by simpa using hmeas t ht x (fun _ => i)) p hp
  have hraw := eParabolicC2HolderGaugeOn_le_of_heat_potential_jets
    halpha0 halpha1 u f Cspatial
    (B + lapDuhamelNormConst (V := V) alpha K T)
    hspatial htime hf hsource hspaceRealize htimeRealize hmeas
  unfold heatPotentialC2HolderGaugeConst
  convert hraw using 1
  norm_num [Cspatial, Finset.sum_range_succ]

theorem eParabolicC2HolderGaugeOn_heatDuhamel_le_of_lower_jets_of_time_realization
    {alpha K B Csource C0 C1 : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (hT : 0 ≤ T)
    (f : Real → BoundedContinuousFunction V F)
    (hzero : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 0 (fun t x => heatDuhamel t f x) p‖ ≤ C0)
    (hone : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 1 (fun t x => heatDuhamel t f x) p‖ ≤ C1)
    (hbound : ∀ r ∈ Icc (0 : Real) T, ‖f r‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (htimeRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real => heatDuhamel t f p.space)
        (heatDuhamelTimeDerivativeField (fun r x => f r x) p) p.time)
    (hmeas0 : ∀ t ∈ Ioc (0 : Real) T, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSup (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ t ∈ Ioc (0 : Real) T, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupGradient (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ t ∈ Ioc (0 : Real) T, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ)
      (fun t x => heatDuhamel t f x) ≤
      heatPotentialC2HolderGaugeConst (V := V)
        alpha K B Csource C0 C1 T := by
  apply eParabolicC2HolderGaugeOn_le_of_heat_potential_lower_jets
    halpha0 halpha1 hT (fun t x => heatDuhamel t f x) (fun r x => f r x)
      hzero hone
  · intro r hr x
    exact (f r).norm_coe_le_norm x |>.trans (hbound r hr)
  · exact hf
  · exact hsource
  · intro p hp m
    exact heatDuhamel_parabolicSpatialJet_two halpha0 halpha1.le hp.1.1 f
      (fun s hs => hbound s ⟨hs.1, hs.2.trans hp.1.2⟩)
      (fun s hs => hf s ⟨hs.1, hs.2.trans hp.1.2⟩)
      (hmeas0 p.time hp.1) (hmeas1 p.time hp.1)
      (hmeas2 p.time hp.1) p.space m
  · exact htimeRealize
  · intro t ht x β
    exact heatD2Convolution_time_aestronglyMeasurable ht.1 f
      (hmeas2 t ht) ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) x

end Convolution

end HeatEquation
