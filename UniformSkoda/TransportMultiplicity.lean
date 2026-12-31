module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
import Mathlib.Tactic

/-!
# Volume formulas on charts with finite multiplicity

Li, §§3.1–3.2. A parametrization can be locally injective but globally
many-to-one, as happens after extracting roots of divisorial coordinates.
A countable cover by injective open patches is disjointed on the source.
The number of pieces containing a point in their image then equals the
cardinality of its fibre, without a choice of inverse on the target. This
gives the exact multiplicity formula and two-sided volume comparisons.
-/

public section
noncomputable section

open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal Topology

namespace UniformSkoda

variable {E Y : Type*} {F : E → Y} {S K : Set E}

private theorem encard_image_indices {D : ℕ → Set E} (hcov : ⋃ i, D i = K)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (hi : ∀ i, InjOn F (D i)) (y : Y) :
    {i | y ∈ F '' D i}.encard = (K ∩ F ⁻¹' {y}).encard := by
  classical
  let T := {i | y ∈ F '' D i}
  choose x hx he using fun i : T => (show ∃ z ∈ D i, F z = y from i.property)
  let f : T → ↥(K ∩ F ⁻¹' {y}) := fun i =>
    ⟨x i, hcov ▸ mem_iUnion.mpr ⟨i.val, hx i⟩, he i⟩
  refine encard_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro i j hij
    have h : x i = x j := congrArg Subtype.val hij
    exact Subtype.ext (by_contra fun hn => disjoint_left.mp (hd hn) (hx i) (h.symm ▸ hx j))
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨i, hi'⟩ := mem_iUnion.mp (hcov.symm ▸ hz)
    let j : T := ⟨i, z, hi', hzy⟩
    exact ⟨j, Subtype.ext (hi i (hx j) hi' ((he j).trans (Eq.symm (show F z = y from hzy))))⟩

private theorem tsum_image_indicator {D : ℕ → Set E} (hcov : ⋃ i, D i = K)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (hi : ∀ i, InjOn F (D i))
    (f : Y → ℝ≥0∞) (y : Y) :
    (∑' i, (F '' D i).indicator f y) = ((K ∩ F ⁻¹' {y}).encard : ℝ≥0∞) * f y := by
  rw [← encard_image_indices hcov hd hi, ← ENNReal.tsum_set_const,
    tsum_subtype _ (fun _ => f y)]
  exact tsum_congr fun i => by
    by_cases h : y ∈ F '' D i
    · rw [indicator_of_mem h, indicator_of_mem (show i ∈ {j | y ∈ F '' D j} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show i ∉ {j | y ∈ F '' D j} from h)]

variable [MeasurableSpace E] [MeasurableSpace Y]

/-- An open embedding into a Borel subspace is a measurable embedding into
the ambient space. In particular the fibre itself need not be open. -/
theorem measurableEmbedding_of_openEmbedding_into [TopologicalSpace E] [BorelSpace E]
    [TopologicalSpace Y] [BorelSpace Y] {V : Set E} {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : MapsTo F V Z)
    (he : IsOpenEmbedding (hF.restrict F V Z)) : MeasurableEmbedding (V.domRestrict F) :=
  (MeasurableEmbedding.subtypeVal hZ).comp he.measurableEmbedding

/-- The inclusion of a closed fibre into the total space preserves the
measurable embedding property of each injective patch. -/
theorem measurableEmbedding_of_openEmbedding_fibre [TopologicalSpace E] [BorelSpace E]
    [TopologicalSpace Y] [BorelSpace Y] {B : Type*} [TopologicalSpace B] [T1Space B]
    {π : Y → B} {t : B} {V : Set E} (hπ : Continuous π) (hF : MapsTo F V (π ⁻¹' {t}))
    (he : IsOpenEmbedding (hF.restrict F V (π ⁻¹' {t}))) :
    MeasurableEmbedding (V.domRestrict F) :=
  measurableEmbedding_of_openEmbedding_into (isClosed_singleton.preimage hπ).measurableSet hF he

private theorem measurableSet_image_subset {V : Set E}
    (hF : MeasurableEmbedding (V.domRestrict F)) (hK : MeasurableSet K) (hKV : K ⊆ V) :
    MeasurableSet (F '' K) := by
  have h := hF.measurableSet_image' (hK.preimage (measurable_subtypeVal (p := (· ∈ V))))
  rwa [image_domRestrict, inter_eq_self_of_subset_left hKV] at h

/-- Local volume identities on an injective open patch restrict to all
measurable subsets of the patch. -/
theorem lintegral_image_injective_patch {μ : Measure E} {ν : Measure Y} {g : E → ℝ≥0∞}
    {V : Set E} (hV : MeasurableSet V) (hF : MeasurableEmbedding (V.domRestrict F))
    (hvol : ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' V, f y ∂ν) = ∫⁻ x in V, g x * f (F x) ∂μ)
    (hK : MeasurableSet K) (hKV : K ⊆ V) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in F '' K, f y ∂ν) = ∫⁻ x in K, g x * f (F x) ∂μ := by
  have hI := measurableSet_image_subset hF hK hKV
  have h := hvol _ (hf.indicator hI)
  rw [setLIntegral_indicator hI, inter_eq_self_of_subset_left (image_mono hKV)] at h
  rw [h]
  have he : (∫⁻ x in V, K.indicator (fun x => g x * f (F x)) x ∂μ) =
      ∫⁻ x in K, g x * f (F x) ∂μ := by
    rw [setLIntegral_indicator hK, inter_eq_self_of_subset_left hKV]
  rw [← he]
  apply setLIntegral_congr_fun hV
  intro x hx
  have hx' : F x ∈ F '' K ↔ x ∈ K := by
    refine ⟨?_, mem_image_of_mem F⟩
    rintro ⟨z, hz, he⟩
    exact (injOn_iff_injective.mpr hF.injective (hKV hz) hx he) ▸ hz
  by_cases h : x ∈ K <;> simp [hx', h]

variable [TopologicalSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] [MeasurableSpace E] in
private theorem countable_injective_cover (hne : S.Nonempty) {P : Set E → Prop}
    (hloc : ∀ x ∈ S, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ S ∧ P V) :
    ∃ V : ℕ → Set E, S ⊆ ⋃ i, V i ∧ ∀ i, IsOpen (V i) ∧ V i ⊆ S ∧ P (V i) := by
  classical
  choose! U hu ho hs he using hloc
  obtain ⟨T, hT, hc, hcov⟩ := countable_cover_nhdsWithin
    (s := S) (f := U) (fun x hx => mem_nhdsWithin_of_mem_nhds ((ho x hx).mem_nhds (hu x hx)))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (hcov hx)
  obtain ⟨p, hp⟩ := hc.exists_eq_range ⟨a, ha⟩
  refine ⟨fun i => U (p i), ?_, fun i => ?_⟩
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hcov hz)
    obtain ⟨i, rfl⟩ := hp ▸ hw
    exact mem_iUnion.mpr ⟨i, hzw⟩
  · have hi := hT (hp.symm ▸ (mem_range_self i : p i ∈ range p))
    exact ⟨ho _ hi, hs _ hi, he _ hi⟩

variable {μ : Measure E} {ν : Measure Y} {g : E → ℝ≥0∞}

/-- Exact area formula obtained only from the volume identity on injective
patches. Both Borel measurability of the image and the integral formula
hold for arbitrary measurable subsets. The multiplicity can be infinite. -/
theorem lintegral_image_multiplicity_local
    (hloc : ∀ x ∈ S, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ S ∧
      MeasurableEmbedding (V.domRestrict F) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' V, f y ∂ν) = ∫⁻ x in V, g x * f (F x) ∂μ)
    (hK : MeasurableSet K) (hKS : K ⊆ S) :
    MeasurableSet (F '' K) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ x in K, g x * f (F x) ∂μ) =
        ∫⁻ y in F '' K, ((K ∩ F ⁻¹' {y}).encard : ℝ≥0∞) * f y ∂ν := by
  rcases S.eq_empty_or_nonempty with hs | hs
  · have he : K = ∅ := subset_empty_iff.mp (hs ▸ hKS)
    simp [he]
  obtain ⟨V, hcov, hV⟩ := countable_injective_cover hs hloc
  let D := disjointed (fun i => K ∩ V i)
  have hD : ⋃ i, D i = K := by
    unfold D
    rw [iUnion_disjointed, ← inter_iUnion,
      inter_eq_self_of_subset_left (hKS.trans hcov)]
  have hd : Pairwise fun i j => Disjoint (D i) (D j) := disjoint_disjointed _
  have hm : ∀ i, MeasurableSet (D i) :=
    MeasurableSet.disjointed (fun i => hK.inter (hV i).1.measurableSet)
  have hsub (i : ℕ) : D i ⊆ V i := (disjointed_subset _ _).trans inter_subset_right
  have hsubK (i : ℕ) : D i ⊆ K := (disjointed_subset _ _).trans inter_subset_left
  have hi (i : ℕ) : InjOn F (D i) :=
    (injOn_iff_injective.mpr (hV i).2.2.1.injective).mono (hsub i)
  have him (i : ℕ) : MeasurableSet (F '' D i) :=
    measurableSet_image_subset (hV i).2.2.1 (hm i) (hsub i)
  refine ⟨by rw [← hD, image_iUnion]; exact MeasurableSet.iUnion him, ?_⟩
  intro f hf
  calc
    _ = ∑' i, ∫⁻ x in D i, g x * f (F x) ∂μ := by rw [← lintegral_iUnion hm hd, hD]
    _ = ∑' i, ∫⁻ y in F '' K, (F '' D i).indicator f y ∂ν := by
      refine tsum_congr fun i => ?_
      rw [setLIntegral_indicator (him i), inter_eq_self_of_subset_left (image_mono (hsubK i))]
      exact (lintegral_image_injective_patch (hV i).1.measurableSet (hV i).2.2.1
        (hV i).2.2.2 (hm i) (hsub i) f hf).symm
    _ = _ := by
      rw [← lintegral_tsum (fun i => (hf.indicator (him i)).aemeasurable)]
      exact lintegral_congr (tsum_image_indicator hD hd hi f)

/-- Area formula when the defining volume identity is available on all
injective open patches of the parametrization. -/
theorem lintegral_image_multiplicity
    (hloc : ∀ x ∈ S, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ S ∧ MeasurableEmbedding (V.domRestrict F))
    (hvol : ∀ V, IsOpen V → V ⊆ S → InjOn F V → ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' V, f y ∂ν) = ∫⁻ x in V, g x * f (F x) ∂μ)
    (hK : MeasurableSet K) (hKS : K ⊆ S) :
    MeasurableSet (F '' K) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ x in K, g x * f (F x) ∂μ) =
        ∫⁻ y in F '' K, ((K ∩ F ⁻¹' {y}).encard : ℝ≥0∞) * f y ∂ν := by
  refine lintegral_image_multiplicity_local ?_ hK hKS
  intro x hx
  obtain ⟨V, hxV, ho, hs, he⟩ := hloc x hx
  exact ⟨V, hxV, ho, hs, he, hvol V ho hs (injOn_iff_injective.mpr he.injective)⟩

/-- For a union of complete fibres of a finite covering, a constant
number of sheets contributes exactly that multiplicity. -/
theorem lintegral_image_of_constant_multiplicity
    (hloc : ∀ x ∈ S, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ S ∧
      MeasurableEmbedding (V.domRestrict F) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' V, f y ∂ν) = ∫⁻ x in V, g x * f (F x) ∂μ)
    {d : ℕ} (hd : ∀ y ∈ F '' K, (K ∩ F ⁻¹' {y}).encard = d)
    (hK : MeasurableSet K) (hKS : K ⊆ S) :
    MeasurableSet (F '' K) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ x in K, g x * f (F x) ∂μ) = (d : ℝ≥0∞) * ∫⁻ y in F '' K, f y ∂ν := by
  obtain ⟨hm, he⟩ := lintegral_image_multiplicity_local hloc hK hKS
  refine ⟨hm, fun f hf => ?_⟩
  rw [he f hf, ← lintegral_const_mul _ hf]
  exact setLIntegral_congr_fun hm fun y hy => by simp [hd y hy]

/-- Uniform two-sided comparison for finite multiplicity. The volume
formula need only hold on some open patch around each point. -/
theorem lintegral_image_of_bounded_multiplicity_local
    (hloc : ∀ x ∈ S, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ S ∧
      MeasurableEmbedding (V.domRestrict F) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' V, f y ∂ν) = ∫⁻ x in V, g x * f (F x) ∂μ)
    {d : ℕ} (hd : ∀ y, (S ∩ F ⁻¹' {y}).encard ≤ d)
    (hK : MeasurableSet K) (hKS : K ⊆ S) :
    MeasurableSet (F '' K) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' K, f y ∂ν) ≤ (∫⁻ x in K, g x * f (F x) ∂μ) ∧
      (∫⁻ x in K, g x * f (F x) ∂μ) ≤ (d : ℝ≥0∞) * ∫⁻ y in F '' K, f y ∂ν := by
  obtain ⟨hm, he⟩ := lintegral_image_multiplicity_local hloc hK hKS
  refine ⟨hm, fun f hf => ?_⟩
  rw [he f hf, ← lintegral_const_mul _ hf]
  constructor
  · apply setLIntegral_mono' hm
    rintro y ⟨x, hx, rfl⟩
    have h : 1 ≤ (K ∩ F ⁻¹' {F x}).encard := one_le_encard_iff_nonempty.mpr ⟨x, hx, rfl⟩
    simpa only [ENat.toENNReal_one, one_mul] using
      mul_le_mul_left (ENat.toENNReal_mono h) (f (F x))
  · apply lintegral_mono
    intro y
    have h := (encard_le_encard (inter_subset_inter_left (F ⁻¹' {y}) hKS)).trans (hd y)
    simpa using mul_le_mul_left (ENat.toENNReal_mono h) (f y)

/-- Comparison for measurable local embeddings and the defining volume
identity on injective open patches in the ambient total space. -/
theorem lintegral_image_of_bounded_multiplicity_measurable
    (hloc : ∀ x ∈ S, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ S ∧ MeasurableEmbedding (V.domRestrict F))
    (hvol : ∀ V, IsOpen V → V ⊆ S → InjOn F V → ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' V, f y ∂ν) = ∫⁻ x in V, g x * f (F x) ∂μ)
    {d : ℕ} (hd : ∀ y, (S ∩ F ⁻¹' {y}).encard ≤ d)
    (hK : MeasurableSet K) (hKS : K ⊆ S) :
    MeasurableSet (F '' K) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' K, f y ∂ν) ≤ (∫⁻ x in K, g x * f (F x) ∂μ) ∧
      (∫⁻ x in K, g x * f (F x) ∂μ) ≤ (d : ℝ≥0∞) * ∫⁻ y in F '' K, f y ∂ν := by
  refine lintegral_image_of_bounded_multiplicity_local ?_ hd hK hKS
  intro x hx
  obtain ⟨V, hxV, ho, hs, he⟩ := hloc x hx
  exact ⟨V, hxV, ho, hs, he, hvol V ho hs (injOn_iff_injective.mpr he.injective)⟩

omit [OpensMeasurableSpace E] in
/-- Local open embeddings into a fibre give the required measurable
embeddings automatically for Borel spaces. -/
theorem lintegral_image_of_bounded_multiplicity [BorelSpace E]
    [TopologicalSpace Y] [BorelSpace Y]
    (hloc : ∀ x ∈ S, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ S ∧ IsOpenEmbedding (V.domRestrict F))
    (hvol : ∀ V, IsOpen V → V ⊆ S → InjOn F V → ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' V, f y ∂ν) = ∫⁻ x in V, g x * f (F x) ∂μ)
    {d : ℕ} (hd : ∀ y, (S ∩ F ⁻¹' {y}).encard ≤ d)
    (hK : MeasurableSet K) (hKS : K ⊆ S) :
    MeasurableSet (F '' K) ∧ ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in F '' K, f y ∂ν) ≤ (∫⁻ x in K, g x * f (F x) ∂μ) ∧
      (∫⁻ x in K, g x * f (F x) ∂μ) ≤ (d : ℝ≥0∞) * ∫⁻ y in F '' K, f y ∂ν :=
  lintegral_image_of_bounded_multiplicity_measurable (fun x hx => by
    obtain ⟨V, hxV, ho, hs, he⟩ := hloc x hx
    exact ⟨V, hxV, ho, hs, he.measurableEmbedding⟩) hvol hd hK hKS

end UniformSkoda
