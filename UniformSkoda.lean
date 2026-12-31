module

public import UniformSkoda.Skoda.VolumeConvention
public import UniformSkoda.Skoda.LocalIntegral
public import UniformSkoda.Skoda.SmoothIntegral
public import UniformSkoda.Examples.Skoda
public import UniformSkoda.WeightedEvaluation
public import UniformSkoda.WeightedGluing
public import UniformSkoda.Forms.PatchEquivValues
public import UniformSkoda.TransportSections
public import UniformSkoda.Descent.Algebraic
public import UniformSkoda.Direct.Original
public import UniformSkoda.Direct.Scales
public import UniformSkoda.Embedded.LocalizationEstimate
public import UniformSkoda.ScaleAverageRange
public import UniformSkoda.WeightedRamifiedEstimate
public import UniformSkoda.Orbifold.Atlas
public import UniformSkoda.Comparison.Depth
public import UniformSkoda.Torus.Convex
public import UniformSkoda.Integration.Average
public import UniformSkoda.OriginalChange
public import UniformSkoda.OriginalMetric
public import UniformSkoda.OriginalCharts
public import UniformSkoda.MongeAmpere.Polarized
public import UniformSkoda.Examples.ConicKahlerEstimate
public import UniformSkoda.Examples.Cubic.Nonzero
public import UniformSkoda.Examples.Line

/-!
# Uniform Skoda integrability and Calabi–Yau degeneration

Yang Li, Analysis & PDE 17 (2024), 2247–2256.

* `UniformSkoda.Original.theorem_1_1` gives Tian's inequality on a fixed
  compact connected Kähler manifold, including singular potentials.
  `UniformSkoda.MongeAmpere.connected_iff` shows why connectedness is needed.
* `UniformSkoda.Original.theorem_2_9` starts from a proper analytic family with
  simple normal crossings and smooth local Kähler potentials. It proves
  both uniform mass and exponential bounds on the original fibres.
  `theorem_2_9_uniform` fixes the exponent before the measure and gives
  a bound linear in the local constant in (4). The local version
  fixes one exponent for every set of weights. The reference version
  characterizes (4) by domination by a full-support probability and
  allows local tests in one frame through each point.
* `UniformSkoda.Original.theorem_1_3` uses projectivity, connected scheme fibres,
  an ample invertible module and triviality of the absolute canonical sheaf.
  It constructs the immersions by actual sections of the tensor powers
  and proves (1) for the intrinsic measure (2). The proof uses
  `theorem_1_3_uniform`, which fixes the exponent before the power
  and the sections, via the change of metric in §3.2.
  `theorem_1_3_parameter` handles any given regular parameter, proves
  the uniqueness in (2) and shows that the zero potential is admissible.
* `UniformSkoda.Original.theorem_1_3_baseChange` includes ramified changes
  of the base parameter.
* `UniformSkoda.Original.theorem_3_1` proves the smooth Kołodziej estimate
  by sublevel iteration and an auxiliary complex Monge–Ampère equation.
  `UniformSkoda.MongeAmpere.theorem_3_1` uses local Kähler potentials.
  The version `theorem_3_1_psh` takes (1) for all normalized potentials.
* `UniformSkoda.Original.theorem_1_4` constructs the normalized solution
  on the original fibre, checks Ricci-flatness, and gives uniform
  pointwise, continuous and essential supremum bounds. The parameter,
  uniform and base-change versions parallel Theorem 1.3.
  `theorem_1_4_charts` derives the bound from `theorem_3_1_psh`
  using precisely the same local weights as the singular tests in 1.3.
  `theorem_1_4_independent` constructs one Ricci-flat metric for all
  polarizing embeddings. `theorem_1_4_changeMetric` gives the formula
  and the uniform bound for the change of normalized potentials.
* `UniformSkoda.Punctured.theorem_1_4_polarized` is the coordinate statement
  with existence and uniqueness, starting with the polarization.
* `UniformSkoda.Examples.Cubic.nonconstant_solution` exhibits a nonconstant
  solution on each sufficiently small cubic, by a calculation at a flex.
* Proposition 2.7 is `Skoda.classicalLocalSkoda`.
* `UniformSkoda.Intrinsic.theorem_2_9` gives (4) and the estimate directly on
  the fibres. `UniformSkoda.Intrinsic.theorem_2_9_by_parts` gives both bounds
  for a fixed ambient metric with smooth potentials.
* For Theorem 2.9, `UniformSkoda.Snc.theorem_2_9_strata` selects the strata and
  finite chart cover before the weights and measures are given.
  `UniformSkoda.Snc.theorem_2_9_cover` accepts an arbitrary fixed finite cover.
* `UniformSkoda.Snc.theorem_2_9_strata_by_parts` proves the estimate by
  the test function and integration by parts in §§2.1–2.3.
* `UniformSkoda.Intrinsic.theorem_1_3` starts with the polarization, constructs
  the embeddings and gives (1) and (2) on the original complex points.
  The measure is independent of the embedding.
* `UniformSkoda.Punctured.theorem_1_3_polarized` is the corresponding statement
  in projective coordinates, with explicit conditions on the sections.
* `UniformSkoda.Punctured.theorem_1_3` is the scheme version of Theorem 1.3
  on the full punctured curve. The algebraic family, polarization and
  canonical section are specified before choosing a parameter.
* `UniformSkoda.Paper.theorem_1_3_at` starts at a marked point of a smooth affine
  curve, constructs a local parameter and proves Theorem 1.3 with the
  unique graph volume on the given projective fibre.
* `UniformSkoda.Embedded.theorem_1_3_at` starts with compatible affine ideals
  and works uniformly in the choice of generating form.
* `UniformSkoda.ProjectiveScheme.theorem_1_3_at` uses a closed immersion of
  schemes, a smooth morphism of relative dimension `n`, and generators
  on the structure sheaf. `UniformSkoda.ProjectiveScheme.fibreEquiv` identifies
  the complex fibre with all morphisms from the spectrum of the field
  over a chosen complex point of the curve.
* `UniformSkoda.Descent.algebraic` applies `UniformSkoda.Original.theorem_2_9` on the
  reduced model. Its proof uses the barycentre construction at Lemma 2.6.
* `UniformSkoda.Original.theorem_1_3_direct` and `UniformSkoda.Original.theorem_1_4_direct`
  give proofs of the same statements by direct propagation.

See the README for references and for the scope of the analytic reduction.
-/
