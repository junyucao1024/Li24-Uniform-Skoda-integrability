module

import Solution
import UniformSkoda.Kolodziej.Cutoff
import CalabiYau.MongeAmpere.Uniqueness
import CalabiYau.Analysis.Elliptic.Schauder.InteriorEstimate
import CalabiYau.Geometry.Kahler.Poisson.Solvability
import CalabiYau.Geometry.Kahler.Sobolev.Compact
import CalabiYau.Geometry.Kahler.Sobolev.Poincare
import Comparator.Assembly

/-!
# Axiom audit

Run `lake build Solution && lake env lean Audit.lean`. This file has no role in
the proofs. Each report should list only propext, Classical.choice, Quot.sound.
-/

#print axioms OAI.SharpNodal.Profiles.local_positive_measure_uniform
#print axioms OAI.SharpNodal.Profiles.logarithmic_fundamental_solution
#print axioms OAI.SharpNodal.Profiles.aeLogPotential_distribution
#print axioms OAI.SharpNodal.Profiles.weylRepresentative_ae
#print axioms OAI.SharpNodal.Profiles.ae_potential_decomposition
#print axioms OAI.SharpNodal.Profiles.profile_ae_decomposition_uniform
#print axioms PshLines.DiscPshOn.ball_deficit_le
#print axioms PshLines.DiscPshOn.ae_finite_and_integrableOn_ball
#print axioms PshLines.PlurisubharmonicOn.locallyIntegrableOn_toReal
#print axioms PshLines.DiscPshOn.comp_affine
#print axioms UniformSkoda.localL1_of_center_lower_bound
#print axioms UniformSkoda.localL1_and_integrable
#print axioms UniformSkoda.localL1_affine_coordinates
#print axioms UniformSkoda.smooth_nonpositive_local_L1
#print axioms Skoda.classicalLocalSkoda_dim_zero
#print axioms Skoda.classicalLocalSkoda_dim_one
#print axioms Skoda.classicalLocalSkoda_real
#print axioms Skoda.classicalLocalSkoda
#print axioms Skoda.classicalLocalSkoda_noteEuclideanVolume

#print axioms UniformSkoda.Model.uniform_slice_point
#print axioms UniformSkoda.Model.uniform_boxes
#print axioms UniformSkoda.Model.classUpper_iff_cartesian
#print axioms UniformSkoda.theorem_2_9
#print axioms UniformSkoda.Model.Components.CanonicalVolume.mass_bounds
#print axioms UniformSkoda.Model.Components.CanonicalVolume.classUpper
#print axioms UniformSkoda.localizedValue_hasOrders
#print axioms UniformSkoda.Model.Components.canonicalVolume_of_local
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.patchEquiv_symm_point
#print axioms UniformSkoda.Model.HasSkodaEstimate.transport_sections

#print axioms UniformSkoda.Model.uniform_dyadic_average
#print axioms UniformSkoda.Model.uniform_comparable_average
#print axioms UniformSkoda.Model.uniform_annular_average_range
#print axioms UniformSkoda.Model.uniform_nested_average
#print axioms UniformSkoda.Model.coordinateNormalized_iff
#print axioms UniformSkoda.theorem_2_9_coordinate
#print axioms UniformSkoda.Snc.Family.exists_adapted_radii
#print axioms UniformSkoda.Snc.theorem_2_9
#print axioms UniformSkoda.Snc.theorem_2_9_cover
#print axioms UniformSkoda.Snc.theorem_2_9_strata

#print axioms UniformSkoda.Reduction.CurveChart.exists_of_smooth
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.jacobianCondition_of_smooth
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.exists_monomial_model
#print axioms UniformSkoda.Reduction.exists_analytic_reduction
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.exists_ramified_model
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.exists_ramified_punctured_model
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.exists_holomorphic_ramified_model
#print axioms UniformSkoda.Ramification.chart_quotient
#print axioms UniformSkoda.Orbifold.exists_power_lift
#print axioms UniformSkoda.Orbifold.lifts_differ_by_rotation
#print axioms UniformSkoda.Orbifold.lift_isotropy_equiv
#print axioms UniformSkoda.Orbifold.transition_of_germs
#print axioms UniformSkoda.Reduction.Modification.Uniformization.finite_analytic_quotient_atlas
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.exists_analytic_quotient_model

#print axioms UniformSkoda.Reduction.Modification.Uniformization.volume_unique
#print axioms UniformSkoda.Reduction.Modification.estimate
#print axioms UniformSkoda.Reduction.Projective.Equations.estimate
#print axioms UniformSkoda.Reduction.Projective.TopForm.canonical
#print axioms UniformSkoda.Reduction.Projective.TopForm.coefficient_eq_eval
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.Trivialization.toTopForm
#print axioms UniformSkoda.FSFamily.discNormalized_iff_normalized
#print axioms UniformSkoda.theorem_1_3
#print axioms UniformSkoda.theorem_1_3_at

#print axioms UniformSkoda.Model.Components.CanonicalVolume.mass_growth
#print axioms UniformSkoda.MassGrowth.unique
#print axioms UniformSkoda.Reduction.Modification.mass_growth
#print axioms UniformSkoda.Reduction.Projective.AlgebraicFamily.Trivialization.volume_growth
#print axioms UniformSkoda.Reduction.Modification.ramified_classUpper
#print axioms UniformSkoda.Model.liftMeasure_restrict
#print axioms UniformSkoda.Model.fibre_embedding
#print axioms UniformSkoda.Model.map_liftMeasure
#print axioms UniformSkoda.Model.eq_liftMeasure_iff
#print axioms UniformSkoda.Model.liftMeasure_mass
#print axioms UniformSkoda.Model.lintegral_image
#print axioms UniformSkoda.Model.classUpper_liftMeasure
#print axioms UniformSkoda.Model.uniformSkoda_of_orders
#print axioms UniformSkoda.Model.HasSkodaEstimate.transport_pullback
#print axioms UniformSkoda.Reduction.Modification.Uniformization.Subordinate.lift_classUpper
#print axioms UniformSkoda.Reduction.Modification.Uniformization.transfer_of_classUpper
#print axioms UniformSkoda.Reduction.Modification.estimate_of_classUpper
#print axioms UniformSkoda.theorem_1_3_via_classUpper

#print axioms UniformSkoda.Paper.volumeAt_iff
#print axioms UniformSkoda.Paper.theorem_1_3
#print axioms UniformSkoda.Paper.theorem_1_3_at
#print axioms UniformSkoda.Paper.volumeIn_unique
#print axioms UniformSkoda.Paper.theorem_1_3_baseChange
#print axioms UniformSkoda.Paper.eventually_measure_eq
#print axioms UniformSkoda.Paper.theorem_1_3_uniform_generator

#print axioms UniformSkoda.Embedded.Compatible.exists_equations
#print axioms UniformSkoda.Embedded.volumeAt_patchIdeal_iff
#print axioms UniformSkoda.Embedded.theorem_1_3
#print axioms UniformSkoda.Embedded.theorem_1_3_at
#print axioms UniformSkoda.Embedded.Compatible.overlapEquiv
#print axioms UniformSkoda.Embedded.Compatible.overlap_iff
#print axioms UniformSkoda.Embedded.theorem_1_3_at_localized
#print axioms UniformSkoda.Embedded.Homogeneous.patches_globalIdeal
#print axioms UniformSkoda.Embedded.Homogeneous.saturatedEquivCompatible
#print axioms UniformSkoda.Embedded.Homogeneous.theorem_1_3_at

#print axioms UniformSkoda.ProjectiveScheme.compatible
#print axioms UniformSkoda.ProjectiveScheme.quotientEquiv
#print axioms UniformSkoda.ProjectiveScheme.smooth_chart
#print axioms UniformSkoda.ProjectiveScheme.pointEquiv
#print axioms UniformSkoda.ProjectiveScheme.fibreEquiv
#print axioms UniformSkoda.ProjectiveScheme.fibre_eq
#print axioms UniformSkoda.ProjectiveScheme.fibre_eq_commonZeros
#print axioms UniformSkoda.ProjectiveScheme.generatorEquiv
#print axioms UniformSkoda.ProjectiveScheme.hasSectionCoefficient_iff
#print axioms UniformSkoda.ProjectiveScheme.volumeAt_iff
#print axioms UniformSkoda.ProjectiveScheme.theorem_1_3
#print axioms UniformSkoda.ProjectiveScheme.theorem_1_3_over
#print axioms UniformSkoda.ProjectiveScheme.theorem_1_3_at

#print axioms UniformSkoda.ProjectiveScheme.changeAffine_isLocalization
#print axioms UniformSkoda.ProjectiveScheme.opensRange_changeBase_away
#print axioms UniformSkoda.ProjectiveScheme.isPullback_changeBase_away
#print axioms UniformSkoda.ProjectiveScheme.GlobalGenerator.restrict
#print axioms UniformSkoda.Punctured.fibre_at
#print axioms UniformSkoda.Punctured.embedPart_smooth
#print axioms UniformSkoda.Punctured.sectionsEquiv_eval
#print axioms UniformSkoda.Punctured.hasCoefficient_iff
#print axioms UniformSkoda.Punctured.volumeAt_iff
#print axioms UniformSkoda.Punctured.theorem_1_3_parameter
#print axioms UniformSkoda.Punctured.theorem_1_3

#print axioms UniformSkoda.Examples.Point.estimate
#print axioms UniformSkoda.Examples.Point.volumeAt_dirac
#print axioms UniformSkoda.Examples.Point.estimate_dirac

#print axioms UniformSkoda.Comparison.unbounded_depth
#print axioms UniformSkoda.Comparison.valley_psh
#print axioms UniformSkoda.Comparison.lower_of_centre
#print axioms UniformSkoda.Comparison.blowup_parameter
#print axioms UniformSkoda.Comparison.blowup_not_simple

-- Sections, absolute immersion, and intrinsic topology
#print axioms UniformSkoda.ProjectiveScheme.isPullback_changeBase
#print axioms UniformSkoda.Punctured.fibre_graph
#print axioms UniformSkoda.Punctured.graph_coordinates
#print axioms UniformSkoda.Punctured.theorem_1_3_absolute
#print axioms UniformSkoda.Punctured.theorem_1_3_baseChange
#print axioms UniformSkoda.Punctured.theorem_1_3_coordinate
#print axioms UniformSkoda.Punctured.connectedFibre_iff_projective
#print axioms UniformSkoda.Punctured.ComplexFibre.projectiveHomeomorph
#print axioms UniformSkoda.Punctured.ComplexFibre.holomorphicOn_iff_differentiableOn_lift
#print axioms UniformSkoda.Punctured.SchemePoint.paramAt_iff_projective
#print axioms UniformSkoda.Polarization.Bundle.Ample.eventually_embedding
#print axioms UniformSkoda.Punctured.theorem_1_3_ample
#print axioms UniformSkoda.Punctured.theorem_1_3_ample_baseChange
#print axioms UniformSkoda.Punctured.theorem_1_3_polarized

-- Formula (2) and the estimate on the actual complex fibres
#print axioms UniformSkoda.Punctured.ComplexFibre.normalized_iff_projective
#print axioms UniformSkoda.Punctured.ComplexFibre.Normalized.exists_extension
#print axioms UniformSkoda.Punctured.ComplexFibre.exists_probability
#print axioms UniformSkoda.Punctured.ComplexFibre.Probability.unique
#print axioms UniformSkoda.Punctured.SchemePoint.ParamAt.existsUnique_evaluates
#print axioms UniformSkoda.Punctured.evalDifferential_eq_of_sectionValue
#print axioms UniformSkoda.Punctured.Corresponds.graph_coefficient_iff
#print axioms UniformSkoda.GraphDensityAt.map_fibre_iff
#print axioms UniformSkoda.Punctured.ComplexFibre.measurableEmbedding_inclusion
#print axioms UniformSkoda.Punctured.ComplexFibre.rawVolume_iff_volume
#print axioms UniformSkoda.Punctured.ComplexFibre.calabiYau_iff_probability
#print axioms UniformSkoda.Punctured.ComplexFibre.CalabiYau.unique
#print axioms UniformSkoda.Punctured.ComplexFibre.CalabiYau.eq_probability
#print axioms UniformSkoda.Punctured.ComplexFibre.probability_eq_zero_of_no_generator
#print axioms UniformSkoda.Punctured.theorem_1_3_intrinsic
#print axioms UniformSkoda.Intrinsic.theorem_1_3_parameter
#print axioms UniformSkoda.Intrinsic.theorem_1_3

-- Theorem 2.9 on the given fibres and total mass from (4)
#print axioms UniformSkoda.Snc.Family.fibreNormalized_iff
#print axioms UniformSkoda.Snc.theorem_2_9_cover_on_fibres
#print axioms UniformSkoda.Snc.theorem_2_9_on_fibres
#print axioms UniformSkoda.Snc.theorem_2_9_cover_on_fibres_by_parts
#print axioms UniformSkoda.Snc.theorem_2_9_on_fibres_by_parts
#print axioms UniformSkoda.Snc.Family.Polydisc.stratumBound_iff_measure
#print axioms UniformSkoda.Snc.Family.Polydisc.stratumBound_of_logDensity_ae
#print axioms UniformSkoda.Snc.Family.Polydisc.comparison_map_log
#print axioms UniformSkoda.Snc.Family.Polydisc.stratumBound_iff_fibre_measure
#print axioms UniformSkoda.Snc.mass_bound_of_strata
#print axioms UniformSkoda.Snc.mass_bound_on_fibres
#print axioms UniformSkoda.Snc.Family.ClassBound.mass
#print axioms UniformSkoda.Snc.Family.classBound_iff_eventually
#print axioms UniformSkoda.Snc.Family.classAt_majorant
#print axioms UniformSkoda.Snc.Family.isGreatest_classMajorant
#print axioms UniformSkoda.Snc.Family.classBound_majorant
#print axioms UniformSkoda.Snc.Family.ClassAt.le_smul_majorant
#print axioms UniformSkoda.Snc.Family.Polydisc.independentWeight_le
#print axioms UniformSkoda.Snc.Family.Polydisc.polarDensity_graphTransition_eq
#print axioms UniformSkoda.Snc.Family.Polydisc.polarDensity_graphTransition_le
#print axioms UniformSkoda.Snc.Family.Polydisc.chartMeasure_le
#print axioms UniformSkoda.Snc.Family.Polydisc.classMeasure_eq_restrict
#print axioms UniformSkoda.Snc.Family.Polydisc.exists_local_constant
#print axioms UniformSkoda.Snc.Family.classBound_iff_local
#print axioms UniformSkoda.Snc.Family.classBound_iff_of_cover
#print axioms UniformSkoda.Snc.Family.Polydisc.chartMeasure_le_majorant
#print axioms UniformSkoda.Snc.Family.Polydisc.chartMeasure_pos
#print axioms UniformSkoda.Snc.Family.exists_chartMeasure_lower
#print axioms UniformSkoda.Snc.Family.classMajorant_lower
#print axioms UniformSkoda.Snc.Family.classMajorant_mass
#print axioms UniformSkoda.Snc.Family.classAt_iff_le_majorant
#print axioms UniformSkoda.Snc.Family.classProbability_full
#print axioms UniformSkoda.Snc.Family.localClassBound_iff_le_probability
#print axioms UniformSkoda.Snc.Family.exists_reference_probability
#print axioms UniformSkoda.Intrinsic.theorem_2_9
#print axioms UniformSkoda.Intrinsic.theorem_2_9_by_parts

-- §§2.1–2.2. Test functions and torus averages
#print axioms UniformSkoda.Snc.Family.exists_divisorFunction
#print axioms UniformSkoda.TestFunction.Profile.contDiff_phi
#print axioms UniformSkoda.TestFunction.Profile.convex_phi
#print axioms UniformSkoda.TestFunction.Profile.deriv2_phi_ge
#print axioms UniformSkoda.TestFunction.Profile.abs_deriv_phi_le
#print axioms UniformSkoda.TestFunction.local_estimates
#print axioms UniformSkoda.TestFunction.IsFrame.leviTrace_eq_of_fibre_and_frame
#print axioms UniformSkoda.Snc.Family.Polydisc.transition_leviTrace
#print axioms UniformSkoda.Snc.Family.AmbientMetric.fibreTrace_eq
#print axioms UniformSkoda.Snc.Family.AmbientMetric.eventually_existsUnique_volume
#print axioms UniformSkoda.Snc.Family.AmbientMetric.positiveRegularVolume
#print axioms UniformSkoda.Snc.Family.AmbientMetric.exists_volume_bounds
#print axioms UniformSkoda.Snc.Family.PositiveRegularVolume.neighbour_trace
#print axioms UniformSkoda.Snc.Family.DivisorFunction.hasGoodTests
#print axioms UniformSkoda.Snc.lemma_2_1_of_volume
#print axioms UniformSkoda.Snc.lemma_2_1
#print axioms UniformSkoda.Torus.lemma_2_2
#print axioms UniformSkoda.Torus.lemma_2_2_annulus
#print axioms UniformSkoda.Torus.lemma_2_2_unit
#print axioms UniformSkoda.Torus.integral_box
#print axioms UniformSkoda.Torus.deficit_le_near_centre
#print axioms UniformSkoda.Torus.integral_meanDeficit
#print axioms UniformSkoda.Torus.meanDeficit_le_centre_box
#print axioms UniformSkoda.Torus.boxDeficit_le_of_mean
#print axioms UniformSkoda.Chart.boxDeficit_bounds
#print axioms UniformSkoda.Chart.meanDeficit_of_centre_l1
#print axioms UniformSkoda.Chart.slicePoint_of_meanDeficit

-- A metric from a family of local potentials
#print axioms UniformSkoda.Kahler.hessian_unique
#print axioms UniformSkoda.Kahler.hessian_posDef
#print axioms UniformSkoda.Kahler.pairing_change
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.length_eq
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.change
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.hasPotentials
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.pshOn_chart
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.pshOn_disc
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.eventually_fibreNormalized_zero
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.pshOn_frameChange
#print axioms UniformSkoda.Snc.Family.LocalPsh.upperSemicontinuousOn
#print axioms UniformSkoda.Snc.Family.LocalPsh.pshOn_disc
#print axioms UniformSkoda.Snc.Family.LocalPsh.normalized
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.eventually_normalized_iff_model
#print axioms UniformSkoda.Snc.Family.KahlerPotentials.eventually_fibreNormalized_iff_localPsh
#print axioms UniformSkoda.Model.uniform_piece_exponent_of_slices
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.exponent_local
#print axioms UniformSkoda.Snc.Family.kahlerPotentials_iff
#print axioms UniformSkoda.Snc.Family.AmbientMetric.Realizes.gram_eq

-- §§2.3–2.6. Passing from the original integration argument to the scale estimates
#print axioms UniformSkoda.Snc.Family.eventually_graphPsh
#print axioms UniformSkoda.Integration.sum_dz_adjugate_at
#print axioms UniformSkoda.Integration.exists_local_cone
#print axioms UniformSkoda.Integration.local_pairing
#print axioms UniformSkoda.Snc.Family.exists_graphPartition
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.graph
#print axioms UniformSkoda.Snc.Family.AmbientMetric.pairing_nonneg
#print axioms UniformSkoda.Snc.Family.AmbientMetric.abs_integral_trace
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.uniform_bound
#print axioms UniformSkoda.Snc.Family.initial_sup
#print axioms UniformSkoda.Snc.Family.RegularVolume.ballChain_all
#print axioms UniformSkoda.Integration.transfer_ereal
#print axioms UniformSkoda.Snc.Family.GoodTest.transfer_sup
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.step
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.all_sup
#print axioms UniformSkoda.Snc.lemma_2_3_by_chains
#print axioms UniformSkoda.Snc.proposition_2_4_all_radii
#print axioms UniformSkoda.Snc.proposition_2_4_by_parts
#print axioms UniformSkoda.Snc.Family.refine_component_preconnected
#print axioms UniformSkoda.Snc.Family.refine_exponent
#print axioms UniformSkoda.Snc.Family.AmbientMetric.refine_volume
#print axioms UniformSkoda.Snc.proposition_2_4_by_parts_refined
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.high_in_open_refined
#print axioms UniformSkoda.Model.allSlices_of_height
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.uniform_slice_point
#print axioms UniformSkoda.Integration.box_l1_at
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.centreBound
#print axioms UniformSkoda.Snc.Family.CentreBound.meanDeficit
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.uniform_torus_average
#print axioms UniformSkoda.Snc.lemma_2_6_by_parts
#print axioms UniformSkoda.Snc.uniform_dyadic_average_by_parts
#print axioms UniformSkoda.Snc.corollary_2_8_by_parts
#print axioms UniformSkoda.Snc.theorem_2_9_cover_of_slices
#print axioms UniformSkoda.Snc.theorem_2_9_cover_by_parts
#print axioms UniformSkoda.Snc.theorem_2_9_given_strata_by_parts
#print axioms UniformSkoda.Snc.theorem_2_9_strata_by_parts

-- High powers of the polarization
#print axioms UniformSkoda.Polarization.Bundle.projectiveMap_immersion
#print axioms UniformSkoda.Polarization.Bundle.Section.exists_extension
#print axioms UniformSkoda.Polarization.Bundle.Section.exists_twist
#print axioms UniformSkoda.Polarization.Bundle.eventually_degrees
#print axioms UniformSkoda.Polarization.Bundle.Section.eventually_generates
#print axioms UniformSkoda.Polarization.Bundle.Ample.exists_trivial_cover
#print axioms UniformSkoda.Polarization.Bundle.Ample.eventually_generating_finite
#print axioms UniformSkoda.Polarization.Bundle.Subcover.ample_iff
#print axioms UniformSkoda.Polarization.Bundle.embedding_of_generating_cover

-- Uniformity under arbitrary nonconstant changes of base coordinate
#print axioms UniformSkoda.Punctured.ComplexFibre.scaledNormalized_iff_projective
#print axioms UniformSkoda.Punctured.ComplexFibre.ScaledNormalized.exists_extension
#print axioms UniformSkoda.Punctured.ComplexFibre.RawVolume.baseChange
#print axioms UniformSkoda.Punctured.ComplexFibre.rawVolumeIn_unique
#print axioms UniformSkoda.Punctured.ComplexFibre.CalabiYau.baseChange
#print axioms UniformSkoda.Punctured.ComplexFibre.probability_map
#print axioms UniformSkoda.Intrinsic.theorem_1_3_baseChange

-- Nonvacuity. The punctured affine line and a projective nodal degeneration
#print axioms UniformSkoda.Examples.Point.lineForm_generates
#print axioms UniformSkoda.Examples.Line.ample
#print axioms UniformSkoda.Examples.Line.connected
#print axioms UniformSkoda.Examples.Line.estimate
#print axioms UniformSkoda.Examples.Line.admissible
#print axioms UniformSkoda.Examples.Line.probability_dirac
#print axioms UniformSkoda.Examples.Line.integral_eq_one
#print axioms UniformSkoda.Examples.Line.estimate_dirac
#print axioms UniformSkoda.Reduction.Projective.normalized_zero
#print axioms UniformSkoda.Reduction.Projective.exists_normalized_pole
#print axioms UniformSkoda.Snc.Family.Polydisc.patchMass_bounds
#print axioms UniformSkoda.Snc.Family.Polydisc.patchMeasure_estimate
#print axioms UniformSkoda.Snc.Family.Polydisc.patchProbability_estimate
#print axioms UniformSkoda.Examples.Conic.proper
#print axioms UniformSkoda.Examples.Conic.connected_fibre
#print axioms UniformSkoda.Examples.Conic.component_connected
#print axioms UniformSkoda.Examples.Conic.simple
#print axioms UniformSkoda.Examples.Conic.submersion
#print axioms UniformSkoda.Examples.Conic.mfderiv_surjective_iff
#print axioms UniformSkoda.Examples.Conic.exponent_zero
#print axioms UniformSkoda.Examples.Conic.normalized_project
#print axioms UniformSkoda.Examples.Conic.node_mass_bounds
#print axioms UniformSkoda.Examples.Conic.node_probability_estimate
#print axioms UniformSkoda.Examples.Conic.node_support_estimate
#print axioms UniformSkoda.Examples.Conic.node_tail_estimate
#print axioms UniformSkoda.TestFunction.levi_log_norm_sq
#print axioms UniformSkoda.TestFunction.levi_fsPotential_pos
#print axioms UniformSkoda.TestFunction.levi_fsWithBase_pos
#print axioms UniformSkoda.Examples.Conic.kahler
#print axioms UniformSkoda.estimate_via_classUpper
#print axioms UniformSkoda.Examples.Conic.background
#print axioms UniformSkoda.Examples.Conic.background_hasPotentials
#print axioms UniformSkoda.Examples.Conic.lemma_2_1
#print axioms UniformSkoda.Examples.Conic.test_pairing
#print axioms UniformSkoda.Examples.Conic.tube_integral
#print axioms UniformSkoda.Examples.Conic.node_probability_by_parts
#print axioms UniformSkoda.Examples.Conic.node_poles_by_parts
#print axioms UniformSkoda.Reduction.Projective.exists_normalized_pole_at
#print axioms UniformSkoda.Examples.Cubic.smooth
#print axioms UniformSkoda.Examples.Cubic.differentialEquiv
#print axioms UniformSkoda.Examples.Cubic.rank_prime
#print axioms UniformSkoda.Examples.Cubic.rank
#print axioms UniformSkoda.Examples.Cubic.connected
#print axioms UniformSkoda.Examples.Cubic.pathConnected
#print axioms UniformSkoda.Examples.Cubic.infinite_fibre
#print axioms UniformSkoda.Examples.Cubic.patchForm_generates
#print axioms UniformSkoda.Examples.Cubic.patchForm_overlap
#print axioms UniformSkoda.Examples.Cubic.volumeForm
#print axioms UniformSkoda.Examples.Cubic.estimate
#print axioms UniformSkoda.Examples.Cubic.poles
#print axioms UniformSkoda.Connected.OnLines.polynomial
#print axioms UniformSkoda.Connected.Selection.all_of_mem
#print axioms UniformSkoda.Connected.primitive_projection
#print axioms UniformSkoda.Connected.lift_root
#print axioms UniformSkoda.Connected.proper_project_eval
#print axioms UniformSkoda.Connected.dense_project_of_domain
#print axioms UniformSkoda.Connected.affine
#print axioms UniformSkoda.Connected.schemePoints_iff
#print axioms UniformSkoda.Connected.pullbackHomeomorph
#print axioms UniformSkoda.Connected.connectedFibre_iff_pullback
#print axioms UniformSkoda.Connected.connectedFibre
#print axioms AlgebraicGeometry.isProper_of_isProjectiveMorphism
#print axioms UniformSkoda.Intrinsic.theorem_1_3_projective

-- Theorem 1.3 with invertible sheaves and the canonical sheaf on the original scheme
#print axioms UniformSkoda.isProper_projectiveBundle
#print axioms UniformSkoda.isProper_of_isProjective
#print axioms UniformSkoda.isProper_of_isLocallyProjective
#print axioms Stacks.AmpleTheory.exists_affineOpen_trivialization
#print axioms Stacks.AmpleTheory.isAmple_iff_forall_affine_nonvanishingOpen
#print axioms UniformSkoda.Polarization.Sheaf.power_transition
#print axioms UniformSkoda.Polarization.Sheaf.sectionEquiv
#print axioms UniformSkoda.Polarization.Sheaf.sectionEquiv_locus
#print axioms UniformSkoda.Polarization.Sheaf.sectionEquiv_ratio_eq_iff
#print axioms UniformSkoda.Polarization.Sheaf.ample_iff
#print axioms UniformSkoda.Polarization.Sheaf.ofBundle
#print axioms UniformSkoda.Polarization.Sheaf.eventually_embedding
#print axioms UniformSkoda.Punctured.OverChart.regular_coefficient
#print axioms UniformSkoda.Punctured.SchemePoint.value_sectionValue
#print axioms UniformSkoda.Punctured.sectionValue_clear
#print axioms UniformSkoda.Punctured.ComplexFibre.VolumeGraph.density_regular
#print axioms UniformSkoda.Punctured.ComplexFibre.VolumeGraph.measure_pos
#print axioms UniformSkoda.Punctured.ComplexFibre.RawVolume.graph_cover
#print axioms UniformSkoda.Punctured.ComplexFibre.RawVolume.isOpenPosMeasure
#print axioms UniformSkoda.Punctured.ComplexFibre.CalabiYau.isOpenPosMeasure
#print axioms UniformSkoda.Punctured.ComplexFibre.compactSpace_of_immersion
#print axioms UniformSkoda.Punctured.ComplexFibre.Normalized.pshOn_lift
#print axioms UniformSkoda.Punctured.ComplexFibre.section_polynomial
#print axioms UniformSkoda.Punctured.ComplexFibre.section_pole_bound
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.lift_eq
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.value_relative
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.relative_pole_bound
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.log_relative_bound
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.relativePotential_eq
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.continuous_relativePotential
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.relativePotential_bound
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.scaled_relativePotential_bound
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.harmonic_relative
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.changeMetric_disc
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.changeMetric_normalized
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.changeMetric_integral
#print axioms UniformSkoda.Intrinsic.parameter_and_embeddings
#print axioms UniformSkoda.Intrinsic.theorem_1_3_sheaf
#print axioms UniformSkoda.Intrinsic.theorem_1_3_sheaf_baseChange
#print axioms Stacks.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections
#print axioms Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso_inv_ιMulti
#print axioms UniformSkoda.Canonical.oneEquiv
#print axioms UniformSkoda.Canonical.oneEquiv_res
#print axioms UniformSkoda.Canonical.formsEquiv
#print axioms UniformSkoda.Canonical.formsEquiv_res
#print axioms UniformSkoda.Canonical.bijective_smul
#print axioms UniformSkoda.Canonical.formEquiv_restrict
#print axioms UniformSkoda.Canonical.smooth_complexBase
#print axioms UniformSkoda.Canonical.exists_iso
#print axioms UniformSkoda.Canonical.generator
#print axioms UniformSkoda.Canonical.exists_trivialization
#print axioms UniformSkoda.Canonical.trivializationEquiv
#print axioms UniformSkoda.Original.canonical_trivial_iff
#print axioms UniformSkoda.Original.equationTwo_iff
#print axioms UniformSkoda.Original.EquationTwo.unique
#print axioms UniformSkoda.Original.EquationTwo.eq_probability
#print axioms UniformSkoda.Original.EquationTwo.isOpenPosMeasure
#print axioms UniformSkoda.Original.theorem_1_3_parameter
#print axioms UniformSkoda.Original.theorem_1_3_uniform
#print axioms UniformSkoda.Original.theorem_1_3
#print axioms UniformSkoda.Original.theorem_1_3_baseChange
#print axioms UniformSkoda.Original.theorem_2_9_local
#print axioms UniformSkoda.Original.theorem_2_9_reference
#print axioms UniformSkoda.Original.theorem_2_9_uniform
#print axioms UniformSkoda.Original.theorem_2_9

#print axioms UniformSkoda.Fixed.chart_bound
#print axioms UniformSkoda.Fixed.Step.of_charts

#print axioms UniformSkoda.MongeAmpere.NormalizedPsh.upperSemicontinuous
#print axioms UniformSkoda.MongeAmpere.analytic_transition
#print axioms UniformSkoda.MongeAmpere.LocalMetric.frame
#print axioms UniformSkoda.MongeAmpere.NormalizedPsh.in_chart
#print axioms UniformSkoda.MongeAmpere.normalizedPsh_iff

#print axioms UniformSkoda.MongeAmpere.smooth_bound
#print axioms UniformSkoda.MongeAmpere.connected_iff
#print axioms UniformSkoda.MongeAmpere.theorem_3_1_psh

#print axioms UniformSkoda.MongeAmpere.Psh.nonpos
#print axioms UniformSkoda.MongeAmpere.PositiveIn.continuousOn
#print axioms UniformSkoda.MongeAmpere.Psh.local_psh
#print axioms UniformSkoda.MongeAmpere.PositiveIn.levi_nonneg
#print axioms UniformSkoda.MongeAmpere.LocalKahler.continuous_of_positive
#print axioms UniformSkoda.MongeAmpere.Psh.of_smooth

#print axioms UniformSkoda.Fixed.Step.global

#print axioms UniformSkoda.MongeAmpere.LocalKahler.of_metric
#print axioms UniformSkoda.Fixed.of_density
#print axioms UniformSkoda.Original.theorem_1_1
#print axioms UniformSkoda.MongeAmpere.theorem_1_1

#print axioms UniformSkoda.Kolodziej.solve_positive
#print axioms UniformSkoda.Kolodziej.auxiliary
#print axioms UniformSkoda.Kolodziej.sublevel

#print axioms UniformSkoda.Kolodziej.Normalized.shift
#print axioms UniformSkoda.Kolodziej.Solves.recenter
#print axioms UniformSkoda.Kolodziej.Solves.same_metric

#print axioms UniformSkoda.Kolodziej.SkodaBound.connected
#print axioms UniformSkoda.Kolodziej.Solves.connected

#print axioms UniformSkoda.Kolodziej.Normalized.nonpos
#print axioms UniformSkoda.Kolodziej.normalize
#print axioms UniformSkoda.Kolodziej.at_contact
#print axioms UniformSkoda.Kolodziej.compare

#print axioms UniformSkoda.Kolodziej.cutoff

#print axioms UniformSkoda.Kolodziej.linfty_of_pointwise
#print axioms UniformSkoda.Original.theorem_3_1

#print axioms UniformSkoda.Kolodziej.estimate

#print axioms UniformSkoda.Kolodziej.Solves.density_eq
#print axioms UniformSkoda.Kolodziej.Solves.unique
#print axioms UniformSkoda.Kolodziej.solve_density

#print axioms UniformSkoda.Kolodziej.scale_pos
#print axioms UniformSkoda.Kolodziej.tail
#print axioms UniformSkoda.Kolodziej.exponential_decay

#print axioms UniformSkoda.Kolodziej.Solves.isPotential
#print axioms UniformSkoda.Kolodziej.Solves.volume_eq
#print axioms UniformSkoda.Kolodziej.volume_invariant
#print axioms UniformSkoda.Kolodziej.Solves.probability
#print axioms UniformSkoda.Kolodziej.Solves.openPos

#print axioms UniformSkoda.MongeAmpere.analyticAt_rescale
#print axioms UniformSkoda.MongeAmpere.analyticAt_change_lift
#print axioms UniformSkoda.MongeAmpere.Adapted.coordinates
#print axioms UniformSkoda.MongeAmpere.Adapted.analytic_lift
#print axioms UniformSkoda.MongeAmpere.Adapted.transition
#print axioms UniformSkoda.MongeAmpere.manifold

#print axioms UniformSkoda.MongeAmpere.volume_preserving_cart
#print axioms UniformSkoda.MongeAmpere.measure_independent

#print axioms UniformSkoda.Punctured.ComplexFibre.extend_regular
#print axioms UniformSkoda.Punctured.ComplexFibre.extend_lift
#print axioms UniformSkoda.Punctured.ComplexFibre.analytic_value
#print axioms UniformSkoda.Punctured.ComplexFibre.adapted_change
#print axioms UniformSkoda.Punctured.ComplexFibre.compatible_change

#print axioms UniformSkoda.MongeAmpere.measurable_inter_preimage
#print axioms UniformSkoda.MongeAmpere.chart_image_measurable
#print axioms UniformSkoda.MongeAmpere.InChart.map_eq
#print axioms UniformSkoda.MongeAmpere.InChart.ratio

#print axioms UniformSkoda.MongeAmpere.IsFS.representatives
#print axioms UniformSkoda.MongeAmpere.equation_iff_solvesIn
#print axioms UniformSkoda.Punctured.ComplexFibre.joint_charts

#print axioms UniformSkoda.Polarization.Sheaf.Embedding.commonMetric
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.compare_potentials

#print axioms UniformSkoda.MongeAmpere.two
#print axioms UniformSkoda.MongeAmpere.scalars
#print axioms UniformSkoda.MongeAmpere.modelBorel
#print axioms UniformSkoda.MongeAmpere.hessian_eq

#print axioms UniformSkoda.MongeAmpere.smoothAt_iff
#print axioms UniformSkoda.MongeAmpere.IsFS.corrected
#print axioms UniformSkoda.MongeAmpere.IsFS.levi_nonneg
#print axioms UniformSkoda.MongeAmpere.IsFS.disc_levi

#print axioms UniformSkoda.MongeAmpere.InChart.smul
#print axioms UniformSkoda.MongeAmpere.InChart.congr
#print axioms UniformSkoda.MongeAmpere.InChart.eqOn

#print axioms UniformSkoda.MongeAmpere.psh_of_levi
#print axioms UniformSkoda.MongeAmpere.circleSubmean_of_levi
#print axioms UniformSkoda.MongeAmpere.IsFS.circleSubmean
#print axioms UniformSkoda.MongeAmpere.sup_coe

#print axioms UniformSkoda.Paper.eventually_regular

#print axioms UniformSkoda.MongeAmpere.IsFS.localMetric
#print axioms UniformSkoda.MongeAmpere.Equation.cover
#print axioms UniformSkoda.MongeAmpere.Equation.solves
#print axioms UniformSkoda.MongeAmpere.equation_of_solves
#print axioms UniformSkoda.MongeAmpere.equation_iff
#print axioms UniformSkoda.MongeAmpere.unique_solution

#print axioms UniformSkoda.Embedded.eventually_regular
#print axioms UniformSkoda.ProjectiveScheme.eventually_regular
#print axioms UniformSkoda.Punctured.eventually_regular

#print axioms UniformSkoda.MongeAmpere.restrict_eq_of_measurable
#print axioms UniformSkoda.MongeAmpere.measure_eq_of_local
#print axioms UniformSkoda.MongeAmpere.DensityOn.mono
#print axioms UniformSkoda.MongeAmpere.DensityOn.unique
#print axioms UniformSkoda.MongeAmpere.glue

#print axioms UniformSkoda.GraphChart.Represents.adapted

#print axioms UniformSkoda.GraphChart.represents_chart
#print axioms UniformSkoda.GraphChart.Represents.mem_source
#print axioms UniformSkoda.GraphChart.Represents.image

#print axioms UniformSkoda.GraphChart.analyticAt_graph
#print axioms UniformSkoda.GraphChart.analyticAt_basePartial
#print axioms UniformSkoda.GraphChart.analyticAt_relative

#print axioms UniformSkoda.GraphChart.Represents.raw
#print axioms UniformSkoda.GraphChart.Represents.canonical

#print axioms UniformSkoda.MongeAmpere.projective_uniform

#print axioms UniformSkoda.Punctured.ComplexFibre.normalized_of_smooth
#print axioms UniformSkoda.Punctured.ComplexFibre.smooth_skoda

#print axioms UniformSkoda.MongeAmpere.hessian_comp
#print axioms UniformSkoda.MongeAmpere.jacobian_eq
#print axioms UniformSkoda.MongeAmpere.det_hessian_comp

#print axioms UniformSkoda.MongeAmpere.LocalKahler.smooth
#print axioms UniformSkoda.MongeAmpere.LocalKahler.agree
#print axioms UniformSkoda.MongeAmpere.LocalKahler.metric
#print axioms UniformSkoda.MongeAmpere.theorem_3_1

#print axioms UniformSkoda.MongeAmpere.extend_smooth_germ
#print axioms UniformSkoda.MongeAmpere.form_ext
#print axioms UniformSkoda.MongeAmpere.ddbar_eval
#print axioms UniformSkoda.MongeAmpere.ddbar_congr
#print axioms UniformSkoda.MongeAmpere.mddbar_congr
#print axioms UniformSkoda.MongeAmpere.chartRep_congr
#print axioms UniformSkoda.MongeAmpere.LocallyPotential.smooth
#print axioms UniformSkoda.MongeAmpere.LocallyPotential.closed
#print axioms UniformSkoda.MongeAmpere.chartRep_of_local

#print axioms UniformSkoda.MongeAmpere.at_center
#print axioms UniformSkoda.MongeAmpere.sum_at_center
#print axioms UniformSkoda.MongeAmpere.smooth_in_chart
#print axioms UniformSkoda.MongeAmpere.smooth_of_chart
#print axioms UniformSkoda.MongeAmpere.LocalMetric.perturb
#print axioms UniformSkoda.MongeAmpere.LocalMetric.hessian_eq_metric
#print axioms UniformSkoda.MongeAmpere.LocalMetric.positive
#print axioms UniformSkoda.MongeAmpere.LocalMetric.equation

#print axioms UniformSkoda.MongeAmpere.smooth_log_norm
#print axioms UniformSkoda.MongeAmpere.ddbar_log_norm
#print axioms UniformSkoda.MongeAmpere.unit_ddbar

#print axioms UniformSkoda.MongeAmpere.Compatible.weight_smooth
#print axioms UniformSkoda.MongeAmpere.Compatible.smooth
#print axioms UniformSkoda.MongeAmpere.Compatible.positive
#print axioms UniformSkoda.MongeAmpere.Compatible.agree
#print axioms UniformSkoda.MongeAmpere.Compatible.exists_form
#print axioms UniformSkoda.MongeAmpere.IsFS.unique

#print axioms UniformSkoda.MongeAmpere.PositiveIn.transfer
#print axioms UniformSkoda.MongeAmpere.EquationIn.transfer

#print axioms UniformSkoda.Punctured.theorem_1_4_absolute
#print axioms UniformSkoda.Punctured.theorem_1_4_polarized

#print axioms UniformSkoda.Paper.theorem_1_4

#print axioms UniformSkoda.MongeAmpere.LocalMetric.center
#print axioms UniformSkoda.MongeAmpere.PotentialCover.potential
#print axioms UniformSkoda.MongeAmpere.PotentialCover.volume_eq
#print axioms UniformSkoda.MongeAmpere.PotentialCover.mass
#print axioms UniformSkoda.MongeAmpere.PotentialCover.solves

#print axioms UniformSkoda.MongeAmpere.projective_normalized
#print axioms UniformSkoda.MongeAmpere.projective_skoda

#print axioms UniformSkoda.MongeAmpere.volumeAtlas_of_graphs
#print axioms UniformSkoda.MongeAmpere.VolumeAtlas.structure_on
#print axioms UniformSkoda.MongeAmpere.VolumeAtlas.realization

#print axioms UniformSkoda.Polarization.Sheaf.Embedding.compatible
#print axioms UniformSkoda.Polarization.Sheaf.Embedding.change_background

#print axioms UniformSkoda.MongeAmpere.CanonicalDensity.smul
#print axioms UniformSkoda.MongeAmpere.CanonicalDensity.metric_unit
#print axioms UniformSkoda.MongeAmpere.ricciFlat_of_canonical
#print axioms UniformSkoda.MongeAmpere.ricciFlat_of_solves

#print axioms UniformSkoda.MongeAmpere.hessian_smul
#print axioms UniformSkoda.MongeAmpere.PositiveIn.smul
#print axioms UniformSkoda.MongeAmpere.EquationIn.smul
#print axioms UniformSkoda.MongeAmpere.Equation.change_length

#print axioms UniformSkoda.Punctured.ComplexFibre.eventually_atlas

#print axioms UniformSkoda.Punctured.ComplexFibre.Normalized.in_chart
#print axioms UniformSkoda.Punctured.ComplexFibre.normalized_iff_normalizedPsh
#print axioms UniformSkoda.Punctured.ComplexFibre.normalized_iff_local

#print axioms UniformSkoda.MongeAmpere.target_eq
#print axioms UniformSkoda.MongeAmpere.volume_smooth
#print axioms UniformSkoda.MongeAmpere.volume_pos
#print axioms UniformSkoda.MongeAmpere.volume_inChart
#print axioms UniformSkoda.MongeAmpere.smooth_density
#print axioms UniformSkoda.MongeAmpere.solve_canonical

#print axioms UniformSkoda.Punctured.Estimate.bound
#print axioms UniformSkoda.Punctured.theorem_1_4_parameter
#print axioms UniformSkoda.Punctured.theorem_1_4

#print axioms UniformSkoda.MongeAmpere.Adapted.change_at
#print axioms UniformSkoda.MongeAmpere.Adapted.change_germ
#print axioms UniformSkoda.MongeAmpere.Adapted.change_injective
#print axioms UniformSkoda.MongeAmpere.Adapted.change_smooth
#print axioms UniformSkoda.MongeAmpere.Adapted.change_positive
#print axioms UniformSkoda.MongeAmpere.Adapted.change_det

#print axioms UniformSkoda.MongeAmpere.uniform

#print axioms UniformSkoda.MongeAmpere.Adapted.smooth
#print axioms UniformSkoda.MongeAmpere.Adapted.agree
#print axioms UniformSkoda.MongeAmpere.Adapted.positive

#print axioms UniformSkoda.Original.theorem_1_4_baseChange

#print axioms UniformSkoda.Original.theorem_1_4_charts

#print axioms UniformSkoda.Original.fibre_atlas
#print axioms UniformSkoda.Original.from_skoda
#print axioms UniformSkoda.Original.theorem_1_4_parameter
#print axioms UniformSkoda.Original.theorem_1_4_uniform
#print axioms UniformSkoda.Original.theorem_1_4

#print axioms UniformSkoda.Original.theorem_1_4_independent
#print axioms UniformSkoda.Original.theorem_1_4_changeMetric

#print axioms UniformSkoda.Examples.Point.potential_zero
#print axioms UniformSkoda.Examples.Cubic.calabiYau
#print axioms UniformSkoda.Examples.Cubic.uniform_solution

#print axioms UniformSkoda.Examples.Cubic.plane_metric
#print axioms UniformSkoda.Examples.Cubic.det_hessian

#print axioms UniformSkoda.Examples.Cubic.OnCubic.eventually
#print axioms UniformSkoda.Examples.Cubic.OnCubic.nonzero
#print axioms UniformSkoda.Examples.Cubic.OnCubic.dual_ne_zero
#print axioms UniformSkoda.Examples.Cubic.OnCubic.analytic_minor
#print axioms UniformSkoda.Examples.Cubic.OnCubic.analytic_dual
#print axioms UniformSkoda.Examples.Cubic.OnCubic.tangent
#print axioms UniformSkoda.Examples.Cubic.OnCubic.tangent_components
#print axioms UniformSkoda.Examples.Cubic.OnCubic.dual_deriv_zero

#print axioms UniformSkoda.Examples.Cubic.OnCubic.scaled_det
#print axioms UniformSkoda.Examples.Cubic.OnCubic.levi_dual_zero
#print axioms UniformSkoda.Examples.Cubic.OnCubic.no_unit

#print axioms UniformSkoda.Examples.Cubic.background_not_canonical
#print axioms UniformSkoda.Examples.Cubic.zero_not_solution
#print axioms UniformSkoda.Examples.Cubic.nonconstant_solution

#print axioms UniformSkoda.DiscComparison.circleSubmean_of_comparison
#print axioms UniformSkoda.DiscComparison.disc_psh_inner
#print axioms UniformSkoda.holomorphicDiscPshOn_iff_psh
#print axioms UniformSkoda.psh_comp_holomorphic
#print axioms UniformSkoda.pshAt_comp

#print axioms CalabiYau.complexMongeAmpere_assembled
#print axioms CalabiYau.mongeAmpereSolvable_of_compact
#print axioms KahlerForm.eq_add_const_of_mongeAmpere_eq

-- Exceptional divisor, root change, normalization and the marked ray
#print axioms Desingularization.SemistableReduction.RationalConeComplexes.knudsenMumfordWaterman
#print axioms UniformSkoda.Toroidal.Weight.semistable_cells
#print axioms UniformSkoda.Toroidal.Link.background
#print axioms UniformSkoda.Toroidal.Dominates.pullback
#print axioms UniformSkoda.Toroidal.Atlas.weighted
#print axioms UniformSkoda.Toroidal.Frames.fibreIso
#print axioms UniformSkoda.Toroidal.Ground.Prepared.reduced
#print axioms UniformSkoda.Toroidal.Ground.Reduced.kahler
#print axioms UniformSkoda.Toroidal.Ground.Prepared.exceptional
#print axioms UniformSkoda.Toroidal.Crossing.exceptional_order
#print axioms UniformSkoda.Toroidal.Crossing.direction
#print axioms UniformSkoda.Toroidal.Ground.Prepared.single_lift
#print axioms UniformSkoda.Toroidal.Cells.dvd
#print axioms UniformSkoda.Toroidal.Weight.saturation
#print axioms UniformSkoda.Toroidal.Cells.branch_mem
#print axioms UniformSkoda.Toroidal.Cells.branch_factor
#print axioms UniformSkoda.Toroidal.Cells.branch_ne
#print axioms UniformSkoda.Toroidal.Ground.Prepared.balanced
#print axioms UniformSkoda.Toroidal.Ground.Prepared.unit_norm
#print axioms UniformSkoda.Toroidal.Ground.Prepared.annulus
#print axioms UniformSkoda.Toroidal.Ground.Reduced.high
#print axioms UniformSkoda.Toroidal.Ground.high_at_branch
#print axioms UniformSkoda.Toroidal.Window.high_on_cover
#print axioms UniformSkoda.Toroidal.high_in_central_box
#print axioms UniformSkoda.Toroidal.Link.left_inverse
#print axioms UniformSkoda.Toroidal.Ground.Prepared.onto

-- From the central box to complete dyadic annuli and the scale sum
#print axioms UniformSkoda.Torus.meanDeficit_chord
#print axioms UniformSkoda.Comparison.centre_complement
#print axioms UniformSkoda.Integration.box_l1_from_box
#print axioms UniformSkoda.psh_uniform_l1
#print axioms UniformSkoda.Torus.average_eq
#print axioms UniformSkoda.Snc.Family.CentreBound.abs_boxes
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.high_of_lemma_2_6
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.margin_high
#print axioms UniformSkoda.Integration.inset_core
#print axioms UniformSkoda.Integration.inset_box
#print axioms UniformSkoda.Integration.point_of_average
#print axioms UniformSkoda.Model.uniform_marginScale_of_high
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.corollary_2_8_at_margin
#print axioms UniformSkoda.Model.uniform_piece_exponent_of_scales
#print axioms UniformSkoda.weighted_marginBox
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.exponent_on_piece

-- Construction of a labelled modification with a positive background
#print axioms UniformSkoda.Reduction.exists_smooth_factorization
#print axioms UniformSkoda.Reduction.exists_principal_succession
#print axioms UniformSkoda.Principal.labelled
#print axioms UniformSkoda.Principal.order_in_chart
#print axioms UniformSkoda.Principal.order_near
#print axioms UniformSkoda.Principal.finite_labels
#print axioms UniformSkoda.Blowup.of_equations
#print axioms UniformSkoda.Blowup.principalize
#print axioms UniformSkoda.Blowup.extension
#print axioms UniformSkoda.Blowup.lift_blowup
#print axioms UniformSkoda.Blowup.Lift.unit_change
#print axioms UniformSkoda.Blowup.Lift.positive
#print axioms UniformSkoda.Blowup.Lift.ample
#print axioms UniformSkoda.Blowup.centre_system
#print axioms UniformSkoda.Blowup.unit_system
#print axioms UniformSkoda.Reduction.exists_modification

-- Descent of the potential and the order estimate to the semistable model
#print axioms UniformSkoda.Descent.strict_frame
#print axioms UniformSkoda.Descent.original_disc
#print axioms UniformSkoda.Descent.initial_pullback
#print axioms UniformSkoda.Descent.Resolution.pullback
#print axioms UniformSkoda.Descent.Resolution.cover
#print axioms UniformSkoda.Descent.Cover.identity
#print axioms UniformSkoda.Descent.Cover.derivative
#print axioms UniformSkoda.Descent.Cover.volume
#print axioms UniformSkoda.Descent.Cover.sheet
#print axioms UniformSkoda.Descent.Cover.orders
#print axioms UniformSkoda.Descent.Cover.core_estimates
#print axioms UniformSkoda.Descent.Cover.image_estimates
#print axioms UniformSkoda.Model.image_estimates
#print axioms UniformSkoda.Descent.algebraic
#print axioms UniformSkoda.Descent.projective
#print axioms UniformSkoda.Descent.on_model
#print axioms UniformSkoda.Descent.Resolution.estimate
#print axioms UniformSkoda.Descent.Cover.estimate
#print axioms UniformSkoda.Descent.Cover.graph_cover
#print axioms UniformSkoda.Descent.Cover.unique
#print axioms UniformSkoda.Descent.transfer
#print axioms UniformSkoda.Descent.uniform_of_orders
#print axioms UniformSkoda.Descent.one_piece
#print axioms UniformSkoda.Descent.extend_weights
#print axioms UniformSkoda.Descent.local_class
#print axioms UniformSkoda.Descent.piece_map

-- Direct propagation and the common implication from (1) to (3)
#print axioms UniformSkoda.Paper.theorem_1_3_direct
#print axioms UniformSkoda.Original.theorem_1_3_direct
#print axioms UniformSkoda.Original.theorem_1_4_direct
#print axioms UniformSkoda.Model.allSlices_at_ultrafilter
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.centreBound_direct
#print axioms UniformSkoda.Intrinsic.theorem_1_3_parameter_direct
#print axioms UniformSkoda.Punctured.theorem_1_3_parameter_direct
#print axioms UniformSkoda.ProjectiveScheme.theorem_1_3_direct
#print axioms UniformSkoda.Embedded.theorem_1_3_direct
#print axioms UniformSkoda.Snc.lemma_2_6_direct
#print axioms UniformSkoda.Snc.corollary_2_8_direct
#print axioms UniformSkoda.theorem_1_3_direct
#print axioms UniformSkoda.box_skoda
#print axioms UniformSkoda.Model.uniform_marginScale_of_slices
#print axioms UniformSkoda.Original.bound_for_embedding
#print axioms UniformSkoda.Reduction.Modification.Uniformization.Subordinate.ramified_classUpper

-- Local estimates, graph measures and the elliptic input
#print axioms Skoda.planar_psh_exponential_of_center
#print axioms Skoda.ball_bound_of_complex_slices_div
#print axioms UniformSkoda.local_skoda
#print axioms UniformSkoda.psh_exp_of_l1_thickening
#print axioms UniformSkoda.Snc.Family.Normalized
#print axioms UniformSkoda.Paper.ProjectiveParam
#print axioms UniformSkoda.normSq_graph_transition
#print axioms UniformSkoda.Model.normalized_iff_coordinate_psh
#print axioms UniformSkoda.Snc.Family.ClassBound.local
#print axioms UniformSkoda.exists_normalizing_constant
#print axioms UniformSkoda.exponentialWeight_le_scaled
#print axioms UniformSkoda.Punctured.ComplexFibre.normalized_zero
#print axioms UniformSkoda.Punctured.theorem_1_3_absolute_parameter
#print axioms CalabiYau.interiorSchauderEstimate_all
#print axioms CalabiYau.poissonSolvable_of_compact
#print axioms CalabiYau.sobolevInequality_of_compact
#print axioms CalabiYau.poincareInequality_of_compact

-- Full annuli and the second proof of Theorem 2.9
#print axioms UniformSkoda.Original.theorem_2_9_direct
#print axioms UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.full_boxes_of_lemma_2_6
#print axioms UniformSkoda.Integration.full_box_subset

-- Finite root change and integral closure
#print axioms UniformSkoda.Toroidal.Weight.cyclic
#print axioms UniformSkoda.Toroidal.Weight.generated
#print axioms UniformSkoda.Toroidal.Weight.aeval_small
#print axioms UniformSkoda.Toroidal.Weight.exp_unique
#print axioms UniformSkoda.Toroidal.Weight.relation
#print axioms UniformSkoda.Toroidal.Weight.group_completion
#print axioms UniformSkoda.Toroidal.Weight.finite_normalization
#print axioms UniformSkoda.Toroidal.Weight.same_field
#print axioms UniformSkoda.Toroidal.Weight.finite_ring
#print axioms UniformSkoda.Toroidal.Weight.normal
#print axioms UniformSkoda.Toroidal.normal_of_retraction
#print axioms UniformSkoda.Toroidal.Weight.integral_closure
#print axioms UniformSkoda.Toroidal.Weight.normalization
#print axioms UniformSkoda.Toroidal.Weight.point_above
#print axioms UniformSkoda.Toroidal.Weight.finite_closure
#print axioms UniformSkoda.Toroidal.Weight.quotient_integral
#print axioms UniformSkoda.Toroidal.Weight.branchSection_mul
#print axioms UniformSkoda.Toroidal.Weight.branchSection_pow
#print axioms UniformSkoda.Toroidal.Weight.cyclic_normalization
#print axioms UniformSkoda.Toroidal.Weight.rank
#print axioms UniformSkoda.Toroidal.Weight.clear_others

-- The normalized open stratum and the boundary quotient
#print axioms UniformSkoda.Toroidal.extend_finite
#print axioms UniformSkoda.Toroidal.Cells.isomorphism_over_stratum
#print axioms UniformSkoda.Toroidal.Cells.clear_polynomial
#print axioms UniformSkoda.Toroidal.Cells.regular_along_axis
#print axioms UniformSkoda.Toroidal.lift_on_open
#print axioms UniformSkoda.Toroidal.Cells.unique_lift
#print axioms UniformSkoda.Toroidal.Cells.eval_chartMap
#print axioms UniformSkoda.Toroidal.Cells.single_zero
#print axioms UniformSkoda.Toroidal.Cells.over_axis
#print axioms UniformSkoda.Toroidal.Cells.branch_character
#print axioms UniformSkoda.Toroidal.Cells.branch_value
#print axioms UniformSkoda.Toroidal.Cells.branch_power
#print axioms UniformSkoda.Toroidal.Cells.normalized_regular
#print axioms UniformSkoda.Toroidal.Window.high_depth_zero
#print axioms UniformSkoda.Toroidal.Window.high_by_modification
#print axioms UniformSkoda.Toroidal.Cells.chartMap_injective
#print axioms UniformSkoda.Toroidal.Cells.axis_ray
#print axioms UniformSkoda.Toroidal.Ground.Prepared.divide
