module

import Lean
import Lake.Check.Util

/-!
# Inspect dependencies of the checked proof terms

Run with `lake env lean --run scripts/ProofCheck.lean` after building Solution.
Load the private declarations as well, so the scan follows theorem bodies.
The utility is external to Challenge, Solution, and the proofs.
-/

open Lean

namespace ProofCheck

private def localModule (m : Name) : Bool :=
  [`UniformSkoda, `OAI, `PshLines, `Hironaka, `Desingularization, `StacksCore, `StacksFrontier,
   `Solution, `CalabiYau, `Comparator].any (·.isPrefixOf m)


/-- Cache only the direct edges in the immutable environment. A new set
of visited declarations is constructed for each audit. -/
private abbrev Cache := IO.Ref (Std.HashMap Name (List Name))

private structure Edges where
  full : Cache
  bodies : Cache

/-- Read the implementation alone. Skip domains of binders, let types,
unused let values and forall expressions. Keep application arguments,
including any implicit arguments supplied by the elaborator. -/
private def valueEdges (info : ConstantInfo) : Array Name := Id.run do
  let some value := info.value? (allowOpaque := true) | return #[]
  let mut seen : Std.HashSet Expr := {}
  let mut names : Std.HashSet Name := {}
  let mut todo := [value]
  while let e :: rest := todo do
    todo := rest
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .const nm _ => names := names.insert nm
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => todo := b :: todo
    | .letE _ _ v b _ =>
      if b.hasLooseBVar 0 then todo := v :: todo
      todo := b :: todo
    | .app f a => todo := f :: a :: todo
    | _ => pure ()
  return names.toArray

/-- In addition to the global closure, require a path that stays in
local implementations. This test never reads a declaration's type. -/
private def bodyClosure (edges : Edges) (env : Environment) (root : Name) :
    IO (Std.HashSet Name) := do
  let mut graph ← edges.bodies.swap {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some children := graph[n]? then
      todo := children ++ todo
      continue
    let some c := env.find? n | throw <| IO.userError s!"Missing body {n}"
    let children := (valueEdges c).toList.filter fun d =>
      match env.getModuleIdxFor? d with
      | some i => localModule env.header.moduleNames[i.toNat]!
      | none => false
    graph := graph.insert n children
    todo := children ++ todo
  edges.bodies.set graph
  return seen


private def closure (edges : Edges) (env : Environment) (roots : List Name) :
    IO (Std.HashSet Name) := do
  let mut graph ← edges.full.swap {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some children := graph[n]? then
      todo := children ++ todo
      continue
    let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if let .axiomInfo _ := c then
      unless [`propext, `Quot.sound, `Classical.choice].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    let (_, children) := (Lake.Check.runForUsedConsts (m := StateM (List Name)) c
      fun d => modify (d :: ·)).run []
    graph := graph.insert n children
    todo := children ++ todo
  edges.full.set graph
  return seen

/-- Check a dependency claim without depending on which files import one another.
Use the complete closure, including constants outside the local project. -/
private def check (edges : Edges) (env : Environment) (n : Name) (needed forbidden : List Name) :
    IO Unit := do
  if needed.contains n then throw <| IO.userError s!"Reflexive dependency for {n}"
  let names ← closure edges env [n]
  let missing := needed.filter fun d => !names.contains d
  unless missing.isEmpty do throw <| IO.userError s!"{n} does not use {missing}"
  let bodies ← bodyClosure edges env n
  let absent := needed.filter fun d => !bodies.contains d
  unless absent.isEmpty do throw <| IO.userError s!"No local body path from {n} to {absent}"
  for d in forbidden do
    unless (env.find? d).isSome do throw <| IO.userError s!"Unknown exclusion {d}"
    if names.contains d then throw <| IO.userError s!"{n} uses {d}"
  let record := Json.compress <| Json.mkObj [("name", toJson n.toString),
    ("count", toJson names.size), ("body_local_count", toJson bodies.size),
    ("required", toJson (needed.eraseDups.map Name.toString)),
    ("excluded", toJson (forbidden.eraseDups.map Name.toString))]
  IO.println s!"checked {record}"
  (← IO.getStdout).flush

/-- Compare the elaborated statements including implicit inputs. This
test does not unfold any definitions or compare proof bodies. -/
private def sameStatement (env : Environment) (a b : Name) : IO Unit := do
  let some x := env.find? a | throw <| IO.userError s!"Missing theorem {a}"
  let some y := env.find? b | throw <| IO.userError s!"Missing theorem {b}"
  unless x.isTheorem && y.isTheorem && x.levelParams == y.levelParams && x.type == y.type do
    throw <| IO.userError s!"Different statements {a} and {b}"
  IO.println s!"Identical types for {a} and {b}"

def verify (env : Environment) : IO Unit := do
  sameStatement env `UniformSkoda.Original.theorem_2_9 `UniformSkoda.Original.theorem_2_9_direct
  sameStatement env `UniformSkoda.Paper.theorem_1_3 `UniformSkoda.Paper.theorem_1_3_direct
  sameStatement env `UniformSkoda.Original.theorem_1_3 `UniformSkoda.Original.theorem_1_3_direct
  sameStatement env `UniformSkoda.Original.theorem_1_4 `UniformSkoda.Original.theorem_1_4_direct
  let edges : Edges := ⟨← IO.mkRef {}, ← IO.mkRef {}⟩
  let mut roots : List Name := []
  let mut files := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Challenge then throw <| IO.userError "Solution imports Challenge"
    if localModule m then
      files := files + 1
      roots := data.constNames.toList ++ roots
  if files == 0 || roots.isEmpty then throw <| IO.userError "No project declarations"
  let names ← closure edges env roots
  IO.println s!"{files} files, {roots.length} roots, {names.size} reachable declarations"
  for n in [`propext, `Classical.choice, `Quot.sound] do
    unless names.contains n do throw <| IO.userError s!"Missing expected axiom {n}"
  -- The short chord is specific to direct propagation. The elementary
  -- chord inequality is also used to find an initial stratum in §2.3.
  let strip := [`UniformSkoda.Model.uniform_slice_point, `UniformSkoda.Model.allSlices_at_ultrafilter,
    `UniformSkoda.TubePsh.all_slices_of_collar]
  -- Proposition 2.7 is on a Euclidean ball. The two family results use
  -- its generalization to compact sets with arbitrary Haar measure.
  let slicing := [`Skoda.planar_psh_exponential_of_center,
    `Skoda.ball_bound_of_complex_slices_div]
  let localBounds := [`UniformSkoda.local_skoda, `UniformSkoda.psh_exp_of_l1_thickening] ++ slicing
  check edges env `Skoda.classicalLocalSkoda slicing []
  check edges env `UniformSkoda.Snc.proposition_2_4_by_parts
    [`UniformSkoda.Snc.lemma_2_1, `UniformSkoda.Snc.Family.AmbientMetric.pairing_nonneg]
    (`Skoda.classicalLocalSkoda :: localBounds ++ strip)
  let average := [`UniformSkoda.Torus.meanDeficit_chord, `UniformSkoda.Comparison.centre_complement,
    `UniformSkoda.Torus.integral_box, `UniformSkoda.Torus.meanDeficit_le_centre_box,
    `UniformSkoda.Chart.meanDeficit_of_centre_l1]
  let kmw := `Desingularization.SemistableReduction.RationalConeComplexes.knudsenMumfordWaterman
  let modification := [kmw, `UniformSkoda.Toroidal.Weight.semistable_cells,
    `UniformSkoda.Toroidal.Link.background, `UniformSkoda.Toroidal.Dominates.pullback,
    `UniformSkoda.Toroidal.Atlas.weighted, `UniformSkoda.Toroidal.Frames.fibreIso,
    `UniformSkoda.Toroidal.Ground.Prepared.reduced, `UniformSkoda.Toroidal.Ground.Reduced.kahler]
  let finiteCover := [`UniformSkoda.Toroidal.Weight.cyclic, `UniformSkoda.Toroidal.Weight.generated,
    `UniformSkoda.Toroidal.Weight.aeval_small, `UniformSkoda.Toroidal.Weight.exp_unique,
    `UniformSkoda.Toroidal.Weight.relation]
  let normalization := [`UniformSkoda.Toroidal.Weight.group_completion,
    `UniformSkoda.Toroidal.Weight.finite_normalization, `UniformSkoda.Toroidal.Weight.same_field,
    `UniformSkoda.Toroidal.Weight.finite_ring, `UniformSkoda.Toroidal.Weight.normal,
    `UniformSkoda.Toroidal.normal_of_retraction, `UniformSkoda.Toroidal.Weight.integral_closure,
    `UniformSkoda.Toroidal.Weight.normalization]
  let stratum := [`UniformSkoda.Toroidal.Weight.point_above, `UniformSkoda.Toroidal.Weight.finite_closure,
    `UniformSkoda.Toroidal.extend_finite, `UniformSkoda.Toroidal.Cells.isomorphism_over_stratum,
    `UniformSkoda.Toroidal.Cells.clear_polynomial, `UniformSkoda.Toroidal.Cells.regular_along_axis,
    `UniformSkoda.Toroidal.lift_on_open, `UniformSkoda.Toroidal.Cells.unique_lift,
    `UniformSkoda.Toroidal.Cells.eval_chartMap, `UniformSkoda.Toroidal.Cells.single_zero,
    `UniformSkoda.Toroidal.Cells.over_axis]
  let branch := [`UniformSkoda.Toroidal.Weight.quotient_integral,
    `UniformSkoda.Toroidal.Weight.branchSection_mul, `UniformSkoda.Toroidal.Weight.branchSection_pow,
    `UniformSkoda.Toroidal.Cells.branch_character, `UniformSkoda.Toroidal.Cells.branch_value,
    `UniformSkoda.Toroidal.Cells.branch_power, `UniformSkoda.Toroidal.Cells.normalized_regular]
  let auxiliary := modification ++ finiteCover ++ normalization ++ stratum ++ branch ++
    [`UniformSkoda.Toroidal.Ground.Prepared.exceptional,
    `UniformSkoda.Toroidal.Crossing.exceptional_order, `UniformSkoda.Toroidal.Crossing.direction,
    `UniformSkoda.Toroidal.Ground.Prepared.single_lift, `UniformSkoda.Toroidal.Cells.dvd,
    `UniformSkoda.Toroidal.Weight.saturation, `UniformSkoda.Toroidal.Cells.branch_mem,
    `UniformSkoda.Toroidal.Cells.branch_factor, `UniformSkoda.Toroidal.Cells.branch_ne,
    `UniformSkoda.Toroidal.Ground.Prepared.balanced, `UniformSkoda.Toroidal.Ground.Prepared.unit_norm,
    `UniformSkoda.Toroidal.Ground.Prepared.annulus, `UniformSkoda.Toroidal.Ground.Reduced.high,
    `UniformSkoda.Toroidal.Ground.high_at_branch, `UniformSkoda.Toroidal.Window.high_on_cover,
    `UniformSkoda.Snc.proposition_2_4_all_radii, `UniformSkoda.Snc.lemma_2_1,
    `UniformSkoda.Toroidal.Window.high_depth_zero, `UniformSkoda.Toroidal.Window.high_by_modification,
    `UniformSkoda.Toroidal.high_in_central_box]
  let direct := [`UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.centreBound_direct,
    `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.uniform_slice_point] ++ strip
  let centre := average ++ auxiliary ++ [`UniformSkoda.Integration.box_l1_from_box, `UniformSkoda.psh_uniform_l1,
    `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.centreBound,
    `UniformSkoda.Snc.Family.AmbientMetric.pairing_nonneg]
  let noSkoda := `Skoda.classicalLocalSkoda :: localBounds ++ strip
  let noIntegral := `UniformSkoda.Snc.lemma_2_1 :: `UniformSkoda.Snc.proposition_2_4_all_radii :: noSkoda
  check edges env `UniformSkoda.Toroidal.Weight.cyclic_normalization
    ([`UniformSkoda.Toroidal.Weight.rank,`UniformSkoda.Toroidal.Weight.finite_closure] ++ finiteCover ++ normalization)
    (kmw :: noIntegral)
  check edges env `UniformSkoda.Toroidal.Cells.isomorphism_over_stratum
    [`UniformSkoda.Toroidal.Cells.clear_polynomial,`UniformSkoda.Toroidal.Cells.regular_along_axis,
      `UniformSkoda.Toroidal.Weight.clear_others,`UniformSkoda.Toroidal.Cells.chartMap_injective]
    (kmw :: noIntegral)
  check edges env `UniformSkoda.Toroidal.Ground.Prepared.single_lift
    (finiteCover ++ normalization ++ stratum ++ [`UniformSkoda.Toroidal.Cells.axis_ray])
    (kmw :: noIntegral)
  check edges env `UniformSkoda.Toroidal.Ground.Prepared.divide (normalization ++ branch) noIntegral
  check edges env `UniformSkoda.Toroidal.Window.high_depth_zero
    [`UniformSkoda.Snc.proposition_2_4_all_radii, `UniformSkoda.Snc.lemma_2_1]
    (kmw :: `UniformSkoda.Toroidal.Ground.Prepared.exceptional :: direct ++ noSkoda)
  check edges env `UniformSkoda.Toroidal.high_in_central_box
    (auxiliary.erase `UniformSkoda.Toroidal.high_in_central_box)
    (`UniformSkoda.Integration.box_l1_from_box :: direct ++ noSkoda)
  check edges env `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.centreBound_direct
    [`UniformSkoda.Integration.box_l1_at, `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.uniform_slice_point]
    [kmw, `UniformSkoda.Toroidal.high_in_central_box, `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.centreBound]
  check edges env `UniformSkoda.Snc.Family.CentreBound.meanDeficit average
    (`UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.uniform_slice_point :: noSkoda)
  check edges env `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.uniform_torus_average
    (`UniformSkoda.Torus.average_eq :: centre) (direct ++ noSkoda)
  check edges env `UniformSkoda.Snc.lemma_2_6_by_parts (`UniformSkoda.Torus.boxDeficit_le_of_mean :: centre)
    (`UniformSkoda.Snc.lemma_2_6_direct :: direct ++ noSkoda)
  check edges env `UniformSkoda.Snc.theorem_2_9_strata_by_parts
    [`UniformSkoda.Snc.lemma_2_1, `UniformSkoda.Snc.Family.AmbientMetric.pairing_nonneg,
      `UniformSkoda.Snc.theorem_2_9_cover_of_slices] strip
  check edges env `UniformSkoda.Snc.theorem_2_9_strata
    [`UniformSkoda.Snc.theorem_2_9_cover, `UniformSkoda.Model.uniform_slice_point]
    [`UniformSkoda.Snc.lemma_2_1]
  check edges env `UniformSkoda.Snc.mass_bound_on_fibres
    [`UniformSkoda.Snc.mass_bound_of_strata]
    (`Skoda.classicalLocalSkoda :: `UniformSkoda.Snc.Family.Normalized :: localBounds ++ strip)
  check edges env `UniformSkoda.Examples.Conic.node_poles_by_parts
    [`UniformSkoda.Examples.Conic.kahler, `UniformSkoda.Snc.lemma_2_1,
      `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.step,
      `UniformSkoda.Snc.proposition_2_4_all_radii, `UniformSkoda.Snc.theorem_2_9_cover_by_parts]
    [`UniformSkoda.Examples.Conic.node_probability_estimate, `UniformSkoda.Snc.theorem_2_9_cover]
  check edges env `UniformSkoda.Punctured.ComplexFibre.CalabiYau.baseChange
    [`UniformSkoda.Punctured.ComplexFibre.rawVolumeIn_unique]
    [`UniformSkoda.Paper.ProjectiveParam, `UniformSkoda.Punctured.ComplexFibre.rawVolume_iff_volume]
  let scale := [`UniformSkoda.Snc.lemma_2_6_by_parts, `UniformSkoda.Snc.Family.CentreBound.abs_boxes,
    `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.high_of_lemma_2_6,
    `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.margin_high,
    `UniformSkoda.Integration.inset_core, `UniformSkoda.Integration.inset_box, `UniformSkoda.Integration.point_of_average,
    `UniformSkoda.Model.uniform_marginScale_of_high,
    `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.corollary_2_8_at_margin]
  let sumScales := [`UniformSkoda.Model.uniform_piece_exponent_of_scales, `UniformSkoda.weighted_marginBox,
    `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.exponent_on_piece] ++ scale
  check edges env `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.corollary_2_8_at_margin
    (scale.erase `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.corollary_2_8_at_margin ++
      localBounds) (`UniformSkoda.Chart.slicePoint_of_meanDeficit :: direct)
  check edges env `UniformSkoda.Snc.corollary_2_8_by_parts
    ([`UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.full_boxes_of_lemma_2_6,
      `UniformSkoda.Integration.full_box_subset] ++ scale ++ localBounds)
    (`UniformSkoda.Chart.slicePoint_of_meanDeficit :: direct)
  let constructed := [`UniformSkoda.Reduction.exists_smooth_factorization,
    `UniformSkoda.Reduction.exists_principal_succession, `UniformSkoda.Principal.labelled,
    `UniformSkoda.Principal.order_in_chart, `UniformSkoda.Principal.order_near, `UniformSkoda.Principal.finite_labels,
    `UniformSkoda.Blowup.of_equations, `UniformSkoda.Blowup.principalize, `UniformSkoda.Blowup.extension,
    `UniformSkoda.Blowup.lift_blowup, `UniformSkoda.Blowup.Lift.unit_change, `UniformSkoda.Blowup.Lift.positive,
    `UniformSkoda.Blowup.Lift.ample, `UniformSkoda.Blowup.centre_system, `UniformSkoda.Blowup.unit_system,
    `UniformSkoda.Descent.strict_frame, `UniformSkoda.Descent.original_disc, `UniformSkoda.Descent.initial_pullback,
    `UniformSkoda.Descent.Resolution.pullback, `UniformSkoda.Descent.Resolution.cover,
    `UniformSkoda.Toroidal.Link.left_inverse, `UniformSkoda.Toroidal.Ground.Prepared.onto]
  let density := [`UniformSkoda.Descent.Cover.identity, `UniformSkoda.Descent.Cover.derivative,
    `UniformSkoda.Descent.Cover.volume, `UniformSkoda.Descent.Cover.sheet, `UniformSkoda.Descent.Cover.orders,
    `UniformSkoda.Descent.Cover.core_estimates, `UniformSkoda.Descent.Cover.image_estimates,
    `UniformSkoda.Model.image_estimates]
  let descent := [`UniformSkoda.Descent.algebraic, `UniformSkoda.Descent.projective, `UniformSkoda.Descent.on_model,
    `UniformSkoda.Descent.Resolution.estimate, `UniformSkoda.Descent.Cover.estimate,
    `UniformSkoda.Descent.Cover.graph_cover, `UniformSkoda.Descent.Cover.unique,
    `UniformSkoda.Model.classUpper_liftMeasure, `UniformSkoda.Model.map_liftMeasure,
    `UniformSkoda.Descent.transfer, `UniformSkoda.Descent.uniform_of_orders, `UniformSkoda.Descent.one_piece,
    `UniformSkoda.Descent.extend_weights, `UniformSkoda.Descent.local_class, `UniformSkoda.Descent.piece_map,
    `UniformSkoda.Original.theorem_2_9]
  let alternate := [`UniformSkoda.Original.theorem_2_9_direct, `UniformSkoda.Original.theorem_1_3_direct, `UniformSkoda.Original.theorem_1_4_direct,
    `UniformSkoda.Intrinsic.theorem_1_3_parameter_direct, `UniformSkoda.Punctured.theorem_1_3_parameter_direct,
    `UniformSkoda.ProjectiveScheme.theorem_1_3_direct, `UniformSkoda.Embedded.theorem_1_3_direct,
    `UniformSkoda.Snc.lemma_2_6_direct, `UniformSkoda.Snc.corollary_2_8_direct]
  let bypass := alternate ++ [`UniformSkoda.estimate_via_classUpper, `UniformSkoda.Reduction.Modification.estimate,
    `UniformSkoda.Reduction.Modification.estimate_of_classUpper, `UniformSkoda.Model.uniformSkoda_of_orders,
    `UniformSkoda.Model.HasSkodaEstimate.transport_pullback, `UniformSkoda.Paper.theorem_1_3_direct,
    `UniformSkoda.theorem_1_3_direct, `UniformSkoda.box_skoda, `UniformSkoda.Chart.slicePoint_of_meanDeficit,
    `UniformSkoda.Model.uniform_marginScale_of_slices] ++ direct
  let noByParts := [kmw, `UniformSkoda.Toroidal.Weight.cyclic,
    `UniformSkoda.Toroidal.Weight.normalization, `UniformSkoda.Toroidal.Cells.isomorphism_over_stratum, `UniformSkoda.Toroidal.high_in_central_box, `UniformSkoda.Snc.lemma_2_1,
    `UniformSkoda.Snc.Family.AmbientMetric.HasPotentials.centreBound, `UniformSkoda.Original.theorem_2_9,
    `UniformSkoda.Descent.algebraic, `UniformSkoda.Blowup.lift_blowup, `UniformSkoda.Snc.lemma_2_6_by_parts,
    `UniformSkoda.Paper.theorem_1_3, `UniformSkoda.Original.theorem_1_3, `UniformSkoda.Original.theorem_1_4]
  check edges env `UniformSkoda.Descent.Cover.image_estimates
    (density.erase `UniformSkoda.Descent.Cover.image_estimates)
    (noSkoda ++ [`UniformSkoda.Original.theorem_2_9])
  check edges env `UniformSkoda.Descent.algebraic
    (constructed ++ density ++ descent.erase `UniformSkoda.Descent.algebraic ++ sumScales ++ centre) bypass
  check edges env `UniformSkoda.theorem_1_3 descent bypass
  check edges env `UniformSkoda.Paper.theorem_1_3 (descent ++ centre) bypass
  check edges env `UniformSkoda.theorem_1_3_direct
    (`UniformSkoda.Reduction.Modification.estimate :: strip)
    (`UniformSkoda.Reduction.Modification.estimate_of_classUpper :: noByParts)
  let propagated := [`UniformSkoda.Reduction.Modification.estimate_of_classUpper,
    `UniformSkoda.Model.uniformSkoda_of_orders, `UniformSkoda.Model.HasSkodaEstimate.transport_pullback,
    `UniformSkoda.Reduction.Modification.Uniformization.Subordinate.lift_classUpper,
    `UniformSkoda.box_skoda] ++ strip
  check edges env `UniformSkoda.Snc.lemma_2_6_direct
    (`UniformSkoda.Model.uniform_dyadic_average :: strip) noByParts
  check edges env `UniformSkoda.Snc.corollary_2_8_direct
    (`UniformSkoda.Model.uniform_dyadic_average :: localBounds ++ strip) noByParts
  check edges env `UniformSkoda.Intrinsic.theorem_2_9
    (`UniformSkoda.Snc.theorem_2_9_strata :: localBounds ++ strip) noByParts
  check edges env `UniformSkoda.Original.theorem_2_9_direct
    (`UniformSkoda.Intrinsic.theorem_2_9 :: `UniformSkoda.Snc.theorem_2_9_strata :: strip) noByParts
  check edges env `UniformSkoda.Paper.theorem_1_3_direct propagated noByParts
  let directScheme := [`UniformSkoda.Intrinsic.theorem_1_3_parameter_direct,
    `UniformSkoda.Punctured.theorem_1_3_parameter_direct, `UniformSkoda.ProjectiveScheme.theorem_1_3_direct,
    `UniformSkoda.Embedded.theorem_1_3_direct, `UniformSkoda.Paper.theorem_1_3_direct,
    `UniformSkoda.Intrinsic.parameter_and_embeddings, `UniformSkoda.Original.equationTwo_iff,
    `UniformSkoda.Connected.connectedFibre_iff_pullback, `UniformSkoda.Original.canonical_trivial_iff] ++
    propagated ++ localBounds
  check edges env `UniformSkoda.Original.theorem_1_3_direct directScheme noByParts
  check edges env `UniformSkoda.Original.theorem_1_4_direct
    ([`UniformSkoda.Original.theorem_1_3_direct, `UniformSkoda.Original.bound_for_embedding,
      `UniformSkoda.Original.from_skoda, `UniformSkoda.Original.theorem_3_1] ++ directScheme) noByParts
  check edges env `UniformSkoda.Reduction.Modification.Uniformization.Subordinate.lift_classUpper
    [`UniformSkoda.Reduction.Modification.Uniformization.Subordinate.ramified_classUpper,
      `UniformSkoda.Model.classUpper_liftMeasure, `UniformSkoda.Model.eq_liftMeasure_iff,
      `UniformSkoda.Model.liftMeasure_mass] (`Skoda.classicalLocalSkoda :: localBounds ++ strip)
  check edges env `UniformSkoda.Intrinsic.theorem_1_3
    [`UniformSkoda.Polarization.Bundle.Ample.eventually_embedding,
      `UniformSkoda.Punctured.ComplexFibre.rawVolume_iff_volume,
      `UniformSkoda.Blowup.of_equations, `UniformSkoda.Descent.algebraic, `UniformSkoda.Original.theorem_2_9,
      `UniformSkoda.Model.classUpper_liftMeasure]
    (`UniformSkoda.Examples.Line.estimate_dirac :: bypass)
  check edges env `UniformSkoda.Connected.connectedFibre_iff_pullback
    [`UniformSkoda.Connected.Selection.all_of_mem, `UniformSkoda.Connected.primitive_projection,
      `UniformSkoda.Connected.affine, `UniformSkoda.Connected.dense_project_of_domain]
    [`UniformSkoda.Snc.theorem_2_9_cover, `UniformSkoda.Intrinsic.theorem_1_3]
  check edges env `UniformSkoda.Intrinsic.theorem_1_3_projective
    [`AlgebraicGeometry.isProper_of_isProjectiveMorphism,
      `UniformSkoda.Connected.connectedFibre_iff_pullback, `UniformSkoda.Intrinsic.theorem_1_3]
    [`UniformSkoda.Examples.Cubic.poles]
  let examples := [`UniformSkoda.Examples.Cubic.poles, `UniformSkoda.Examples.Conic.node_poles_by_parts,
    `UniformSkoda.Examples.Line.estimate_dirac, `UniformSkoda.Examples.Point.estimate]
  let change := [`UniformSkoda.Snc.Family.Polydisc.independentWeight_le,
    `UniformSkoda.Snc.Family.Polydisc.polarDensity_graphTransition_eq,
    `UniformSkoda.normSq_graph_transition, `UniformSkoda.Snc.Family.Polydisc.chartMeasure_le,
    `UniformSkoda.Snc.Family.Polydisc.classMeasure_eq_restrict]
  let noPotential := `UniformSkoda.Snc.lemma_2_1 :: `UniformSkoda.Snc.Family.Normalized :: noSkoda ++ examples
  check edges env `UniformSkoda.Snc.Family.classBound_iff_of_cover change noPotential
  check edges env `UniformSkoda.Snc.Family.exists_reference_probability
    (change ++ [`UniformSkoda.Snc.Family.classMajorant_mass,
      `UniformSkoda.Snc.Family.Polydisc.chartMeasure_pos, `UniformSkoda.Snc.Family.exists_chartMeasure_lower,
      `UniformSkoda.Snc.Family.localClassBound_iff_le_probability,
      `UniformSkoda.Snc.Family.isGreatest_classMajorant, `UniformSkoda.Snc.mass_bound_on_fibres]) noPotential
  check edges env `UniformSkoda.Original.theorem_2_9_local
    (localBounds ++ centre ++ sumScales ++ [`UniformSkoda.Snc.Family.KahlerPotentials.hasPotentials,
      `UniformSkoda.Snc.Family.KahlerPotentials.eventually_fibreNormalized_zero,
      `UniformSkoda.Snc.lemma_2_1, `UniformSkoda.Snc.Family.AmbientMetric.pairing_nonneg,
      `UniformSkoda.Snc.mass_bound_on_fibres])
    (direct ++ examples)
  let localPsh := [`UniformSkoda.Snc.Family.KahlerPotentials.pshOn_frameChange,
    `UniformSkoda.Snc.Family.LocalPsh.pshOn_disc, `UniformSkoda.Snc.Family.LocalPsh.upperSemicontinuousOn,
    `UniformSkoda.psh_comp_holomorphic, `UniformSkoda.Model.normalized_iff_coordinate_psh]
  check edges env `UniformSkoda.Snc.Family.KahlerPotentials.eventually_fibreNormalized_iff_localPsh
    localPsh (noSkoda ++ examples)
  check edges env `UniformSkoda.Original.theorem_2_9_reference
    (localPsh ++ [`UniformSkoda.Original.theorem_2_9_local, `UniformSkoda.Snc.Family.exists_reference_probability])
    (strip ++ examples)
  check edges env `UniformSkoda.Original.theorem_2_9_uniform
    (change ++ [`UniformSkoda.Original.theorem_2_9_local, `UniformSkoda.Snc.Family.ClassBound.local,
      `UniformSkoda.Snc.Family.isGreatest_classMajorant, `UniformSkoda.Snc.Family.ClassAt.le_smul_majorant])
    (strip ++ examples)
  check edges env `UniformSkoda.Original.theorem_2_9
    (centre ++ sumScales ++ [`UniformSkoda.Original.theorem_2_9_uniform, `UniformSkoda.Snc.Family.classBound_iff_eventually])
    (bypass ++ examples)
  check edges env `UniformSkoda.Original.canonical_trivial_iff
    [`UniformSkoda.Canonical.smooth_complexBase, `UniformSkoda.Canonical.trivializationEquiv,
      `UniformSkoda.Canonical.bijective_smul, `UniformSkoda.Canonical.formsEquiv_res,
      `Stacks.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections,
      `Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso_inv_ιMulti] examples
  let geometry := localBounds ++ [`UniformSkoda.isProper_of_isProjective,
    `Stacks.AmpleTheory.exists_affineOpen_trivialization,
    `Stacks.AmpleTheory.isAmple_iff_forall_affine_nonvanishingOpen,
    `UniformSkoda.Polarization.Sheaf.sectionEquiv, `UniformSkoda.Polarization.Sheaf.power_transition,
    `UniformSkoda.Polarization.Sheaf.eventually_embedding,
    `UniformSkoda.Connected.affine, `UniformSkoda.Original.canonical_trivial_iff,
    `UniformSkoda.Paper.theorem_1_3, `UniformSkoda.Descent.algebraic, `UniformSkoda.Original.theorem_2_9,
    `UniformSkoda.Snc.lemma_2_1, `UniformSkoda.Toroidal.high_in_central_box, `UniformSkoda.Snc.lemma_2_6_by_parts]
  let graphPos := [`UniformSkoda.Punctured.ComplexFibre.RawVolume.graph_cover,
    `UniformSkoda.Punctured.ComplexFibre.VolumeGraph.measure_pos,
    `UniformSkoda.Punctured.OverChart.regular_coefficient]
  check edges env `UniformSkoda.Original.EquationTwo.isOpenPosMeasure graphPos
    (noSkoda ++ examples ++ [`UniformSkoda.Reduction.exists_modification,
      `UniformSkoda.Original.canonical_trivial_iff])
  let relPot := [`UniformSkoda.Punctured.sectionValue_clear, `UniformSkoda.Punctured.SchemePoint.value_sectionValue,
    `UniformSkoda.Punctured.ComplexFibre.section_pole_bound,
    `UniformSkoda.Polarization.Sheaf.Embedding.value_relative,
    `UniformSkoda.Polarization.Sheaf.Embedding.log_relative_bound,
    `UniformSkoda.Polarization.Sheaf.Embedding.relativePotential_eq]
  let changeMetric := [`UniformSkoda.Punctured.ComplexFibre.compactSpace_of_immersion,
    `UniformSkoda.Punctured.ComplexFibre.Normalized.pshOn_lift,
    `UniformSkoda.Polarization.Sheaf.Embedding.harmonic_relative,
    `UniformSkoda.Polarization.Sheaf.Embedding.continuous_relativePotential,
    `UniformSkoda.exists_normalizing_constant, `UniformSkoda.exponentialWeight_le_scaled]
  check edges env `UniformSkoda.Polarization.Sheaf.Embedding.scaled_relativePotential_bound relPot
    (noSkoda ++ examples)
  check edges env `UniformSkoda.Polarization.Sheaf.Embedding.changeMetric_integral changeMetric
    (noSkoda ++ examples)
  check edges env `UniformSkoda.Original.theorem_1_3_parameter
    [`UniformSkoda.Intrinsic.theorem_1_3_parameter, `UniformSkoda.Connected.connectedFibre_iff_pullback,
      `UniformSkoda.Original.canonical_trivial_iff, `UniformSkoda.Original.EquationTwo.unique,
      `UniformSkoda.Original.EquationTwo.eq_probability, `UniformSkoda.Punctured.ComplexFibre.normalized_zero]
    examples
  check edges env `UniformSkoda.Original.theorem_1_3_uniform
    ([`UniformSkoda.Intrinsic.theorem_1_3_parameter, `UniformSkoda.Original.theorem_1_3_parameter,
      `UniformSkoda.Original.EquationTwo.unique, `UniformSkoda.Original.EquationTwo.eq_probability,
      `UniformSkoda.Punctured.ComplexFibre.normalized_zero, `UniformSkoda.Original.equationTwo_iff,
      `UniformSkoda.Original.EquationTwo.isOpenPosMeasure,
      `UniformSkoda.Polarization.Sheaf.Embedding.changeMetric_integral,
      `UniformSkoda.Polarization.Sheaf.Embedding.scaled_relativePotential_bound] ++
      geometry ++ graphPos ++ relPot ++ changeMetric) examples
  check edges env `UniformSkoda.Original.theorem_1_3
    (`UniformSkoda.Original.theorem_1_3_uniform :: geometry ++ constructed ++ density ++ descent ++ sumScales ++ centre)
    (bypass ++ examples)
  check edges env `UniformSkoda.Original.theorem_1_3_baseChange
    (`UniformSkoda.Punctured.ComplexFibre.CalabiYau.baseChange :: geometry) examples
  check edges env `UniformSkoda.Examples.Cubic.poles
    [`UniformSkoda.Examples.Cubic.smooth, `UniformSkoda.Examples.Cubic.rank,
      `UniformSkoda.Examples.Cubic.connected, `UniformSkoda.Examples.Cubic.volumeForm,
      `UniformSkoda.Paper.theorem_1_3, `UniformSkoda.Original.theorem_2_9]
    [`UniformSkoda.Examples.Point.estimate, `UniformSkoda.Examples.Conic.node_tail_estimate]
  -- The two versions of §2 use different hypotheses and different paths.
  check edges env `UniformSkoda.Snc.theorem_2_9_cover
    (`UniformSkoda.Snc.theorem_2_9_cover_of_slices :: localBounds ++ strip)
    [`UniformSkoda.Snc.lemma_2_1]
  let yau := [`CalabiYau.complexMongeAmpere_assembled]
  let scheme := [`UniformSkoda.ProjectiveScheme.theorem_1_3, `UniformSkoda.Embedded.theorem_1_3,
    `UniformSkoda.Paper.theorem_1_3, `UniformSkoda.Descent.algebraic, `UniformSkoda.Original.theorem_2_9]
  check edges env `UniformSkoda.Punctured.theorem_1_3_parameter scheme (examples ++ yau ++ bypass)
  check edges env `UniformSkoda.Punctured.theorem_1_3 [`UniformSkoda.Punctured.theorem_1_3_parameter]
    (examples ++ yau)
  check edges env `UniformSkoda.Punctured.theorem_1_3_absolute
    [`UniformSkoda.Punctured.theorem_1_3_parameter, `UniformSkoda.Punctured.theorem_1_3_absolute_parameter]
    (examples ++ yau)
  check edges env `UniformSkoda.Punctured.theorem_1_3_polarized
    [`UniformSkoda.Punctured.theorem_1_3_absolute_parameter,
      `UniformSkoda.Polarization.Bundle.Ample.eventually_embedding] (examples ++ yau)

  -- Tian's fixed metric result. No family estimate or MA solvability is used.
  let fixed := [`UniformSkoda.Fixed.Step.global, `UniformSkoda.Fixed.Step.of_charts,
    `UniformSkoda.Fixed.chart_bound, `UniformSkoda.MongeAmpere.Psh.local_psh] ++ localBounds
  check edges env `UniformSkoda.Original.theorem_1_1
    (`UniformSkoda.Fixed.of_density :: `UniformSkoda.MongeAmpere.volume_inChart :: fixed)
    (`UniformSkoda.Original.theorem_1_3 :: `UniformSkoda.Original.theorem_2_9 :: yau)
  check edges env `UniformSkoda.MongeAmpere.theorem_1_1
    [`UniformSkoda.Original.theorem_1_1, `UniformSkoda.MongeAmpere.LocalKahler.metric] yau
  check edges env `UniformSkoda.MongeAmpere.connected_iff
    [`UniformSkoda.Original.theorem_1_1, `UniformSkoda.Kolodziej.SkodaBound.connected,
      `UniformSkoda.MongeAmpere.smooth_bound] yau

  -- Kołodziej's estimate uses an auxiliary solution for a smooth cutoff.
  check edges env `CalabiYau.complexMongeAmpere_assembled
    [`CalabiYau.mongeAmpereSolvable_of_compact, `KahlerForm.mongeAmpereSolvable,
      `CalabiYau.interiorSchauderEstimate_all, `CalabiYau.poissonSolvable_of_compact,
      `CalabiYau.sobolevInequality_of_compact, `CalabiYau.poincareInequality_of_compact] []
  check edges env `UniformSkoda.Kolodziej.sublevel
    (yau ++ [`UniformSkoda.Kolodziej.cutoff, `UniformSkoda.Kolodziej.auxiliary,
      `UniformSkoda.Kolodziej.solve_positive, `UniformSkoda.Kolodziej.compare,
      `UniformSkoda.Kolodziej.at_contact]) [`UniformSkoda.Kolodziej.estimate]
  let noFamily := [`UniformSkoda.Original.theorem_1_3, `UniformSkoda.Original.theorem_2_9,
    `UniformSkoda.Kolodziej.solve_density, `UniformSkoda.Fixed.Step.global] ++ localBounds
  check edges env `UniformSkoda.Kolodziej.estimate
    [`UniformSkoda.Kolodziej.sublevel, `UniformSkoda.Kolodziej.exponential_decay,
      `UniformSkoda.Kolodziej.tail, `UniformSkoda.Kolodziej.Solves.openPos] noFamily
  check edges env `UniformSkoda.Original.theorem_3_1
    [`UniformSkoda.Kolodziej.estimate, `UniformSkoda.Kolodziej.Solves.connected,
      `UniformSkoda.Kolodziej.SkodaBound.connected, `UniformSkoda.Kolodziej.linfty_of_pointwise] noFamily
  check edges env `UniformSkoda.MongeAmpere.theorem_3_1
    [`UniformSkoda.Original.theorem_3_1, `UniformSkoda.MongeAmpere.LocalKahler.metric,
      `UniformSkoda.MongeAmpere.PotentialCover.solves, `UniformSkoda.Kolodziej.volume_invariant] noFamily
  check edges env `UniformSkoda.MongeAmpere.theorem_3_1_psh
    [`UniformSkoda.MongeAmpere.theorem_3_1, `UniformSkoda.MongeAmpere.Psh.of_smooth,
      `UniformSkoda.MongeAmpere.smooth_bound] noFamily
  check edges env `UniformSkoda.Kolodziej.solve_density
    (yau ++ [`UniformSkoda.Kolodziej.Solves.unique, `UniformSkoda.Kolodziej.Solves.density_eq,
      `KahlerForm.eq_add_const_of_mongeAmpere_eq]) [`UniformSkoda.Original.theorem_3_1]

  -- Build the canonical density, form, equation and solution from coordinates.
  check edges env `UniformSkoda.MongeAmpere.volumeAtlas_of_graphs
    [`UniformSkoda.GraphChart.represents_chart, `UniformSkoda.GraphChart.Represents.adapted,
      `UniformSkoda.GraphChart.Represents.canonical, `UniformSkoda.GraphChart.Represents.raw,
      `UniformSkoda.GraphChart.analyticAt_relative] yau
  check edges env `UniformSkoda.MongeAmpere.VolumeAtlas.realization
    [`UniformSkoda.MongeAmpere.Compatible.exists_form, `UniformSkoda.MongeAmpere.Adapted.positive,
      `UniformSkoda.MongeAmpere.Adapted.agree, `UniformSkoda.MongeAmpere.solve_canonical,
      `UniformSkoda.MongeAmpere.smooth_density, `UniformSkoda.MongeAmpere.InChart.ratio,
      `UniformSkoda.Kolodziej.solve_density] [`UniformSkoda.Original.theorem_3_1]
  check edges env `UniformSkoda.MongeAmpere.equation_iff
    [`UniformSkoda.MongeAmpere.Equation.solves, `UniformSkoda.MongeAmpere.equation_of_solves,
      `UniformSkoda.MongeAmpere.PotentialCover.mass, `UniformSkoda.MongeAmpere.PositiveIn.transfer,
      `UniformSkoda.MongeAmpere.EquationIn.transfer, `UniformSkoda.MongeAmpere.det_hessian_comp,
      `UniformSkoda.MongeAmpere.jacobian_eq, `UniformSkoda.MongeAmpere.LocalMetric.equation] yau
  check edges env `UniformSkoda.MongeAmpere.ricciFlat_of_solves
    [`UniformSkoda.MongeAmpere.ricciFlat_of_canonical, `UniformSkoda.MongeAmpere.CanonicalDensity.metric_unit,
      `UniformSkoda.MongeAmpere.InChart.eqOn, `UniformSkoda.MongeAmpere.unit_ddbar] yau
  let unif := [`UniformSkoda.Original.theorem_3_1, `UniformSkoda.MongeAmpere.VolumeAtlas.realization,
    `UniformSkoda.MongeAmpere.ricciFlat_of_solves, `UniformSkoda.MongeAmpere.unique_solution]
  check edges env `UniformSkoda.MongeAmpere.uniform unif (examples ++ localBounds)
  check edges env `UniformSkoda.MongeAmpere.projective_uniform
    [`UniformSkoda.MongeAmpere.uniform, `UniformSkoda.MongeAmpere.projective_skoda,
      `UniformSkoda.MongeAmpere.projective_normalized, `UniformSkoda.MongeAmpere.IsFS.circleSubmean] examples

  -- Intrinsic results and the two routes from (1) to (3).
  check edges env `UniformSkoda.Original.fibre_atlas
    [`UniformSkoda.Connected.connectedFibre_iff_pullback,
      `UniformSkoda.Punctured.ComplexFibre.eventually_atlas, `UniformSkoda.Punctured.eventually_regular,
      `UniformSkoda.ProjectiveScheme.eventually_regular, `UniformSkoda.Embedded.eventually_regular,
      `UniformSkoda.Paper.eventually_regular, `UniformSkoda.MongeAmpere.volumeAtlas_of_graphs]
    (yau ++ localBounds)
  check edges env `UniformSkoda.Original.from_skoda
    [`UniformSkoda.Original.fibre_atlas, `UniformSkoda.Punctured.ComplexFibre.smooth_skoda,
      `UniformSkoda.Punctured.ComplexFibre.normalized_of_smooth, `UniformSkoda.MongeAmpere.uniform] examples
  check edges env `UniformSkoda.Original.theorem_1_4_parameter
    [`UniformSkoda.Original.theorem_1_3_parameter, `UniformSkoda.Original.from_skoda] examples
  check edges env `UniformSkoda.Original.theorem_1_4
    [`UniformSkoda.Intrinsic.parameter_and_embeddings, `UniformSkoda.Original.theorem_1_3,
      `UniformSkoda.Original.bound_for_embedding, `UniformSkoda.Original.from_skoda,
      `UniformSkoda.Original.theorem_3_1, `UniformSkoda.Original.theorem_1_3_parameter,
      `UniformSkoda.Descent.algebraic, `UniformSkoda.Original.theorem_2_9, `UniformSkoda.Toroidal.high_in_central_box,
      `UniformSkoda.Snc.lemma_2_6_by_parts]
    (bypass ++ examples)
  check edges env `UniformSkoda.Original.theorem_1_4_uniform
    [`UniformSkoda.Original.theorem_1_3_uniform, `UniformSkoda.Original.from_skoda] examples
  check edges env `UniformSkoda.Original.theorem_1_4_baseChange
    [`UniformSkoda.Original.theorem_1_3_baseChange, `UniformSkoda.Original.theorem_1_4_parameter,
      `UniformSkoda.MongeAmpere.Equation.change_length, `UniformSkoda.MongeAmpere.EquationIn.smul,
      `UniformSkoda.MongeAmpere.PositiveIn.smul] examples
  check edges env `UniformSkoda.Original.theorem_1_4_charts
    [`UniformSkoda.Original.theorem_1_3_parameter, `UniformSkoda.Original.fibre_atlas,
      `UniformSkoda.Punctured.ComplexFibre.joint_charts, `UniformSkoda.MongeAmpere.theorem_3_1_psh,
      `UniformSkoda.Punctured.ComplexFibre.normalized_iff_local,
      `UniformSkoda.Punctured.ComplexFibre.normalized_iff_normalizedPsh,
      `UniformSkoda.MongeAmpere.NormalizedPsh.in_chart, `UniformSkoda.MongeAmpere.LocalMetric.frame,
      `UniformSkoda.MongeAmpere.equation_iff_solvesIn, `UniformSkoda.MongeAmpere.equation_iff]
    (`UniformSkoda.Original.from_skoda :: examples)
  check edges env `UniformSkoda.Original.theorem_1_4_independent
    [`UniformSkoda.Original.theorem_1_4, `UniformSkoda.Polarization.Sheaf.Embedding.commonMetric,
      `UniformSkoda.Punctured.ComplexFibre.compatible_change,
      `UniformSkoda.Polarization.Sheaf.Embedding.change_background, `UniformSkoda.Kolodziej.Solves.recenter,
      `UniformSkoda.Kolodziej.Solves.same_metric] examples
  check edges env `UniformSkoda.Original.theorem_1_4_changeMetric
    [`UniformSkoda.Polarization.Sheaf.Embedding.compare_potentials,
      `UniformSkoda.Polarization.Sheaf.Embedding.scaled_relativePotential_bound,
      `UniformSkoda.Original.theorem_1_4_parameter] examples

  let applied := [`UniformSkoda.Punctured.Estimate.bound, `UniformSkoda.Punctured.eventually_regular,
    `UniformSkoda.MongeAmpere.projective_uniform, `UniformSkoda.Original.theorem_3_1]
  check edges env `UniformSkoda.Punctured.theorem_1_4_parameter
    (`UniformSkoda.Punctured.theorem_1_3_parameter :: applied) examples
  check edges env `UniformSkoda.Punctured.theorem_1_4
    (`UniformSkoda.Punctured.theorem_1_3 :: applied) examples
  check edges env `UniformSkoda.Punctured.theorem_1_4_absolute
    (`UniformSkoda.Punctured.theorem_1_3_absolute :: applied) examples
  check edges env `UniformSkoda.Punctured.theorem_1_4_polarized
    (`UniformSkoda.Punctured.theorem_1_3_polarized :: applied) examples
  check edges env `UniformSkoda.Paper.theorem_1_4
    [`UniformSkoda.Paper.theorem_1_3, `UniformSkoda.Paper.eventually_regular,
     `UniformSkoda.MongeAmpere.projective_uniform] examples
  check edges env `UniformSkoda.Examples.Cubic.uniform_solution
    [`UniformSkoda.Examples.Cubic.calabiYau, `UniformSkoda.Paper.theorem_1_4,
      `UniformSkoda.Examples.Cubic.poles] [`UniformSkoda.Examples.Point.potential_zero]
  check edges env `UniformSkoda.Examples.Cubic.nonconstant_solution
    [`UniformSkoda.Examples.Cubic.uniform_solution, `UniformSkoda.Examples.Cubic.zero_not_solution,
      `UniformSkoda.Examples.Cubic.background_not_canonical, `UniformSkoda.Examples.Cubic.OnCubic.no_unit,
      `UniformSkoda.Examples.Cubic.OnCubic.dual_deriv_zero, `UniformSkoda.Examples.Cubic.OnCubic.scaled_det,
      `UniformSkoda.Examples.Cubic.det_hessian] [`UniformSkoda.Examples.Point.potential_zero]
  IO.println "Proof dependencies checked."

end ProofCheck

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {} (level := .private)
  ProofCheck.verify env
