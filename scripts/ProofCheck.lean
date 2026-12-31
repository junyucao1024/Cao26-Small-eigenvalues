module

import Lean
import Lake.Check.Util

/-!
# Inspect dependencies of the checked proof terms

Adapted from Li24. See vendor-licenses/li24/SOURCE.txt.
Run with `lake env lean --run scripts/ProofCheck.lean` after building the libraries.
Load the private declarations as well, so the scan follows theorem bodies.
The utility is external to Challenge, Solution, and the proofs.
-/

open Lean

namespace ProofCheck

private def localModule (m : Name) : Bool :=
  [`SmallEigenvalues, `UniformSkoda, `OAI, `PshLines, `Hironaka,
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

/-- The heat-kernel argument calls Gronwall directly in Mathlib.
Record this endpoint without traversing external implementations. -/
private def mathlibEndpoint : Name := `le_gronwallBound_of_liminf_deriv_right_le

/-- Follow local implementations, including direct calls to the external
endpoint. This test never reads a declaration's type. -/
private def bodyClosure (edges : Edges) (env : Environment) (root : Name) :
    IO (Std.HashSet Name) := do
  let mut graph ← edges.bodies.swap {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if n == mathlibEndpoint then continue
    if let some children := graph[n]? then
      todo := children ++ todo
      continue
    let some c := env.find? n | throw <| IO.userError s!"Missing body {n}"
    let children := (valueEdges c).toList.filter fun d =>
      d == mathlibEndpoint || (match env.getModuleIdxFor? d with
      | some i => localModule env.header.moduleNames[i.toNat]!
      | none => false)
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
private def audit (edges : Edges) (env : Environment) (n : Name) (needed : List Name) (forbidden : List Name := []) :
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
    ("count", toJson names.size), ("body_local_count", toJson (bodies.erase mathlibEndpoint).size),
    ("required", toJson (needed.eraseDups.map Name.toString)),
    ("excluded", toJson (forbidden.eraseDups.map Name.toString))]
  IO.println s!"checked {record}"
  (← IO.getStdout).flush

def verify (env : Environment) : IO Unit := do
  let edges : Edges := ⟨← IO.mkRef {}, ← IO.mkRef {}⟩
  let scales := [`SmallEigenvalues.Scale.graph_det_bounds, `SmallEigenvalues.Scale.det_graph,
    `SmallEigenvalues.Scale.weight_bounds, `SmallEigenvalues.Scale.coordinate_ratio,
    `SmallEigenvalues.Scale.weight_ratio, `SmallEigenvalues.Scale.change_average,
    `SmallEigenvalues.Scale.log_average, `SmallEigenvalues.Scale.induced_average,
    `SmallEigenvalues.Scale.sum_grid, `SmallEigenvalues.Scale.change_variables,
    `SmallEigenvalues.Scale.relative_estimate]
  let other := [`SmallEigenvalues.uniformSkoda_inducedVolume, `SmallEigenvalues.GraphPiece.integral_le]
  audit edges env `SmallEigenvalues.uniform_integrability (`SmallEigenvalues.rescaled_skoda_snc :: scales) other
  audit edges env `SmallEigenvalues.lower_snc
    (`CalabiYau.mongeAmpereSolvable_of_compact :: `SmallEigenvalues.Spectral.positive_eigenfunction ::
      scales) other

  let flow := [`SmallEigenvalues.Upper.Flow.horizontal_change,
    `SmallEigenvalues.Upper.Flow.denominator_bounds, `SmallEigenvalues.Upper.Flow.DualBound.difference,
    `SmallEigenvalues.Upper.Flow.base_lower, `SmallEigenvalues.Upper.Flow.horizontal_bounds,
    `SmallEigenvalues.Upper.Flow.exists_control, `SmallEigenvalues.Upper.Flow.Orbit.unique,
    `SmallEigenvalues.Upper.Flow.Field.differential_bound, `SmallEigenvalues.Upper.Flow.Flows.injective,
    `SmallEigenvalues.Upper.Flow.Flows.project, `SmallEigenvalues.Upper.Flow.Motion.push_bound,
    `SmallEigenvalues.Upper.Flow.eventually_motion, `SmallEigenvalues.Upper.Flow.regular_preimage,
    `SmallEigenvalues.Upper.Cover.gradient, `SmallEigenvalues.Upper.Cover.trial_disjoint,
    `SmallEigenvalues.Upper.Cover.eventually_energy, `SmallEigenvalues.Upper.Cover.mass,
    `SmallEigenvalues.Upper.disc_majorant_sq, `SmallEigenvalues.Upper.upper_of_disjoint,
    `SmallEigenvalues.upper_from_flow]
  audit edges env `SmallEigenvalues.upper_snc flow
  audit edges env `SmallEigenvalues.bounds_snc [`SmallEigenvalues.lower_snc, `SmallEigenvalues.upper_snc] other

  audit edges env `SmallEigenvalues.upper_semistable
    ([`SmallEigenvalues.Semipositive.integral_pos_iff, `SmallEigenvalues.Semipositive.positive_of_density,
      `SmallEigenvalues.Semipositive.regular_of_density, `SmallEigenvalues.Semipositive.eventually_dominated,
      `SmallEigenvalues.Semi.energy_pointwise, `SmallEigenvalues.Semi.mass_le_pair,
      `SmallEigenvalues.Semipositive.mass, `SmallEigenvalues.Semipositive.energy] ++
      flow.erase `SmallEigenvalues.Upper.Cover.mass)
  audit edges env `SmallEigenvalues.lower_semistable
    ([`CalabiYau.mongeAmpereSolvable_of_compact, `SmallEigenvalues.Spectral.positive_eigenfunction,
      `SmallEigenvalues.Semipositive.volume_lower, `SmallEigenvalues.Semi.Dominated.moment] ++ scales) other
  audit edges env `SmallEigenvalues.bounds_semistable
    [`SmallEigenvalues.lower_semistable, `SmallEigenvalues.upper_semistable] other

  audit edges env `SmallEigenvalues.rescaled_skoda_semistable
    ([`SmallEigenvalues.Semipositive.background_moment,
      `SmallEigenvalues.Semi.Dominated.normalized_le] ++ scales) other
  let spectrum := [`SmallEigenvalues.Realizes.frequency_eq, `SmallEigenvalues.Realizes.wave_iff,
    `SmallEigenvalues.Spectral.threshold_eq, `SmallEigenvalues.Realizes.pull_potential]
  audit edges env `SmallEigenvalues.small_eigenvalues_snc
    (`SmallEigenvalues.bounds_snc :: (spectrum ++ scales ++ flow)) other
  audit edges env `SmallEigenvalues.small_eigenvalues_semistable
    (`SmallEigenvalues.bounds_semistable :: (spectrum ++ scales ++
      (flow.erase `SmallEigenvalues.Upper.Cover.mass))) other

  let resolution := [`SmallEigenvalues.Degeneration.resolve,
    `AnalyticManifold.exists_functorial_principalization]
  let count := [`SmallEigenvalues.Degeneration.degree_pos, `SmallEigenvalues.Degeneration.multiplicity_spec,
    `SmallEigenvalues.Resolved.graph_noetherian, `SmallEigenvalues.Resolved.graph_surjective,
    `SmallEigenvalues.Resolved.projection_range, `SmallEigenvalues.Analytic.bounded_extension]
  audit edges env `SmallEigenvalues.normalization_count
    (`SmallEigenvalues.Degeneration.unique_localPower :: (resolution ++ count))
  audit edges env `SmallEigenvalues.fibre_spectrum
    (`SmallEigenvalues.Box.of_surjective :: `SmallEigenvalues.Degeneration.spectrum :: spectrum)

  -- The model in a resolution need not carry a positive pullback metric.
  -- Compare with the majorizing model density on each individual log cell.
  let generalLower := [`SmallEigenvalues.Degeneration.lower_eventually,
    `SmallEigenvalues.Resolved.skoda, `SmallEigenvalues.Resolved.moment, `SmallEigenvalues.Resolved.chart_skoda,
    `SmallEigenvalues.ProductGraph.jacobian_bound, `SmallEigenvalues.Scale.model_average,
    `SmallEigenvalues.Scale.model_ratio, `SmallEigenvalues.Scale.coordinate_ratio,
    `SmallEigenvalues.Scale.log_average, `SmallEigenvalues.Scale.change_average, `SmallEigenvalues.Scale.sum_grid,
    `SmallEigenvalues.MetricFibre.lower, `CalabiYau.mongeAmpereSolvable_of_compact,
    `SmallEigenvalues.Spectral.positive_eigenfunction]
  audit edges env `SmallEigenvalues.small_eigenvalues_lower (resolution ++ spectrum ++ generalLower) other

  -- Require the actual horizontal flow on the resolved charts. In particular,
  -- the statement must depend on injectivity, the inverse derivative bound
  -- and the transported regular patch where each test is one.
  let generalUpper := [`SmallEigenvalues.Degeneration.upper_eventually,
    `SmallEigenvalues.Resolved.select_normalized, `SmallEigenvalues.Resolved.projection_open,
    `SmallEigenvalues.Resolved.upper_from_flow, `SmallEigenvalues.Resolved.choose_panels,
    `SmallEigenvalues.Transport.Atlas.dual_positive, `SmallEigenvalues.Transport.Atlas.horizontal_change,
    `SmallEigenvalues.Transport.Atlas.horizontal_bounds, `SmallEigenvalues.Transport.Atlas.Orbit.unique,
    `SmallEigenvalues.Transport.Atlas.Flows.injective, `SmallEigenvalues.Transport.Atlas.Flows.project,
    `SmallEigenvalues.Upper.Flow.exists_control, `SmallEigenvalues.Upper.Flow.eventually_timeMap,
    `SmallEigenvalues.Upper.Flow.TimeMap.back_bound, `SmallEigenvalues.Upper.Flow.Field.differential_bound,
    `SmallEigenvalues.Transport.Panel.eventually_motion, `SmallEigenvalues.Transport.Panel.gradient_bound,
    `SmallEigenvalues.Upper.Flow.displacement_time, `SmallEigenvalues.Retraction.backward_differential,
    `SmallEigenvalues.Retraction.transfer_close, `SmallEigenvalues.Retraction.graph_close,
    `SmallEigenvalues.Retraction.inverse_estimate, `SmallEigenvalues.Retraction.compare_frame,
    `SmallEigenvalues.Retraction.det_variation, `SmallEigenvalues.Retraction.integral_error,
    `SmallEigenvalues.Retraction.volume_change, `SmallEigenvalues.Retraction.energy_change,
    `SmallEigenvalues.Retraction.transfer_integral, `SmallEigenvalues.Retraction.cutoff_energy,
    `SmallEigenvalues.Resolved.transfer_germ, `SmallEigenvalues.Resolved.test_transfer,
    `SmallEigenvalues.Resolved.retracted_energy, `SmallEigenvalues.Resolved.retracted_volume,
    `SmallEigenvalues.Resolved.positive_ball, `SmallEigenvalues.Resolved.central_cost_bound,
    `SmallEigenvalues.Transport.Panel.plateau, `SmallEigenvalues.Resolved.trial_mass,
    `SmallEigenvalues.Resolved.trial_disjoint, `SmallEigenvalues.Resolved.trial_smooth,
    `SmallEigenvalues.Resolved.panel_energy, `SmallEigenvalues.Resolved.eventually_trial_energy,
    `SmallEigenvalues.Upper.disc_majorant_sq, `SmallEigenvalues.upper_uniform]
  audit edges env `SmallEigenvalues.small_eigenvalues_upper (resolution ++ spectrum ++ count ++ generalUpper)
  audit edges env `SmallEigenvalues.small_eigenvalues
    ([`SmallEigenvalues.Degeneration.extend_bounds, `SmallEigenvalues.Degeneration.regular_bounds,
      `SmallEigenvalues.fibre_spectrum] ++ resolution ++ spectrum ++ count ++ generalUpper ++
      generalLower) other

  -- Branch counting uses analytic images and rotation orbits.
  let comparison := [`SmallEigenvalues.Resolved.component_count,
    `SmallEigenvalues.Resolved.rotation_of_subset, `SmallEigenvalues.Central.upstairsAnalytic.image,
    `SmallEigenvalues.Central.Point.indicator, `SmallEigenvalues.Central.Section.eliminate]
  audit edges env `SmallEigenvalues.normalization_comparison comparison
  audit edges env `SmallEigenvalues.normalization_reduced (`SmallEigenvalues.normalization_comparison :: comparison)
  audit edges env `SmallEigenvalues.small_eigenvalues_of_reducible
    (comparison ++ generalUpper ++ generalLower) other

  -- No lower bound for the mass is assumed for the relative form.
  let volume := [`SmallEigenvalues.FibreVolume.constant, `SmallEigenvalues.FibreVolume.assembled_derivative,
    `SmallEigenvalues.FibreVolume.Patch.change_velocity, `SmallEigenvalues.FibreVolume.Piece.first_variation,
    `SmallEigenvalues.FibreVolume.cofactor_closed, `SmallEigenvalues.FibreVolume.vertical_integral,
    `SmallEigenvalues.MetricFibre.topPower_unique]
  audit edges env `SmallEigenvalues.fibre_volume volume
  audit edges env `SmallEigenvalues.uniform_integrability_general
    ([`SmallEigenvalues.Degeneration.resolveFor, `SmallEigenvalues.NormalizedPotential.corrected,
      `SmallEigenvalues.Resolved.moment, `SmallEigenvalues.Scale.model_ratio, `SmallEigenvalues.Scale.model_average,
      `SmallEigenvalues.Scale.log_average, `SmallEigenvalues.Scale.sum_grid] ++ volume) other

  -- The Green function is constructed. Its equation, classical smooth
  -- inverse, and the absence of a point mass all enter the public proof.
  let poisson := [`SmallEigenvalues.Poisson.Control.limit, `SmallEigenvalues.Poisson.Weak.unique,
    `SmallEigenvalues.Poisson.approximate, `SmallEigenvalues.Poisson.solve,
    `CalabiYau.poissonSolvable_of_compact, `SmallEigenvalues.SkodaMoment.poisson,
    `CalabiYau.mongeAmpereSolvable_of_compact]
  let moments := [`SmallEigenvalues.Degeneration.moments, `SmallEigenvalues.FibreVolume.constant,
    `SmallEigenvalues.Resolved.moment, `SmallEigenvalues.Scale.sum_grid]
  audit edges env `SmallEigenvalues.poincare [`SmallEigenvalues.Spectral.variance,
    `SmallEigenvalues.Spectral.attained, `SmallEigenvalues.Spectral.Eigenbasis.le_of_orthogonal]
  audit edges env `SmallEigenvalues.poincare_bounds
    (`SmallEigenvalues.poincare :: generalUpper ++ generalLower) other
  audit edges env `SmallEigenvalues.green_function
    ([`SmallEigenvalues.Green.Kernel.zero_mass, `SmallEigenvalues.Green.Kernel.joint,
      `SmallEigenvalues.Green.probes, `SmallEigenvalues.Green.equicontinuity, `SmallEigenvalues.Green.peak_weight,
      `SmallEigenvalues.Green.Kernel.finite, `SmallEigenvalues.Green.Kernel.defect,
      `SmallEigenvalues.Poisson.Row.unique, `interiorSchauderEstimate_all] ++ poisson) other
  let sobolev := [`SmallEigenvalues.Sobolev.uniform, `SmallEigenvalues.Sobolev.Patch.local_sobolev,
    `SmallEigenvalues.Sobolev.Ambient.volume_growth, `SmallEigenvalues.Sobolev.density_lower,
    `SmallEigenvalues.Sobolev.ImmersionAt.minimality, `SmallEigenvalues.Sobolev.trace_bound,
    `SmallEigenvalues.Sobolev.radial_laplace, `SmallEigenvalues.Sobolev.Patch.mean,
    `SmallEigenvalues.Sobolev.potential, `SmallEigenvalues.Sobolev.sum_trunc,
    `SmallEigenvalues.Sobolev.fraction_le, `SmallEigenvalues.FibreVolume.constant]
  audit edges env `SmallEigenvalues.uniform_sobolev (`SmallEigenvalues.MetricFibre.gradient_iff :: sobolev)
    [`SmallEigenvalues.Degeneration.moments, `SmallEigenvalues.Poisson.Control.row_lower]
  -- The gap uses propagation on the analytic sheets. Both parts of
  -- the Green bound must use the spectral argument in the manuscript.
  let moser := [`SmallEigenvalues.Moser.pointwise, `SmallEigenvalues.Moser.recurrence,
    `SmallEigenvalues.Moser.power_integral, `SmallEigenvalues.Moser.iterate, `SmallEigenvalues.Moser.supremum,
    `SmallEigenvalues.Heat.uniform_square]
  let gap := [`SmallEigenvalues.Gap.uniform, `SmallEigenvalues.Gap.testing, `SmallEigenvalues.Gap.modes,
    `SmallEigenvalues.Gap.Sequence.survives, `SmallEigenvalues.Gap.Sequence.propagate,
    `SmallEigenvalues.Gap.singular_piece, `SmallEigenvalues.Gap.Patch.variation,
    `SmallEigenvalues.Degeneration.sheet_samples, `SmallEigenvalues.Axis.weight_eq,
    `SmallEigenvalues.Axis.Cylinder.nonzero]
  let heat := [`SmallEigenvalues.Heat.of_gap, `SmallEigenvalues.Heat.family, `SmallEigenvalues.Degeneration.bounds,
    `SmallEigenvalues.Heat.modes_parseval, `SmallEigenvalues.Heat.low_bound,
    `SmallEigenvalues.Heat.bounded_of_sobolev, `SmallEigenvalues.Heat.nash, `SmallEigenvalues.Heat.decay,
    `SmallEigenvalues.Heat.diagonal_small, `SmallEigenvalues.Heat.smoothing, `SmallEigenvalues.Heat.contraction,
    `SmallEigenvalues.Heat.Control.certify, `SmallEigenvalues.Heat.Control.trace_bound,
    `SmallEigenvalues.Heat.Control.majorant, `SmallEigenvalues.Heat.Control.positive,
    `SmallEigenvalues.Heat.Control.decomposition, `SmallEigenvalues.Heat.Control.approximate,
    `SmallEigenvalues.Heat.Control.off_diagonal, `SmallEigenvalues.Heat.Control.abel,
    `SmallEigenvalues.Heat.Control.paired, `SmallEigenvalues.Heat.Control.distribution,
    `SmallEigenvalues.Heat.Control.high_ae, `SmallEigenvalues.Heat.Control.smooth_series,
    `SmallEigenvalues.Heat.Control.smooth_majorant, `SmallEigenvalues.Heat.Control.counting,
    `SmallEigenvalues.Heat.Control.product_bound,
    `SmallEigenvalues.Heat.Control.regularized_series, `SmallEigenvalues.Heat.Control.short_integrable,
    `SmallEigenvalues.Heat.Control.split_time, `SmallEigenvalues.Heat.Control.truncated_lower,
    `SmallEigenvalues.Heat.Control.short_lower, `SmallEigenvalues.Heat.Control.bounded_at_one,
    `SmallEigenvalues.Heat.first_bound, `SmallEigenvalues.Heat.Control.long_lower,
    `SmallEigenvalues.Heat.Control.diagonal_inequality, `SmallEigenvalues.Heat.Control.kernel_derivative,
    `le_gronwallBound_of_liminf_deriv_right_le, `SmallEigenvalues.Heat.Control.cauchy_kernel,
    `SmallEigenvalues.Heat.Control.exponential, `SmallEigenvalues.Heat.Control.second_bound,
    `SmallEigenvalues.Heat.Control.high_lower, `SmallEigenvalues.uniform_spectral_gap]
  let noPoisson := [`SmallEigenvalues.green_lower_via_poisson, `SmallEigenvalues.Poisson.Control.row_lower]
  audit edges env `SmallEigenvalues.uniform_moser (`SmallEigenvalues.MetricFibre.sobolev :: moser ++ sobolev)
    noPoisson
  audit edges env `SmallEigenvalues.uniform_spectral_gap (gap ++ moser ++ sobolev) noPoisson
  audit edges env `SmallEigenvalues.green_split (heat ++ gap ++ moser ++ sobolev) noPoisson
  audit edges env `SmallEigenvalues.green_lower
    (`SmallEigenvalues.green_split :: heat ++ gap ++ moser ++ sobolev ++ generalUpper ++ generalLower)
    (noPoisson ++ other)
  audit edges env `SmallEigenvalues.green_lower_via_poisson
    ([`SmallEigenvalues.Poisson.Control.row_lower, `SmallEigenvalues.Poisson.Control.one_sided,
      `SmallEigenvalues.Poisson.Control.l1, `SmallEigenvalues.Poisson.Control.peak] ++ poisson ++ moments) other
  let viaGreen := [`SmallEigenvalues.green_lower, `SmallEigenvalues.green_function,
    `SmallEigenvalues.Green.extend_lower]
  audit edges env `SmallEigenvalues.psh_mean
    ([`SmallEigenvalues.psh_mean_of_green, `SmallEigenvalues.MetricFibre.cut_mean,
      `SmallEigenvalues.LeviBound.uniform, `SmallEigenvalues.RelativePsh.center,
      `SmallEigenvalues.PSH.limit, `SmallEigenvalues.PSH.remove_cut, `SmallEigenvalues.PSH.local_bounds,
      `SmallEigenvalues.PSH.cut_corrected, `SmallEigenvalues.PSH.cut_integrable,
      `SmallEigenvalues.PSH.LocalBounds.green, `SmallEigenvalues.PSH.barrier,
      `SmallEigenvalues.PSH.LocalBounds.trace, `SmallEigenvalues.PSH.LocalBounds.pointwise,
      `SmallEigenvalues.PSH.Patch.trace, `SmallEigenvalues.PSH.Patch.weak, `SmallEigenvalues.PSH.levi_mollified,
      `SmallEigenvalues.PSH.smooth_ae, `SmallEigenvalues.PSH.tested_le] ++ viaGreen)
    ([`SmallEigenvalues.psh_mean_via_moments, `SmallEigenvalues.RelativePsh.estimate] ++ noPoisson ++ other)
  audit edges env `SmallEigenvalues.psh_mean_via_moments
    ([`SmallEigenvalues.LeviBound.uniform, `SmallEigenvalues.RelativePsh.normalize,
      `SmallEigenvalues.RelativePsh.estimate, `SmallEigenvalues.LogTest.rescale] ++ moments) other
  audit edges env `SmallEigenvalues.poisson_estimate
    ([`SmallEigenvalues.poisson_of_green, `SmallEigenvalues.Green.shifted_abs,
      `SmallEigenvalues.Green.shifted_lower, `SmallEigenvalues.MetricFibre.weak_iff] ++ viaGreen)
    (noPoisson ++ other)
  audit edges env `SmallEigenvalues.vanishing_spectrum
    [`SmallEigenvalues.Degeneration.bounds, `SmallEigenvalues.uniform_spectral_gap, `UniformSkoda.tendsto_logLength]
    other
  audit edges env `SmallEigenvalues.uniform_poincare
    [`SmallEigenvalues.poincare, `SmallEigenvalues.uniform_spectral_gap, `SmallEigenvalues.MetricFibre.gradient_iff,
      `KahlerForm.integral_mul_laplacian_self] other
  let noLoss := [`SmallEigenvalues.green_lower, `SmallEigenvalues.poisson_estimate, `SmallEigenvalues.psh_mean]
    ++ noPoisson ++ other
  audit edges env `SmallEigenvalues.uniform_green [`SmallEigenvalues.green_split] noLoss
  audit edges env `SmallEigenvalues.uniform_psh_mean
    [`SmallEigenvalues.uniform_green, `SmallEigenvalues.psh_mean_of_green] noLoss
  audit edges env `SmallEigenvalues.uniform_poisson
    [`SmallEigenvalues.uniform_green, `SmallEigenvalues.poisson_of_green] noLoss
  audit edges env `SmallEigenvalues.poisson_sharp
    [`SmallEigenvalues.Degeneration.bounds, `SmallEigenvalues.inverse_mode,
      `SmallEigenvalues.Spectral.positive_eigenfunction] other
  audit edges env `SmallEigenvalues.green_sharp
    [`SmallEigenvalues.poisson_sharp, `SmallEigenvalues.poisson_of_green] noLoss

end ProofCheck

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- Load the independent coordinate argument for the exclusion checks.
  let env ← importModules #[{ module := `SmallEigenvalues.Bounds },
    { module := `SmallEigenvalues.Semi.Bounds },
    { module := `SmallEigenvalues.Lower.InducedVolume }, { module := `Solution }] {} (level := .private)
  ProofCheck.verify env
