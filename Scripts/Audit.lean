import Lean
import DDM

/- Traverse the imported environment, not source tokens. Keep generated helpers
in the export. A reader can collapse them but never invent a direct edge. -/
open Lean Elab Command

private def kindLabel : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

private def ordered (xs : Array Name) := (xs.map Name.toString).qsort (· < ·)

run_cmd do
  let env ← getEnv
  let mut records : Array (String × Json) := #[]
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod == `DDM || mod.getRoot == `DDM do continue
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"
    let args := ci.type.getUsedConstants
    let body := match ci with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants
      | _ => #[]
    let statement ← liftTermElabM do
      return (← Meta.ppExpr ci.type).pretty
    let pos ← findDeclarationRanges? name
    let line := pos.map (·.selectionRange.pos.line)
    let entry := Json.mkObj [
      ("id",toJson name.toString), ("module",toJson mod.toString),
      ("kind",toJson (kindLabel ci)), ("type",toJson statement),
      ("line",toJson line), ("axioms",toJson (ordered axs)),
      ("typeRefs",toJson (ordered args)), ("bodyRefs",toJson (ordered body))]
    records := records.push (name.toString,entry)
  if records.isEmpty then throwError "No DDM declarations found"
  let sorted := records.qsort (fun a b => a.1 < b.1)
  IO.FS.writeFile "Verification/kernel.json" ((Json.arr (sorted.map Prod.snd)).compress ++ "\n")
  IO.println s!"Audited {records.size} declarations in DDM modules."

#print axioms FEMNO.convergence_iff
#print axioms FEMNO.Interface.guarded_error
#print axioms FEMNO.Pair.certified
#print axioms DDM.Schur.minimum
#print axioms DDM.Schur.condensation
#print axioms DDM.Interface.schur_fixed
#print axioms DDM.Projection.cea
#print axioms DDM.Projection.converge
#print axioms DDM.Robust.sharp
#print axioms DDM.Coupling.symmetric_threshold
#print axioms DDM.Coupling.dn_limit
#print axioms DDM.Acceleration.bias_survives
#print axioms DDM.Projection.additive_converge
#print axioms DDM.Projection.sweep_converge
#print axioms DDM.Multisecant.balance_iff
#print axioms DDM.Multisecant.certificate
#print axioms DDM.Modes.admissible
#print axioms DDM.Modes.optimum
#print axioms DDM.Modes.robin_optimum
#print axioms DDM.Vector.sharp
#print axioms DDM.Vector.anchored
#print axioms DDM.MatrixEnergy.energy_step
#print axioms DDM.MatrixEnergy.closed_loop
#print axioms DDM.MatrixEnergy.obstruction
#print axioms DDM.MatrixEnergy.rescaling
#print axioms DDM.MatrixEnergy.matched_step
#print axioms DDM.Assembly.assembled_limit
#print axioms DDM.Many.parallel_limit
#print axioms DDM.Many.sequential_limit
#print axioms DDM.Sensitivity.local_limit
#print axioms DDM.Sensitivity.dn_limit_jac
#print axioms DDM.Sensitivity.no_local_contraction
#print axioms DDM.Refresh.dominates
#print axioms DDM.Refresh.transition
#print axioms DDM.Refresh.cached_limit
#print axioms DDM.Refresh.block_certified
#print axioms DDM.Refresh.gram_certified
#print axioms DDM.Poisson.dirichlet
#print axioms DDM.Schwarz.overlap_iff
#print axioms DDM.Schwarz.uniform
#print axioms DDM.Parallel.limit_pair
#print axioms DDM.Transmission.dn_range
#print axioms DDM.Transmission.dn_recover
#print axioms DDM.Transmission.nn_range
#print axioms DDM.Dual.primal_dual
#print axioms DDM.Robin.limit
#print axioms DDM.Robin.parallel_limit
#print axioms DDM.Maximum.compare_abs
#print axioms DDM.Strips.uniform_zero
#print axioms DDM.Alternating.glue
#print axioms DDM.Conventions.half_range
#print axioms DDM.Conventions.wider
#print axioms DDM.VonNeumann.convergence
#print axioms DDM.VonNeumann.schwarz_zero_iff
#print axioms DDM.VonNeumann.minimizing_limit
#print axioms DDM.VonNeumann.schwarz_dense_iff
#print axioms DDM.Interior.limit
#print axioms DDM.Edge.approximate
#print axioms DDM.Boundary.prepare
#print axioms DDM.Dirichlet.well_posed
#print axioms DDM.Dirichlet.uniform_limit
#print axioms DDM.Rectangle.end_to_end
#print axioms DDM.Rectangle.harmonic_glue
#print axioms DDM.Stopping.accept
#print axioms DDM.Thin.false_stop
#print axioms DDM.Budget.uniform_iff
#print axioms DDM.Layers.solution
#print axioms DDM.Layers.uniform_iff
#print axioms DDM.Layers.optimal
#print axioms DDM.Layers.half_fails
#print axioms DDM.ClosedSum.closed_iff
#print axioms DDM.ClosedSum.orthogonal_iff
#print axioms DDM.ClosedSum.convergence
#print axioms DDM.Cyclic.halperin
#print axioms DDM.Cyclic.dense_iff
#print axioms DDM.LocalLimit.local_uniform
#print axioms DDM.LocalLimit.rectangle
#print axioms DDM.Samples.accept
#print axioms DDM.Samples.blind_grid
#print axioms DDM.Contrast.unique
#print axioms DDM.Contrast.physical_iff
#print axioms DDM.Contrast.uniform_range
#print axioms DDM.XZ.threshold
#print axioms DDM.XZ.strict_iff
#print axioms DDM.XZ.minimum
#print axioms DDM.XZ.sharp
#print axioms DDM.XZ.identity
#print axioms DDM.SharpDN.extrema
#print axioms DDM.SharpDN.optimal
#print axioms DDM.SharpDN.convergence_iff
#print axioms DDM.SharpDN.dirichlet_neumann
#print axioms DDM.XZ.strong_iff
#print axioms DDM.XZ.dense_proper
#print axioms DDM.MetricExample.optimal_step
#print axioms DDM.MetricExample.transient
#print axioms DDM.Slow.simultaneous
#print axioms DDM.Slow.arbitrarily_slow
#print axioms DDM.Planes.dense
#print axioms DDM.Planes.proper
#print axioms DDM.Planes.example_slow
#print axioms DDM.Obstruction.failed_split
#print axioms DDM.Obstruction.step_three
#print axioms DDM.Threshold.step_two_insufficient
