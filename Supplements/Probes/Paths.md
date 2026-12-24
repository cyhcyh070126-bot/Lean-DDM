# Proof paths for the reaction measurements

[Chapter](README.md) · [Statements and axiom lists](claims.csv) · [Direct references](edges.csv)

Each step below is present in the elaborated body of the next declaration. The first item is the prerequisite. The last is the result. These are selected shortest paths. The verifier tests every displayed step and keeps generated helpers in the export. Type-only references remain in the edge table.

## Momentum from measured columns · Game.Momentum.implements

- [`Game.Momentum.output`](MomentumPlan.lean#L31) → [`Game.Momentum.implements`](MomentumPlan.lean#L49)
- [`Game.Momentum.make_scale`](MomentumScale.lean#L23) → [`Game.Momentum.solver`](MomentumRun.lean#L52) → [`Game.Momentum.implements`](MomentumPlan.lean#L49)
- [`Game.Momentum.contractions`](MomentumScale.lean#L38) → [`Game.Momentum.solver`](MomentumRun.lean#L52) → [`Game.Momentum.implements`](MomentumPlan.lean#L49)
- [`Game.Momentum.rotate`](MomentumIdentity.lean#L18) → [`Game.Momentum.propagate`](MomentumIdentity.lean#L31) → [`Game.Momentum.solver`](MomentumRun.lean#L52) → [`Game.Momentum.implements`](MomentumPlan.lean#L49)
- [`Game.Momentum.init_track`](MomentumIdentity.lean#L65) → [`Game.Momentum.solver`](MomentumRun.lean#L52) → [`Game.Momentum.implements`](MomentumPlan.lean#L49)
- [`Game.Momentum.cost_init`](MomentumRun.lean#L14) → [`Game.Momentum.solver`](MomentumRun.lean#L52) → [`Game.Momentum.implements`](MomentumPlan.lean#L49)

## Minimax compliance width · Game.adaptive_width

- [`Game.simulated`](GameTree.lean#L35) → [`Game.Split.hidePair`](GameLower.lean#L34) → [`Game.adverse`](GameLower.lean#L61) → [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_width`](GameOptimal.lean#L59)
- [`Game.Step.squares`](GameStep.lean#L46) → [`Game.Split.extend`](GameLift.lean#L31) → [`Game.Split.hidePair`](GameLower.lean#L34) → [`Game.adverse`](GameLower.lean#L61) → [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_width`](GameOptimal.lean#L59)
- [`Game.Split.lift`](GameLift.lean#L63) → [`Game.Split.hidePair`](GameLower.lean#L34) → [`Game.adverse`](GameLower.lean#L61) → [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_width`](GameOptimal.lean#L59)
- [`Game.enough`](GameSpace.lean#L86) → [`Game.adverse`](GameLower.lean#L61) → [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_width`](GameOptimal.lean#L59)
- [`Game.first_step`](GameStep.lean#L21) → [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_width`](GameOptimal.lean#L59)
- [`Game.later_step`](GameStep.lean#L31) → [`Game.adverse`](GameLower.lean#L61) → [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_width`](GameOptimal.lean#L59)
- [`center_step`](Contraction.lean#L47) → [`after_center`](Contraction.lean#L72) → [`Game.upper_strategy`](GameTree.lean#L48) → [`Game.upper_width`](GameOptimal.lean#L49) → [`Game.adaptive_width`](GameOptimal.lean#L59)

## Minimax energy recovery · Game.adaptive_energy

- [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_energy`](GameEnergy.lean#L99)
- [`Game.between`](GameEnergy.lean#L17) → [`Game.lower_recovery`](GameEnergy.lean#L71) → [`Game.adaptive_energy`](GameEnergy.lean#L99)
- [`Game.upper_recovery`](GameEnergy.lean#L30) → [`Game.adaptive_energy`](GameEnergy.lean#L99)
- [`Game.Split.unused`](GameSlack.lean#L36) → [`Game.Split.hidePair`](GameLower.lean#L34) → [`Game.adverse`](GameLower.lean#L61) → [`Game.lower_strategy`](GameOptimal.lean#L29) → [`Game.adaptive_energy`](GameEnergy.lean#L99)
- [`minimax_energy`](EnergyMinimax.lean#L29) → [`Game.lower_recovery`](GameEnergy.lean#L71) → [`Game.adaptive_energy`](GameEnergy.lean#L99)

## Optimal directions · One.optimal_iff

- [`One.hidden`](ProbePlane.lean#L32) → [`One.lower`](OneQuery.lean#L42) → [`One.optimal_iff`](OneQuery.lean#L92)
- [`One.exact_separation`](OneLower.lean#L42) → [`One.plane_lower`](OneLower.lean#L55) → [`One.lower`](OneQuery.lean#L42) → [`One.optimal_iff`](OneQuery.lean#L92)
- [`center_step`](Contraction.lean#L47) → [`after_center`](Contraction.lean#L72) → [`One.resolves_center`](OneQuery.lean#L15) → [`One.on_ray`](OneQuery.lean#L29) → [`One.optimal_iff`](OneQuery.lean#L92)
- [`Pair.saturate`](RateExample.lean#L108) → [`One.plane_lower`](OneLower.lean#L55) → [`One.lower`](OneQuery.lean#L42) → [`One.optimal_iff`](OneQuery.lean#L92)

## Optimal directions · One.one_query

- [`One.plane_solution`](HiddenPair.lean#L76) → [`One.plane_lower`](OneLower.lean#L55) → [`One.lower`](OneQuery.lean#L42) → [`One.one_query`](OneQuery.lean#L81)
- [`after_center`](Contraction.lean#L72) → [`One.resolves_center`](OneQuery.lean#L15) → [`One.on_ray`](OneQuery.lean#L29) → [`One.one_query`](OneQuery.lean#L81)

## Full stiffness · full_minimax

- [`DDM.Schur.condensation`](../../DDM/Schur.lean#L101) → [`block_trace`](FullSchur.lean#L23) → [`block_interval`](FullSchur.lean#L45) → [`full_minimax`](FullSchur.lean#L53)
- [`DDM.Schur.minimum`](../../DDM/Schur.lean#L52) → [`schur_order`](MatrixMinimax.lean#L50) → [`schur_minimax`](MatrixMinimax.lean#L76) → [`full_minimax`](FullSchur.lean#L53)
- [`DDM.SharpDN.extrema`](../../DDM/SharpDN.lean#L34) → [`attained`](MatrixMinimax.lean#L12) → [`schur_minimax`](MatrixMinimax.lean#L76) → [`full_minimax`](FullSchur.lean#L53)
- [`project`](Compression.lean#L29) → [`lift_below`](Compression.lean#L75) → [`compress_interval`](Compression.lean#L93) → [`trace_interval`](TraceInterval.lean#L66) → [`block_interval`](FullSchur.lean#L45) → [`full_minimax`](FullSchur.lean#L53)
- [`energy_identity`](EnergyBalance.lean#L72) → [`energy_adversary`](EnergyWitness.lean#L95) → [`minimax_energy`](EnergyMinimax.lean#L29) → [`matrix_energy`](MatrixMinimax.lean#L31) → [`schur_minimax`](MatrixMinimax.lean#L76) → [`full_minimax`](FullSchur.lean#L53)
- [`extremizer`](EnergyWitness.lean#L46) → [`energy_adversary`](EnergyWitness.lean#L95) → [`minimax_energy`](EnergyMinimax.lean#L29) → [`matrix_energy`](MatrixMinimax.lean#L31) → [`schur_minimax`](MatrixMinimax.lean#L76) → [`full_minimax`](FullSchur.lean#L53)

## Minimax trace · conditional_energy

- [`condition_exact`](ReactionData.lean#L101) → [`conditional_energy`](EnergyMinimax.lean#L52)
- [`energy_identity`](EnergyBalance.lean#L72) → [`energy_adversary`](EnergyWitness.lean#L95) → [`minimax_energy`](EnergyMinimax.lean#L29) → [`conditional_energy`](EnergyMinimax.lean#L52)

## Fixed schedules · no_adaptive_gain

- [`work_extremes`](WorkRadius.lean#L89) → [`guarantee_iff`](WorkRadius.lean#L111) → [`predict_iff`](ProbePolicy.lean#L36) → [`fixed_iff`](ProbePolicy.lean#L63) → [`no_adaptive_gain`](ProbePolicy.lean#L120)
- [`worst_mono`](ProbePolicy.lean#L21) → [`fixed_iff`](ProbePolicy.lean#L63) → [`no_adaptive_gain`](ProbePolicy.lean#L120)

## Nonmatching interfaces · network_trial

- [`work_extremes`](WorkRadius.lean#L89) → [`realize_support`](LocalAssembly.lean#L58) → [`network_trial`](LocalAssembly.lean#L69)
- [`paired_cauchy`](WorkRadius.lean#L23) → [`Fits.work`](WorkRadius.lean#L32) → [`simultaneous`](LocalAssembly.lean#L51) → [`network_trial`](LocalAssembly.lean#L69)

## Auxiliary solve · matched_trial

- [`extremizer`](EnergyWitness.lean#L46) → [`matched_trial`](TrialBound.lean#L69)

## Stopping after a trial · stop_iff

- [`posterior`](ReactionData.lean#L65) → [`stop_iff`](StoppingBand.lean#L37)
- [`compliance_order`](StoppingBand.lean#L15) → [`stop_iff`](StoppingBand.lean#L37)

## Repeated measurements · center_run

- [`rate_scalar`](Rate.lean#L16) → [`center_step_dual`](Contraction.lean#L12) → [`center_step`](Contraction.lean#L47) → [`center_run`](CenterRun.lean#L37)
- [`paired_cauchy`](WorkRadius.lean#L23) → [`weighted_cauchy`](Rate.lean#L37) → [`center_step_dual`](Contraction.lean#L12) → [`center_step`](Contraction.lean#L47) → [`center_run`](CenterRun.lean#L37)
- [`energy_identity`](EnergyBalance.lean#L72) → [`energy_upper`](EnergyBalance.lean#L85) → [`center_run`](CenterRun.lean#L37)

## Equality family · Pair.sharp_rate

- [`Pair.nested`](RateExample.lean#L45) → [`Pair.sharp_rate`](RateExample.lean#L136)
- [`Pair.cuts`](RateExample.lean#L75) → [`Pair.sharp_rate`](RateExample.lean#L136)
- [`Pair.saturate`](RateExample.lean#L108) → [`Pair.sharp_rate`](RateExample.lean#L136)
