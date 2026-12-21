# Proof paths for the reaction measurements

[Chapter](README.md) · [Statements and axiom lists](claims.csv) · [Direct references](edges.csv)

Each step below is present in the elaborated body of the next declaration. The first item is the prerequisite. The last is the result. These are selected shortest paths. The verifier tests every displayed step and keeps generated helpers in the export. Type-only references remain in the edge table.

## Momentum from measured columns · Game.Momentum.implements

- [`Game.Momentum.output`](../../Supplements/Probes/MomentumPlan.lean#L31) → [`Game.Momentum.implements`](../../Supplements/Probes/MomentumPlan.lean#L49)
- [`Game.Momentum.make_scale`](../../Supplements/Probes/MomentumScale.lean#L23) → [`Game.Momentum.solver`](../../Supplements/Probes/MomentumRun.lean#L52) → [`Game.Momentum.implements`](../../Supplements/Probes/MomentumPlan.lean#L49)
- [`Game.Momentum.contractions`](../../Supplements/Probes/MomentumScale.lean#L38) → [`Game.Momentum.solver`](../../Supplements/Probes/MomentumRun.lean#L52) → [`Game.Momentum.implements`](../../Supplements/Probes/MomentumPlan.lean#L49)
- [`Game.Momentum.rotate`](../../Supplements/Probes/MomentumIdentity.lean#L18) → [`Game.Momentum.propagate`](../../Supplements/Probes/MomentumIdentity.lean#L31) → [`Game.Momentum.solver`](../../Supplements/Probes/MomentumRun.lean#L52) → [`Game.Momentum.implements`](../../Supplements/Probes/MomentumPlan.lean#L49)
- [`Game.Momentum.init_track`](../../Supplements/Probes/MomentumIdentity.lean#L65) → [`Game.Momentum.solver`](../../Supplements/Probes/MomentumRun.lean#L52) → [`Game.Momentum.implements`](../../Supplements/Probes/MomentumPlan.lean#L49)
- [`Game.Momentum.cost_init`](../../Supplements/Probes/MomentumRun.lean#L14) → [`Game.Momentum.solver`](../../Supplements/Probes/MomentumRun.lean#L52) → [`Game.Momentum.implements`](../../Supplements/Probes/MomentumPlan.lean#L49)

## Minimax compliance width · Game.adaptive_width

- [`Game.simulated`](../../Supplements/Probes/GameTree.lean#L35) → [`Game.Split.hidePair`](../../Supplements/Probes/GameLower.lean#L34) → [`Game.adverse`](../../Supplements/Probes/GameLower.lean#L61) → [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_width`](../../Supplements/Probes/GameOptimal.lean#L59)
- [`Game.Step.squares`](../../Supplements/Probes/GameStep.lean#L46) → [`Game.Split.extend`](../../Supplements/Probes/GameLift.lean#L31) → [`Game.Split.hidePair`](../../Supplements/Probes/GameLower.lean#L34) → [`Game.adverse`](../../Supplements/Probes/GameLower.lean#L61) → [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_width`](../../Supplements/Probes/GameOptimal.lean#L59)
- [`Game.Split.lift`](../../Supplements/Probes/GameLift.lean#L63) → [`Game.Split.hidePair`](../../Supplements/Probes/GameLower.lean#L34) → [`Game.adverse`](../../Supplements/Probes/GameLower.lean#L61) → [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_width`](../../Supplements/Probes/GameOptimal.lean#L59)
- [`Game.enough`](../../Supplements/Probes/GameSpace.lean#L86) → [`Game.adverse`](../../Supplements/Probes/GameLower.lean#L61) → [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_width`](../../Supplements/Probes/GameOptimal.lean#L59)
- [`Game.first_step`](../../Supplements/Probes/GameStep.lean#L21) → [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_width`](../../Supplements/Probes/GameOptimal.lean#L59)
- [`Game.later_step`](../../Supplements/Probes/GameStep.lean#L31) → [`Game.adverse`](../../Supplements/Probes/GameLower.lean#L61) → [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_width`](../../Supplements/Probes/GameOptimal.lean#L59)
- [`center_step`](../../Supplements/Probes/Contraction.lean#L47) → [`after_center`](../../Supplements/Probes/Contraction.lean#L72) → [`Game.upper_strategy`](../../Supplements/Probes/GameTree.lean#L48) → [`Game.upper_width`](../../Supplements/Probes/GameOptimal.lean#L49) → [`Game.adaptive_width`](../../Supplements/Probes/GameOptimal.lean#L59)

## Minimax energy recovery · Game.adaptive_energy

- [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_energy`](../../Supplements/Probes/GameEnergy.lean#L99)
- [`Game.between`](../../Supplements/Probes/GameEnergy.lean#L17) → [`Game.lower_recovery`](../../Supplements/Probes/GameEnergy.lean#L71) → [`Game.adaptive_energy`](../../Supplements/Probes/GameEnergy.lean#L99)
- [`Game.upper_recovery`](../../Supplements/Probes/GameEnergy.lean#L30) → [`Game.adaptive_energy`](../../Supplements/Probes/GameEnergy.lean#L99)
- [`Game.Split.unused`](../../Supplements/Probes/GameSlack.lean#L36) → [`Game.Split.hidePair`](../../Supplements/Probes/GameLower.lean#L34) → [`Game.adverse`](../../Supplements/Probes/GameLower.lean#L61) → [`Game.lower_strategy`](../../Supplements/Probes/GameOptimal.lean#L29) → [`Game.adaptive_energy`](../../Supplements/Probes/GameEnergy.lean#L99)
- [`minimax_energy`](../../Supplements/Probes/EnergyMinimax.lean#L29) → [`Game.lower_recovery`](../../Supplements/Probes/GameEnergy.lean#L71) → [`Game.adaptive_energy`](../../Supplements/Probes/GameEnergy.lean#L99)

## Optimal directions · One.optimal_iff

- [`One.hidden`](../../Supplements/Probes/ProbePlane.lean#L32) → [`One.lower`](../../Supplements/Probes/OneQuery.lean#L42) → [`One.optimal_iff`](../../Supplements/Probes/OneQuery.lean#L92)
- [`One.exact_separation`](../../Supplements/Probes/OneLower.lean#L42) → [`One.plane_lower`](../../Supplements/Probes/OneLower.lean#L55) → [`One.lower`](../../Supplements/Probes/OneQuery.lean#L42) → [`One.optimal_iff`](../../Supplements/Probes/OneQuery.lean#L92)
- [`center_step`](../../Supplements/Probes/Contraction.lean#L47) → [`after_center`](../../Supplements/Probes/Contraction.lean#L72) → [`One.resolves_center`](../../Supplements/Probes/OneQuery.lean#L15) → [`One.on_ray`](../../Supplements/Probes/OneQuery.lean#L29) → [`One.optimal_iff`](../../Supplements/Probes/OneQuery.lean#L92)
- [`Pair.saturate`](../../Supplements/Probes/RateExample.lean#L108) → [`One.plane_lower`](../../Supplements/Probes/OneLower.lean#L55) → [`One.lower`](../../Supplements/Probes/OneQuery.lean#L42) → [`One.optimal_iff`](../../Supplements/Probes/OneQuery.lean#L92)

## Optimal directions · One.one_query

- [`One.plane_solution`](../../Supplements/Probes/HiddenPair.lean#L76) → [`One.plane_lower`](../../Supplements/Probes/OneLower.lean#L55) → [`One.lower`](../../Supplements/Probes/OneQuery.lean#L42) → [`One.one_query`](../../Supplements/Probes/OneQuery.lean#L81)
- [`after_center`](../../Supplements/Probes/Contraction.lean#L72) → [`One.resolves_center`](../../Supplements/Probes/OneQuery.lean#L15) → [`One.on_ray`](../../Supplements/Probes/OneQuery.lean#L29) → [`One.one_query`](../../Supplements/Probes/OneQuery.lean#L81)

## Full stiffness · full_minimax

- [`DDM.Schur.condensation`](../../DDM/Schur.lean#L101) → [`block_trace`](../../Supplements/Probes/FullSchur.lean#L23) → [`block_interval`](../../Supplements/Probes/FullSchur.lean#L45) → [`full_minimax`](../../Supplements/Probes/FullSchur.lean#L53)
- [`DDM.Schur.minimum`](../../DDM/Schur.lean#L52) → [`schur_order`](../../Supplements/Probes/MatrixMinimax.lean#L50) → [`schur_minimax`](../../Supplements/Probes/MatrixMinimax.lean#L76) → [`full_minimax`](../../Supplements/Probes/FullSchur.lean#L53)
- [`DDM.SharpDN.extrema`](../../DDM/SharpDN.lean#L34) → [`attained`](../../Supplements/Probes/MatrixMinimax.lean#L12) → [`schur_minimax`](../../Supplements/Probes/MatrixMinimax.lean#L76) → [`full_minimax`](../../Supplements/Probes/FullSchur.lean#L53)
- [`project`](../../Supplements/Probes/Compression.lean#L29) → [`lift_below`](../../Supplements/Probes/Compression.lean#L75) → [`compress_interval`](../../Supplements/Probes/Compression.lean#L93) → [`trace_interval`](../../Supplements/Probes/TraceInterval.lean#L66) → [`block_interval`](../../Supplements/Probes/FullSchur.lean#L45) → [`full_minimax`](../../Supplements/Probes/FullSchur.lean#L53)
- [`energy_identity`](../../Supplements/Probes/EnergyBalance.lean#L72) → [`energy_adversary`](../../Supplements/Probes/EnergyWitness.lean#L95) → [`minimax_energy`](../../Supplements/Probes/EnergyMinimax.lean#L29) → [`matrix_energy`](../../Supplements/Probes/MatrixMinimax.lean#L31) → [`schur_minimax`](../../Supplements/Probes/MatrixMinimax.lean#L76) → [`full_minimax`](../../Supplements/Probes/FullSchur.lean#L53)
- [`extremizer`](../../Supplements/Probes/EnergyWitness.lean#L46) → [`energy_adversary`](../../Supplements/Probes/EnergyWitness.lean#L95) → [`minimax_energy`](../../Supplements/Probes/EnergyMinimax.lean#L29) → [`matrix_energy`](../../Supplements/Probes/MatrixMinimax.lean#L31) → [`schur_minimax`](../../Supplements/Probes/MatrixMinimax.lean#L76) → [`full_minimax`](../../Supplements/Probes/FullSchur.lean#L53)

## Minimax trace · conditional_energy

- [`condition_exact`](../../Supplements/Probes/ReactionData.lean#L101) → [`conditional_energy`](../../Supplements/Probes/EnergyMinimax.lean#L52)
- [`energy_identity`](../../Supplements/Probes/EnergyBalance.lean#L72) → [`energy_adversary`](../../Supplements/Probes/EnergyWitness.lean#L95) → [`minimax_energy`](../../Supplements/Probes/EnergyMinimax.lean#L29) → [`conditional_energy`](../../Supplements/Probes/EnergyMinimax.lean#L52)

## Fixed schedules · no_adaptive_gain

- [`work_extremes`](../../Supplements/Probes/WorkRadius.lean#L89) → [`guarantee_iff`](../../Supplements/Probes/WorkRadius.lean#L111) → [`predict_iff`](../../Supplements/Probes/ProbePolicy.lean#L36) → [`fixed_iff`](../../Supplements/Probes/ProbePolicy.lean#L63) → [`no_adaptive_gain`](../../Supplements/Probes/ProbePolicy.lean#L120)
- [`worst_mono`](../../Supplements/Probes/ProbePolicy.lean#L21) → [`fixed_iff`](../../Supplements/Probes/ProbePolicy.lean#L63) → [`no_adaptive_gain`](../../Supplements/Probes/ProbePolicy.lean#L120)

## Nonmatching interfaces · network_trial

- [`work_extremes`](../../Supplements/Probes/WorkRadius.lean#L89) → [`realize_support`](../../Supplements/Probes/LocalAssembly.lean#L58) → [`network_trial`](../../Supplements/Probes/LocalAssembly.lean#L69)
- [`paired_cauchy`](../../Supplements/Probes/WorkRadius.lean#L23) → [`Fits.work`](../../Supplements/Probes/WorkRadius.lean#L32) → [`simultaneous`](../../Supplements/Probes/LocalAssembly.lean#L51) → [`network_trial`](../../Supplements/Probes/LocalAssembly.lean#L69)

## Auxiliary solve · matched_trial

- [`extremizer`](../../Supplements/Probes/EnergyWitness.lean#L46) → [`matched_trial`](../../Supplements/Probes/TrialBound.lean#L69)

## Stopping after a trial · stop_iff

- [`posterior`](../../Supplements/Probes/ReactionData.lean#L65) → [`stop_iff`](../../Supplements/Probes/StoppingBand.lean#L37)
- [`compliance_order`](../../Supplements/Probes/StoppingBand.lean#L15) → [`stop_iff`](../../Supplements/Probes/StoppingBand.lean#L37)

## Repeated measurements · center_run

- [`rate_scalar`](../../Supplements/Probes/Rate.lean#L16) → [`center_step_dual`](../../Supplements/Probes/Contraction.lean#L12) → [`center_step`](../../Supplements/Probes/Contraction.lean#L47) → [`center_run`](../../Supplements/Probes/CenterRun.lean#L37)
- [`paired_cauchy`](../../Supplements/Probes/WorkRadius.lean#L23) → [`weighted_cauchy`](../../Supplements/Probes/Rate.lean#L37) → [`center_step_dual`](../../Supplements/Probes/Contraction.lean#L12) → [`center_step`](../../Supplements/Probes/Contraction.lean#L47) → [`center_run`](../../Supplements/Probes/CenterRun.lean#L37)
- [`energy_identity`](../../Supplements/Probes/EnergyBalance.lean#L72) → [`energy_upper`](../../Supplements/Probes/EnergyBalance.lean#L85) → [`center_run`](../../Supplements/Probes/CenterRun.lean#L37)

## Equality family · Pair.sharp_rate

- [`Pair.nested`](../../Supplements/Probes/RateExample.lean#L45) → [`Pair.sharp_rate`](../../Supplements/Probes/RateExample.lean#L136)
- [`Pair.cuts`](../../Supplements/Probes/RateExample.lean#L75) → [`Pair.sharp_rate`](../../Supplements/Probes/RateExample.lean#L136)
- [`Pair.saturate`](../../Supplements/Probes/RateExample.lean#L108) → [`Pair.sharp_rate`](../../Supplements/Probes/RateExample.lean#L136)
