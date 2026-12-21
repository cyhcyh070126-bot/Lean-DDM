# Lean-DDM figures

[Home](../README.md) · [Proofs and derivations](../Proofs.md) · [3D films](../Visualization/README.md) · [Figure scripts](../Experiments/Figures/README.md)

Choose a figure to open it at full resolution. The last column links to the model, proof or computation that gives the figure its meaning. All numerical comparisons depend on the stated mesh, load and stopping criterion.

## Numerical records

[Six experiments with results](../README.md#numerical-experiments) · [Harmonic sweeps](../Experiments/Figures/overlap.csv) · [Seven-node reaction fits](../Supplements/Stopping/runs.csv) · [Nonlinear field predictions](../Supplements/Atlas/nonlinear.csv)

The following CSV files contain numerical histories for the figures. Errors are in the units of the field unless marked relative. A blank cell means that the quantity does not apply or was not evaluated.

| Data | Rows | How to read the records |
|---|---:|---|
| [Poisson sweeps](../assets/readme/poisson.csv) | 714 | One row per completed sweep. Group by cells per unit length, solution, method and overlap rule. The last row of each run is the first with maximum iteration error at most 1e−8. |
| [Fixed-grid DeepONet](../assets/readme/matched.csv) | 504 | One FE–FE baseline and five pairs of direct and guarded runs, including update zero. The baseline has no seed. `next_reaction` gives the choice for the next update. |
| [Quarter tube, P2](../assets/readme/tube_p2.csv) | 144 | The two converged runs in the figure, both starting at update zero. The FE imbalance is measured only at exit. The [relaxation 0.2 excursion](../Supplements/Refinement/README.md#does-the-fixed-point-satisfy-the-fe-equations) is a separate run. |
| [Tube without a reference solution](TubeBalance.md#measured-values) | 12 | Five IQN-ILS and seven relaxation samples. Imbalance uses the sum of the current reaction norms. |

**Poisson.** The [discrete sine expansion](../Proofs.md#when-the-sweep-counts-change) gives the error history. `max_discretization_error` compares the full FE solution with the analytical solution at mesh nodes. `max_iteration_error` compares the reconstruction with the full FE solution. The overlap rule is blank for the two methods with a single interface. [Field comparison](../assets/readme/comparison.png) · [Mesh and frequency tests](../assets/readme/stress.png)

**Learned reactions.** The [five-fit experiment](../Proofs.md#five-training-runs-and-two-stopping-decisions) uses the original Poisson mesh and load. `residual_bound` is the product of the infinity norms of the inverse interface matrix and the FE residual. The relative FE residual and increment use Euclidean norms, normalized by the interface load and reference trace respectively. The increment starts at update one. [Fields](../assets/readme/matched.png) · [Decisions](../assets/readme/decisions.png)

**Tube.** The [P2 comparison](../Supplements/Refinement/README.md#a-three-dimensional-checkpoint-test) uses a published checkpoint. Both the fixed-point residual and trace error use the norm of the tied FE trace as denominator. The last column divides the norm of the sum of the FE reactions by the norm of the reference inner reaction. The CSV contains measurements from Lean-DDM. The original model and meshes remain with their authors. [Tube sections and curves](../Supplements/Refinement/tube.svg) · [Numerical replay](../Supplements/Refinement/README.md#numerical-replay)

## Proof graphs

<p align="center">
  <a href="../assets/readme/proof-graph.pdf" title="Open the vector PDF">
    <picture>
      <source media="(max-width: 680px)" srcset="../assets/readme/proof-graph-mobile.png">
      <img src="../assets/readme/proof-graph.png" width="900" alt="A single Lean dependency graph with 18 labels. The Poisson equation and Schur complement appear at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p>

**Read from bottom to top.** The highlighted chain crosses 18 modules. Each connection groups references between two modules. The short branches ending in dots attach individual theorem records to the module that contains them. To inspect an actual sequence of proof steps, follow a [path through proof terms](../Supplements/Atlas/Paths.md).

| View | Open | What it shows |
|---|---|---|
| Static proof graph | [**Vector PDF**](../assets/readme/proof-graph.pdf?raw=1) · [Desktop](../assets/readme/proof-graph.png) · [Phone](../assets/readme/proof-graph-mobile.png) | [18 theory labels and their Lean sources](../Visualization/README.md#theory-labels) |
| Animated vector graph | [Desktop](../assets/readme/proof-graph.svg) · [Phone](../assets/readme/proof-graph-mobile.svg) | The graph turns once every 16 seconds. Its 18 labels follow the highlighted modules. |
| WebP previews | [Desktop](../Visualization/media/proof-graph.webp) · [Phone](../Visualization/media/proof-graph-mobile.webp) | One 10-second turn at 20 fps. The graph above shows the front view. |
| Single rotating graph | [60 fps film](../Visualization/media/proof-graph.mp4?raw=1) · [Interactive HTML](../Visualization/proof-graph.html?raw=1) | All 18 labels follow their modules vertically as the graph turns. Open the downloaded HTML file and select a label or a point to read the Lean excerpt. |
| Two layouts | [Desktop](../Visualization/media/orbit.webp) · [Phone](../Visualization/media/orbit-mobile.webp) · [GIF](../Visualization/media/orbit.gif) · [60 fps film](../Visualization/media/orbit.mp4) | Two layouts of the same 154 modules |
| Labeled 3D views | [Tree](../Visualization/media/dendrite-3d.mp4) · [Fibers](../Visualization/media/fibers-3d.mp4) | [Growth in dependency order](../Visualization/README.md#the-same-proofs-in-three-dimensions) |
| Paper figure | [SVG](../Visualization/schwarz.svg) · [Film](../Visualization/media/dendrite.mp4) | [Module dependencies and theorem tips](../Visualization/README.md#reading-the-graph) |
| Guided tour | [Overview](../Visualization/media/detail.mp4) · [Close-ups](../Visualization/media/travel.mp4) · [Formulas](../Visualization/media/cinema.mp4) | [Eight Lean declarations](../Visualization/README.md#eight-results-in-the-close-ups) |
| Interactive 3D | [Save the explorer](../Visualization/explorer.html?raw=1) | [Search by name, then follow definitions and proofs](../Supplements/Atlas/README.md#how-to-audit-a-claim) |
| Original core | [Module tree](../Visualization/Website/atlas.svg) · [Core explorer](../Visualization/Website/index.html?raw=1) | [Imports in the original 51 modules](GRAPH_SPEC.md) |

The [vector PDF](../assets/readme/proof-graph.pdf) preserves the curves and embeds all 18 labels as searchable text. To reproduce the figure, follow the [setup instructions](../Visualization/README.md#reproduce-the-animations) in `Animations`. Run `node poster.cjs` for the PNGs or `python poster_pdf.py` for the PDF. Both use the same [graph and layout checks](../Visualization/poster.cjs).

## The first exchange

[![Exact signed errors for two overlapping intervals and for a rod split at one interface.](../Experiments/Figures/first_exchange.svg)](../README.md#the-model)

Start with a unit trace error. In (a) evaluate the solid line at $b$, then the dashed line at $a$. In (b) the two values at $c$ are the imposed trace error and the raw return. The diamond is the value after relaxation. [Derivation](../README.md#the-model) · [Exact fractions and plotting script](../Experiments/Figures/first_exchange.py) · [Guided proofs](Foundations.md)

## One global solution and three decompositions

[![The left and right subdomain solutions and the blended field after 1, 4 and 24 sweeps.](../assets/readme/schwarz.png)](../Proofs.md#overlapping-schwarz-transfers-two-dirichlet-traces)

The vertical lines in the local fields mark where a neighbor samples the trace. The two lines in the last row enclose the blending region.

| Question | Figures | Derivation or data |
|---|---|---|
| What is the reference problem? | [Mesh, load response and flux](../assets/readme/reference.png) | [Poisson equation and quadrature](../Proofs.md#one-poisson-problem-on-a-common-mesh) |
| How closely does each reconstruction match the reference? | [Fields and errors](../assets/readme/comparison.png) | [Global comparison](../Proofs.md#three-reconstructions-against-one-global-solve) |
| What crosses the cut? | [Overlapping fields](../assets/readme/schwarz.png) · [Trace and reaction](../assets/readme/transmission.png) | [Schur equation](../Proofs.md#dirichletneumann-reduces-the-interface-imbalance) |
| Why does the fastest method change? | [Mode decay](../assets/readme/rates.png) · [Resolution and loading](../assets/readme/stress.png) | [Frequency test](../Proofs.md#a-small-change-in-the-solution-reverses-the-ranking) |
| Can a learned reaction replace the left solve? | [Fields at update 27](../assets/readme/matched.png) · [Acceptance decisions](../assets/readme/decisions.png) | [Fixed-grid DeepONet](../Proofs.md#a-learned-reaction-on-the-same-poisson-problem) |

## Convergence and stopping

[![The two local error fields and their measured maxima for two physical overlap widths.](../Visualization/media/sweeps.gif)](../Visualization/README.md#two-overlap-widths)

In this harmonic benchmark the two runs use the same grid and different overlaps. The wider overlap first meets the local error threshold at index 12, the narrower at index 24. The index starts at zero. The Poisson comparison above counts completed sweeps and measures the error of a blended field.

| Question | Figures | Derivation or data |
|---|---|---|
| How does overlap affect the error? | [Four widths](../Experiments/Figures/overlap.svg) · [PNG](../Experiments/Figures/overlap.png) · [Two in motion](../Visualization/media/sweeps.gif) | [279 pairs of local solves](../Experiments/Figures/overlap.csv) |
| Can the trace change be small too early? | [Stopping and undersampling](../Experiments/Figures/stopping.svg) · [PNG](../Experiments/Figures/stopping.png) | [Harmonic construction](../Proofs.md#the-first-harmonic-mode-exposes-premature-stopping) |
| What controls the relaxation parameter? | [Two rods and a change of norm](../Experiments/Figures/relaxation.svg) · [PNG](../Experiments/Figures/relaxation.png) | [Exact examples](../Experiments/Figures/README.md#3-two-kinds-of-relaxation) |
| Can two fixed spaces converge arbitrarily slowly? | [Projection rates](../Experiments/Figures/projections.svg) · [PNG](../Experiments/Figures/projections.png) | [Plane mixtures](../Proofs.md#two-fixed-spaces-admit-arbitrarily-slow-orbits) |
| Do full and restricted GMRES choose the same step? | [Step ratios](../Experiments/Figures/transfer.svg) · [PNG](../Experiments/Figures/transfer.png) | [775 rational comparisons](../Supplements/Atlas/overlap.csv) |
| Does an exact trace determine the interior? | [Two reconstructions](../Experiments/Figures/fields.svg) · [PNG](../Experiments/Figures/fields.png) | [Recovery and perturbation](../Supplements/Atlas/Reconstruction.md) |

## Local solvers, nonmatching meshes and elasticity

| Question | Figures | Derivation or data |
|---|---|---|
| What controls a displacement or a stress output? | [Equilibrated fields](../Supplements/Equilibration/elasticity.svg) · [Correction spaces](../Supplements/Acceleration/checks.svg) | [Elasticity](../Supplements/Equilibration/README.md) · [Acceleration](../Supplements/Acceleration/README.md) |
| When can the local iterations stop? | [Local PCG](../Supplements/Inexact/stopping.svg) · [Step comparison](../Supplements/Inexact/comparison.svg) | [Inexact corrections](../Supplements/Inexact/README.md) |
| Which residuals should be corrected? | [Budgets](../Supplements/Defects/budgets.svg) · [Directions](../Supplements/Defects/directions.svg) | [Output error](../Supplements/Defects/README.md) |
| Can a nonmatching interface hide a mode? | [Geometry](../Supplements/Interfaces/grid.svg) · [Invisible mode](../Supplements/Interfaces/visibility.svg) · [Selective repair](../Supplements/Interfaces/traces.svg) | [Nonlinear strips](../Supplements/Interfaces/README.md) |
| How far does a local mesh change reach? | [Changed cells](../Supplements/Localization/locality.svg) · [Four patterns](../Supplements/Refinement/patterns.svg) | [Local elimination](../Supplements/Localization/README.md) |
| What survives refinement? | [Opposite diagonals](../Supplements/Refinement/crossed.svg) · [Transmission rates](../Supplements/Refinement/rates.svg) | [Quadratic traces](../Supplements/Refinement/README.md#what-goes-wrong-on-opposite-diagonals) |

## Learned fields and reactions

[![Reference displacement, coupled field, pointwise error and convergence histories for a three-dimensional tube.](../Supplements/Refinement/tube.svg)](../Supplements/Refinement/README.md#a-three-dimensional-checkpoint-test)

In this tube test the fixed-point residual falls below $10^{-7}$ while the relative trace error remains above 2%. The finite element reference supplies a separate accuracy check.

| Prediction | Figures | Derivation or data |
|---|---|---|
| Nodal reaction | [Residuals](../Experiments/traces.svg) · [Four coupling rules](../Experiments/Figures/learned.svg) · [PNG](../Experiments/Figures/learned.png) | [Training](../Experiments/README.md) · [Ten fits](../Supplements/Stopping/README.md) |
| Stress and traction | [Displacement fields](../Supplements/Reactions/fields.svg) · [Stopping tests](../Supplements/Reactions/stopping.svg) | [Assembly and residual bounds](../Supplements/Reactions/README.md) |
| Interior displacement | [Strip fields](../Supplements/Refinement/strips.svg) · [Solver effort](../Supplements/Refinement/effort.svg) | [Training and reference checks](../Supplements/Refinement/README.md#a-trained-interior-solver) |
| Three-dimensional tube | [Quadratic FE and DeepONet](../Supplements/Refinement/tube.svg) | [Published checkpoint test](../Supplements/Refinement/README.md#a-three-dimensional-checkpoint-test) |
| Tube equilibrium at matched updates | [Trace defect and force imbalance](../assets/readme/tube-balance.svg) | [Data, local FE check and plotting code](TubeBalance.md) |
| Nonlinear correction | [Fields, errors and local solves](../Supplements/Atlas/nonlinear.svg) | [Full study](../Supplements/Atlas/NonlinearLift.md) · [Trajectories](../Supplements/Atlas/nonlinear.csv) |

[Rebuild the numerical figures](../Experiments/Figures/README.md) · [Rebuild the animations](../Visualization/README.md#reproduce-the-animations) · [Return to Lean-DDM](../README.md)
