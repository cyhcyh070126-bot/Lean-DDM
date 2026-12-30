# Mechanics of the interface problem

[Shear test and results](../README.md#shear-equilibrium) · [Equations and sources](../References/Elasticity.md) · [Theorem index](../References/ProofIndex.md) · [Scope of the estimates](Coverage.md)

The example uses a body in antiplane shear. An externally applied force on the common edge fixes the sign of both reactions. The same trial displacement enters each side. The Neumann solver balances the applied force minus the reaction from the other side.

## Continuum and element equations

The constitutive input is infinitesimal isotropic elasticity. The displacement field is $(0,0,w)$ with no dependence on the third coordinate. The [source passages](../References/Elasticity.md#sources-and-correspondence) distinguish the three-dimensional principle of virtual work from the antiplane reduction. The strong form is an assumption. Stress symmetry and regularity permit the work identity. The two side integrals on a matched internal edge cancel for opposite outward tractions and a common test displacement.

| Mechanical step | Hypotheses and conclusion | Lean declarations |
|---|---|---|
| Strain and work | A trace-free symmetric gradient leaves two shear stresses. Both off-diagonal copies enter the work. | [`stress`](../References/AxialShear.lean#L40), [`contraction`](../References/AxialShear.lean#L52) |
| Virtual work | The rectangle identity assumes differentiability with continuous derivatives on the closed rectangle, including those of the two stresses. Mixed boundary data fix the sign of the flux. | [`equilibrium`](../References/AxialShear.lean#L63), [`mixed_boundary`](../References/Antiplane.lean#L78), [`cancel_face`](../References/Antiplane.lean#L115) |
| Loading | Integrate a linear traction on a straight edge and a constant body source on a right triangle. | [`edge`](../References/ConsistentLoad.lean#L31), [`body`](../References/ConsistentLoad.lean#L51) |
| Element stiffness | Affine interpolation with nonzero signed legs reproduces nodal data. Constant displacements cost zero energy. | [`reproduce`](../References/Triangle.lean#L29), [`internal_force`](../References/Triangle.lean#L45), [`floating`](../References/Triangle.lean#L73) |
| Free coordinates | Test the algebraic virtual work against all variations. With a positive definite constitutive metric, definiteness of the assembled stiffness is equivalent to a trivial free strain kernel. | [`galerkin_iff`](../References/Elasticity.lean#L43), [`stiffness_pos_iff`](../References/Elasticity.lean#L54) |
| Scalar supports | With positive weights every component of the leg graph must meet a prescribed value. The statement covers each triangle in the chosen right-triangle family. | [`positive_iff`](../References/LegMesh.lean#L83), [`assembly`](../References/Triangulation.lean#L25), [`grounded`](../References/Triangulation.lean#L41) |
| Planar displacement | A continuous piecewise affine zero-strain field is rigid on a patch connected through pairs of distinct points. Two distinct fixed points eliminate it. The stiffness result also assumes the free values can be identified from the field. | [`rigid`](../References/RigidPatch.lean#L75), [`supported`](../References/RigidPatch.lean#L86), [`constrained`](../References/RigidPatch.lean#L99) |

There are two distinct levels here. The rectangle formula concerns regular fields. The finite element proof starts with the specified space and element gradients. Its stiffness identities do not require differentiability at a material interface. A global smoothness condition on the heterogeneous solution would be inappropriate.

## Condensation and load transfer

Use the [interior–trace partition](../References/Elasticity.md#condensation-with-a-load). The local variation of the reduced potential measures an assembled force, including the change of the interior displacement with the trace.

| Mechanical step | What is checked | Lean declarations |
|---|---|---|
| Partition | Identify the four stiffness blocks by splitting the strain columns. Solve the interior rows and substitute in the trace rows with both loads. | [`block_stiffness`](../References/Elasticity.lean#L70), [`discrete_condensation`](../References/Elasticity.lean#L78), [`condensation`](../DDM/Schur.lean#L101) |
| Stored energy less external work | The recovered value minimizes potential at fixed trace. The directional derivative pairs the applied variation with the residual force. | [`loaded_minimum`](../References/Elasticity.lean#L124), [`increment`](../References/ReducedWork.lean#L51), [`derivative`](../References/ReducedWork.lean#L61) |
| Nonmatching traces | Algebraic work fixes the transpose action on nodal forces. Density coefficients require the mass matrices on the two grids. | [`transfer_iff`](../References/Elasticity.lean#L28), [`density_iff`](../References/ConsistentLoad.lean#L68) |
| Relaxed iteration | The receiving side is positive definite, the other positive semidefinite. A nonempty trace has an exact convergence interval determined by the extreme energy quotients. | [`balance_system`](../References/Elasticity.lean#L177), [`nonmatching_dn`](../References/Elasticity.lean#L196) |
| Change of receiver | With two positive definite sides the energy ratios invert. Both optimal fixed steps and the exact conditions at half relaxation follow. | [`switch`](../References/Receiver.lean#L26), [`choices`](../References/Receiver.lean#L62), [`half_iff`](../References/Receiver.lean#L96), [`reverse_half`](../References/Receiver.lean#L108) |
| Eight triangles | Ground each four-cell strip, integrate the common load and solve all six equations. Uniform and antisymmetric traces give the extremal quotients. | [`positive`](../References/Strip.lean#L51), [`assembled`](../References/GlobalStrip.lean#L49), [`exact_field`](../References/GlobalStrip.lean#L75), [`two_strips`](../References/ModeRange.lean#L90) |
| Geometry and contrast | Reverse two layers of equal width. The sharp factors extend to any positive layer width and strip height and every contrast at least one. | [`role_effect`](../References/LayerOrder.lean#L73), [`switch_test`](../References/LayerOrder.lean#L102), [`errors`](../References/StripTest.lean#L76) |

The [rational assembly](../References/strip_test.py) reconstructs all local fields and compares the residual at each free node with that of the global system. It solves interpolation systems directly, independently of the closed-form element blocks used in Lean. [Units, normalization and plots](../References/Elasticity.md#reading-the-plates)

## Other boundary data and solvers

* **Overlapping subdomains.** The affine one-dimensional problem transmits values at distinct sections. Its contraction depends on the overlap. See [`overlap_iff`](../DDM/Schwarz.lean#L84) and the strip estimate [`trace_decay`](../DDM/Strips.lean#L69). The [subspace correction identity](../DDM/XZ.lean) uses an energy-space decomposition and its own projection assumptions.
* **Dual and primal formulations.** The [coarse constraints and assembly estimates](Coverage.md#a-route-to-the-dual-and-primal-interface-estimates) use their stated interpolation, left-inverse and spectral hypotheses. The exact strip calculation supplies no bound for arbitrary partitions.
* **Learned subdomain models.** A field prediction determines a reaction only after the weak-form assembly and the transfer of forces. The [shear calculation](../References/Interfaces/Coupling/Shear.md) uses a different mesh and a nonlinear material. It records the actual responses of fitted maps. [Force bounds](../References/Interfaces/ForceProofs.md) and [`certificate`](../DDM/Stopping.lean#L34) make the hypotheses on the underlying maps explicit. A successful proxy residual test alone establishes neither accuracy of the local stress nor equilibrium in the reference FE equations.

[All 16 mechanics modules](../References/elasticity_graph.csv) have separate exports of the constants used by the type and proof of each declaration. [Source editions](../References/mechanics_sources.csv) and [interpretive roles](../References/roles.csv) explain the mathematical correspondence. A citation records provenance. It never creates a Lean dependency.
