# Schur residual estimates and their range of validity

[Source audit](ClaimAudit.md) · [125 proof locations](schur_steps.csv) · [Four-piece model](../Supplements/Schur/README.md) · [Lean extension](SchurCeiling.lean)

## A question left by the fixed-parameter calculation

The [four-piece result](../Supplements/Schur/README.md?plain=1#L1746) characterizes the optimal constant for a **fixed** nonnegative curvature penalty $k$. Can an arbitrarily large penalty make the residual bound arbitrarily strong?

Keep the original eight springs of stiffness two, two fixed ends and the energy term $k(a-2b+c)^2$ on three equally spaced trace coordinates. Let $p,q$ be the unscaled equilibrium residuals and $E^2$ the quadratic energy error. Write $U(k,s)$ for the assertion that all trials at stiffness $k$ satisfy $s E^2\le \lVert p\rVert_2^2+\lVert q\rVert_2^2$. For every $s>0$, [`feasible_iff`](SchurCeiling.lean#L69) gives

```math
\bigl(\exists k\ge 0,\ U(k,s)\bigr)\iff s<4-\sqrt{40/3}.
```

The ceiling is approximately 0.3485162833. Each admissible coefficient must work with a single stiffness for all trials. The numerical value depends on the chosen mesh, spring stiffnesses and units.

### Derivation

Use [the gap test](../Supplements/Schur/README.md?plain=1#L1668) for $0<s\le2$. Write

```math
\begin{aligned} r&=\frac{s}{4-s},\quad b=1+r,\\[7pt]
m&=2(1-r)-s-\frac{4b}{3},\\[7pt]
a&=3k+\frac{4b}{3},\\[7pt] d&=\frac{2b^2}{9}. \end{aligned}
```

The substitution gives $a>0$, $d>0$ and reduces the gap to $\sqrt{a^2+d}-(a+m)$. Thus any successful test has $m>0$. Conversely, if $m>0$ choose $k=d/(6m)$. Then $2am+m^2\ge 6km=d$, so the test passes. The sign test simplifies to

```math
\begin{aligned} 3(4-s)m&=3s^2-24s+8\\[7pt] &=3\left((4-s)^2-40/3\right). \end{aligned}
```

Since $4-s$ is positive, the smaller root $4-\sqrt{40/3}$ is the strict threshold. For $s>2$ use the existing [unique root](../Supplements/Schur/README.md?plain=1#L1733) and [optimality theorem](../Supplements/Schur/README.md?plain=1#L1746) to rule out feasibility. In particular **no finite penalty attains this ceiling**. At any optimal root the squared inequality is an equality with $m>0$. A strictly larger penalty increases $a$ and makes the gap strictly negative there, so the unique optimal root strictly increases.

## An independent stiffness check

Assemble eight springs in physical node order with both ends fixed. Write $A$ for the resulting eight-by-seven difference matrix and $v=(0,1,0,-2,0,1,0)^\top$. Then $K_k=2A^\top A+kvv^\top$. The discrete energy in this convention is $u^\top K_k u$ without a factor of one half, and the squared residual is $u^\top K_k^2 u$. Diagonalizing the positive definite matrix identifies the best constant with its smallest eigenvalue. With $\chi(s,k)=\det(sI-K_k)$, [a separate symbolic assembly](check_chain.py) gives

```math
\begin{aligned} \frac{\partial\chi}{\partial k} &=-2(s-4)^2(s^2-8s+8)\\[7pt]
&\quad{}\times (3s^2-24s+8). \end{aligned}
```

The last factor recovers the polynomial in the gap calculation. At the proposed ceiling the characteristic polynomial equals $1024\sqrt{30}/81$ for every $k$. The nonzero value excludes equality. That observation by itself does not identify a limiting eigenvalue. The constructive argument above establishes feasibility below the ceiling. For $k=1$, all leading principal minors of $K_1-\ell I$ are positive at the lower endpoint of the [previously computed rational bracket](../Supplements/Schur/README.md#one-stopping-constant-from-the-stiffness). The determinant is negative at its upper endpoint. Both signs are checked with exact rational arithmetic.

## From static condensation to an error certificate

For interior block $A_i\succ0$, coupling block $B_i$ and trace block $D_i$, let $z_i$ be the restricted trace and $u_i$ the proposed interior. Put $p_i=A_i u_i+B_i z_i-f_i$, and let $g_i$ be the prescribed boundary load. Substitution, without imposing equilibrium, gives

```math
\begin{aligned} &B_i^\top u_i+D_i z_i-g_i\\[7pt]
&\quad=(D_i-B_i^\top A_i^{-1}B_i)z_i\\[7pt]
&\qquad-(g_i-B_i^\top A_i^{-1}f_i)\\[7pt]
&\qquad+B_i^\top A_i^{-1}p_i . \end{aligned}
```

This is the reason for [the defect term](../Supplements/Schur/README.md?plain=1#L266). Assemble the last term with transpose restrictions and subtract it from the measured reaction before treating the latter as a condensed residual. If the assembled Schur matrix is singular, check load compatibility on its kernel before asking for a solution. If a positive anchor removes the kernel, the inverse can control the trace error. A small reaction alone does not control $p_i$.

The [sharp two-weight test](../Supplements/Schur/README.md?plain=1#L673) has two directions. A square completion suffices for the upper bound. Necessity also uses [realizability of the residual pair](../Supplements/Schur/README.md?plain=1#L635). The [shared-weight construction](../Supplements/Schur/README.md?plain=1#L1396) first compares each piece, retaining signed diagonals. Absolute values **after** assembly can hide opposite off-diagonal signs. In the general case a failed row test excludes that particular certificate. It does not establish that the physical system is indefinite.

## Sources and limits of the comparison

The source keys below identify the texts used for a comparison, including contrasts. A group with no external passage is traced by its algebra or construction. See the [edition fingerprints](schur_sources.csv) and the [original bibliography](../Supplements/Schur/README.md#relation-to-earlier-work).

| Key | Source | Passage | Role |
|---|---|---|---|
| G | [Gallier (2019)](https://www.cis.upenn.edu/~jean/schur-comp.pdf#page=4) | Proposition 2.2 on p. 4 and Theorem 4.3 on p. 12 | The definite leading block permits ordinary elimination. Singular elimination would also require a range condition. |
| P | [Parret-Fréaud et al. (2012)](https://arxiv.org/pdf/1208.6385#page=7) | Equations (12)–(14), pp. 7–8 | Match the local stiffness blocks and condensed load before summing. |
| R | [Rey, Gosselet and Rey (2015)](https://arxiv.org/pdf/1502.02887#page=7) | SolveD and SolveN, pp. 7–8 | Prescribed interface displacements yield a reaction after a local solve. Our bulk defect accounts for a local equation left unsolved. |
| V | [Rey, Gosselet and Rey (2016)](https://arxiv.org/pdf/1606.06662#page=7) | Theorem 2 and (41)–(43) | The continuum lower bound separates sources of error using admissible fields. The fixed-matrix energy split alone gives no discretization bound. |
| H | [Ali Hassan et al. (2018 manuscript)](https://www.math.univ-paris13.fr/~japhet/Preprints/HAL-01529532v2.pdf#page=25) | Section 6.1.1, printed p. 24 | The mixed formulation compares an iteration estimator with a discretization estimator. It does not prescribe the stopping constant of this spring chain. |
| K | [Kraus and Repin (2021)](https://arxiv.org/pdf/2111.07706#page=16) | Theorem 3.1, equation (40) | The functional upper bound for elliptic problems uses an approximate flux and domain constants beyond a discrete residual. |
| B | [Boman et al. (2005)](https://www.cs.tau.ac.il/research/doron.chen/Pubs/factorwidth.pdf#page=4) | Lemma 5, Definitions 6–7 and Theorems 8–9, pp. 242–243 | Their comparison matrix takes absolute diagonal entries. Signed diagonal entries are essential in our lower test. The factor-width characterization is not an output here. |
| Y | [Yang, Cheung and Hu (2020)](https://arxiv.org/pdf/2001.10485v4#page=3) | Section 3.4.2, Theorem 1 and Lemma 1 | A positive first eigenvector aligns the discs of a graph metric matrix. The shared scaling construction does not assume a single connected graph. |

We also searched for rank-one spectral updates, Gershgorin scaling, residual weights and domain decomposition stopping rules. General results on rank-one updates motivate the independent matrix calculation. These searches do not establish novelty of the endpoint formula.

## All 125 source locations

The [line register](schur_steps.csv) contains one row per theorem from the two embedded modules. Each row points to exactly one of these 24 groups. The source keys give reading context for a group. Only a source passage that matches a specific claim should be cited as the origin of that claim. These records are a separate classification and do not inflate the [individual comparison count](ClaimAudit.md).

| Group | Source lines | Role | Context | Argument |
|---|---|---|---|---|
| A | [219–242](../Supplements/Schur/README.md?plain=1#L219-L242) | block identity | G P | Eliminate the invertible interior, split the quadratic form and identify the zero-energy case. |
| B | [266–266](../Supplements/Schur/README.md?plain=1#L266-L266) | local deduction | P R | Retain the otherwise discarded bulk residual when computing the reaction. |
| C | [281–323](../Supplements/Schur/README.md?plain=1#L281-L323) | linear algebra | G | Move restrictions to their transpose and distinguish compatibility from positive definiteness. |
| D | [328–361](../Supplements/Schur/README.md?plain=1#L328-L361) | local inequality | — | Complete a square in the weighted metric and record the equality case needed for sharpness. |
| E | [410–433](../Supplements/Schur/README.md?plain=1#L410-L433) | assembly | P R | Sum corrected contributions, recover the private values and compare solution sets. |
| F | [448–511](../Supplements/Schur/README.md?plain=1#L448-L511) | nullspace argument | G | Use nonnegative local energies to characterize zero modes. Test work against their lifts before asserting uniqueness. |
| G | [542–580](../Supplements/Schur/README.md?plain=1#L542-L580) | discrete error identity | R V K | Split the energy of an arbitrary trial. The inverse certificate needs an anchored trace and a corrected reaction. |
| H | [603–673](../Supplements/Schur/README.md?plain=1#L603-L673) | local equivalence | — | Bound cross work, then realize prescribed residuals to prove the reverse direction of the two-weight test. |
| I | [679–689](../Supplements/Schur/README.md?plain=1#L679-L689) | local bound | H | Convert the bulk cost into a residual estimate with local weights. The comparison source uses a different stopping goal. |
| J | [701–758](../Supplements/Schur/README.md?plain=1#L701-L758) | worked example | — | Eliminate the three-piece chain, exhibit hidden interior error and check the endpoints of the admissible region. |
| K | [770–794](../Supplements/Schur/README.md?plain=1#L770-L794) | block identity | G | Complete the tilted quadratic form to recover the equivalent sparse test. |
| L | [824–896](../Supplements/Schur/README.md?plain=1#L824-L896) | local sufficient condition | B Y | Pair off-diagonals by weighted squares, sum over pieces and restore the shared correction. |
| M | [910–915](../Supplements/Schur/README.md?plain=1#L910-L915) | obstruction | B | Comparison preserves row bounds. Failure of the comparison test alone does not rule out positivity for general signs. |
| N | [954–1030](../Supplements/Schur/README.md?plain=1#L954-L1030) | worked example | — | Check panel symmetry, the four-piece stiffness and the earlier pair of sufficient residual weights. |
| O | [1053–1101](../Supplements/Schur/README.md?plain=1#L1053-L1101) | sharp example | — | Use the extremizing trace and the energy identity to identify the endpoint for the original unit-penalty case. |
| P | [1147–1233](../Supplements/Schur/README.md?plain=1#L1147-L1233) | constructive argument | B Y | Produce a strictly positive scaling by a masked solve and null vectors, allowing singular or disconnected systems. |
| Q | [1247–1350](../Supplements/Schur/README.md?plain=1#L1247-L1350) | assembly | B | Preserve the signed diagonal and take negative absolute values before assembly. Translate shared scaling back to row bounds. |
| R | [1368–1396](../Supplements/Schur/README.md?plain=1#L1368-L1396) | local equivalence | B Y | Test positivity of the assembled comparison matrix and synchronize a feasible target. |
| S | [1404–1452](../Supplements/Schur/README.md?plain=1#L1404-L1452) | conditional equivalence | B | Use the assumed signs before identifying the row test with the energy budget. Track shared terms separately. |
| T | [1470–1510](../Supplements/Schur/README.md?plain=1#L1470-L1510) | model identification | — | Identify the coefficient only for this family, normalize the three-node stencil and distribute the panel weights. |
| U | [1538–1601](../Supplements/Schur/README.md?plain=1#L1538-L1601) | sharp example | — | Solve the positive ratio equation, restore the shared square and attain equality in the residual test. |
| V | [1616–1668](../Supplements/Schur/README.md?plain=1#L1616-L1668) | family equivalence | — | Prove definiteness and match the two coefficients to obtain the gap test on the interval up to two. |
| W | [1678–1746](../Supplements/Schur/README.md?plain=1#L1678-L1746) | root argument | — | Use monotonicity, continuity and endpoint signs for a fixed penalty. The model-specific optimum is a unique root. |
| X | [1764–1827](../Supplements/Schur/README.md?plain=1#L1764-L1827) | computational certificate | — | Return to the original endpoint and prove rational bracketing and the bisection certificate. |

## What is checked

[SchurCeiling.lean](SchurCeiling.lean) imports `Scaling` extracted from the existing supplement. The proof uses `uniform_iff`, `unique_root` and `optimal` to characterize the attainable constants. The strict improvement argument invokes `gap_mono`. The [direct proof references](schur_graph.csv) include generated helpers. The new eight explicit theorems are a separate companion to the existing visualization. The characteristic polynomial and matrix sign tests above are independent SymPy checks. They are outside the Lean argument.

Run from the repository root after building the pinned core. The symbolic calculation uses SymPy 1.14.0.

```sh
python References/check_schur_notes.py
lake env python References/check_schur.py
python References/check_chain.py
```

The notes check accepts `--pdf-map FILE` with a private JSON mapping of the eight edition keys to local paths. The proof check re-extracts and verifies the original source hashes, compiles the two imported modules and the new module, runs `leanchecker` on each, and compares the exported dependencies. The mathematical reading of a source remains a human-reviewable judgment.
