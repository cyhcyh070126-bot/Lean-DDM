# Scientific review of Lean-DDM

## Acceptance of a learned reaction

The [growth estimates](../References/Interfaces/Coupling/Bounds.md) apply to the assembled force and physical trace at a common load. For a fixed proxy, exclusion rules out simultaneous acceptance by any method held to both tolerances. It permits convergence to a biased root. An upper error bound larger than the target alone cannot show exclusion. The [order theorem](../References/Interfaces/Coupling/Path.md) supplies conditions for bracketing a crossing. Away from those conditions a single bracket may miss a second interval.

The [shear study](../References/Interfaces/Coupling/Shear.md) uses the same stored coefficients for trajectory checks and enclosures. The [restart estimate](../References/Interfaces/Coupling/Restart.md) measures error relative to the observed physical correction. Its scalar extremizers establish necessity over a class of maps. An individual mesh may admit a longer restart. The [experimental protocol](../References/Interfaces/Coupling/Data.md) records the finite cases, the error scales, checks on the stored witnesses and how to repeat the calculations.

## Testing the information available to the averaging rule

The [bounded-weight calculation](../References/Interfaces/Bounded.md) distinguishes three extrema. The best fixed spectral condition number permits one pair of entries throughout the solve. The reverse order permits a different pair for every real jump. The directional excess subtracts the unrestricted minimum *on that same jump* before maximizing. At half-width $1/2$, the difference between the first two values is $7/68$, whereas the third quantity has supremum $7/17$. No jump attains the latter. The coefficient $25/816$ describes the movement of a maximum after rescaling the shrinking interval of directions. It applies to signed corrections on the specified trace forms and gives no estimate for a general mesh family.

A [three-coordinate network](../References/Interfaces/Contrast.md#one-hidden-link) falsifies the assertion that the two principal dual blocks determine the optimal scalar. A [pair of four-coordinate systems](../References/Interfaces/Contrast.md#four-visible-blocks) also keeps both primal blocks fixed. The independent implementation compares full preconditioned eigenvalues with jump quotients, including at the individual and common optima. The [upper bound](../References/Interfaces/DualPrimal.lean#L3286) allows an informed matrix competitor, and the [matching lower bound](../References/Interfaces/DualPrimal.lean#L3314) already holds with informed scalars. The factor compares spectral condition numbers for a fixed primal space. Translating it into a wall-clock speedup, a GMRES bound or a statement about matrix-valued deluxe scaling would require additional evidence.

The single-jump characterization has an [operator orthogonality precedent](../References/Interfaces/ScalingSources.md#one-active-direction). The two-network lower bound answers a different question about data access. Its Lean proof and its historical priority are separate matters.

## Two ways a comparison can fail

A spectral rate depends on the [unit of iteration](../References/TwoPass.md). The four-point Poisson witness rules out using the paired norm product as a general bound per parallel RAS update. The proof of the paired estimate remains valid. The [Newton test](../References/RestrictedNewton.md) shows why small relative residuals of the linear solves alone cannot imply equality of full and reduced corrections. These are mathematical tests under explicit assumptions. Neither measures the runtime of a particular code.

## Selection after sampling

The [two power estimates](../References/PowerTests.md) share a sample stream for one fixed bounded linear map. Their convergence is an iterated limit. It supplies neither a finite training budget nor a guarantee after reusing those draws to select the map. The [uniform alternative](../References/ProbeCoverage.md) assumes a directional cover and proves that the same event works for every bounded linear map. Applications must establish coverage or a lower bound on every target cell mass. The [transmission example](../References/ModeBudget.md) also requires independent scalar modes and global Lipschitz defect bounds. None of these results certifies a fitted neural solver in this repository.

[Overview](../README.md) · [Theorem statements](../Verification/Proofs.csv) · [Verification](../Verification/README.md) · [Reading index](../References/reading.json) · [DOI register](../References/doi_registry.csv)

## Adaptive measurements

For [the two adaptive results](../Supplements/Probes/Adaptive.md), the load is fixed and known. Each plan branches on full dual vectors. The energy output is a function of the transcript. The proof constructs an indistinguishable pair for every plan, then uses an intermediate system for the energy lower bound. The extra dimension supplies an unused spectral direction. Multiplication by the unknown stiffness is the only operation counted. The [literature comparisons](../Supplements/Probes/Sources.md#conjugate-gradients-and-inverse-quadratic-forms) include polynomial approximation, information-based complexity, first-order methods and the distinction between worst-case and instance guarantees.

## Single reaction audit

The [source review](../Supplements/Probes/Sources.md) compares the information model with symmetric interpolation, shorted forms, energy loss, reciprocal approximation and FE coupling. Three quantifier checks are critical.

- The full operator interval can contain dense matrices. Any upper bound carries over to a contained FE family. Attainment need not carry over.
- [Optimal direction](../Supplements/Probes/OneQuery.lean#L92) concerns one predetermined displacement, one fixed load, a full exact response and proportional bounds. The [contraction](../Supplements/Probes/Contraction.lean#L47) also holds for nonproportional bounds. It makes no claim of optimality for that wider setting.
- The [five fits](../Experiments/ReactionBounds/README.md) use the same geometry and material change. They measure training variability. They cannot estimate a probability of failure under new materials. The exact nominal control also fails, so the results cannot attribute the failures to training. A reference solve is used to assess error and is excluded from the decision rule.

The older tables below concern the archived proof and reference sets. The [additional declaration register](../Supplements/Probes/claims.csv) and [source links](../Supplements/Probes/Sources.md) are reviewed separately.

## Error quantities controlled by stopping tests

An update, a residual and a field error answer different questions. An implementable stopping rule needs an error bound for the reported quantity with constants that can be evaluated in the intended setting. A reference solution can diagnose a failure even when the same test would be unavailable in production.

| Claim | Evidence | Limitation |
| --- | --- | --- |
| A trace change can bound two harmonic fields. | [Stopping.certificate](../DDM/Stopping.lean#L34) propagates a pointwise trace bound through a geometric series. | Sequential exact Dirichlet solves on two rectangles. The bound deteriorates with overlap. |
| An arbitrarily small change can coexist with an order-one error. | [Thin.false_stop](../DDM/Thin.lean#L89) chooses a positive overlap for any specified finite sweep and tolerance. | The geometry varies. Each constructed run converges. |
| A balanced FE solution can differ from a fixed point of an approximate iteration. | [Interface.fixed_iff](../DDM/Interface.lean#L46) identifies the imbalance at that point. [Pair.rejected_fixed_point](../DDM/Pair.lean#L35) exhibits a rational example. | Existence and convergence to a learned fixed point are separate questions. |
| A relative defect check gives energy convergence. | [MatrixEnergy.converge](../DDM/MatrixEnergy.lean#L166) permits history-dependent defects. [Refresh.cached_limit](../DDM/Refresh.lean#L101) treats a certified cache. | The check needs the true defect or a proved upper bound, a spectral bound and a suitable relaxation. |
| A fixed-grid learned iteration can settle with an appreciable true residual. | [Five refits on twelve loads](../Experiments/TraceAudit/README.md) and [the three-dimensional example](../Supplements/Refinement/README.md#finite-element-residual-at-the-coupled-fixed-point). | These are floating-point measurements at a finite budget, specific to the recorded operators. |

### The sign, the norm and the denominator

On a real finite trace space put $A=N+D$, $r=Ax-(b+c)$ and $Az=b+c$. The outward residuals are $Nx-b$ and $Dx-c$. Write $\delta$ for the error **added** to the second reaction. With $N$ positive definite and $\omega\ne 0$,

```math
\begin{aligned} v&=N^{-1}(r+\delta),\\[7pt] x^+&=x-\omega v,\\[7pt]
x^+&=x\ \Longleftrightarrow\ r=-\delta. \end{aligned}
```

A learned fixed point can therefore be exactly stationary and unbalanced. For instance, in [the scalar example](../DDM/Bar.lean#L193), the exact root is $1/4$, the biased point is $1/5$ and its true residual is $-1/5$. An exact secant solve of a biased affine problem also retains the bias [in the original residual](../DDM/Acceleration.lean#L79).

Let $D\succeq 0$, $A\preceq\Lambda N$, $\Lambda\ge1$, $\eta\ge0$ and $\omega>0$. Write $Q_M(y)=y^\top M y$, $e=x-z$ and $t=N^{-1}\delta$. The [acceptance test](../DDM/MatrixEnergy.lean#L141) is $Q_N(t)\le\eta^2Q_N(v)$. Its right side uses the **proposed** correction. With $N(v-t)=Ae$, one obtains

```math
\begin{aligned} &Q_A(e-\omega v)\\[7pt]
&\quad=Q_A(e)-2\omega v^\top N(v-t)\\[7pt]
&\qquad+\omega^2 Q_A(v)\\[7pt]
&\quad\le Q_A(e)\\[7pt]
&\qquad-\omega[2(1-\eta)-\omega\Lambda]Q_N(v),\\[7pt]
&Q_A(e)\le Q_N(v-t)\\[7pt] &\qquad\le(1+\eta)^2Q_N(v). \end{aligned}
```

For $\omega\Lambda<2(1-\eta)$ the resulting squared-energy factor is at most

```math
1-\frac{\omega[2(1-\eta)-\omega\Lambda]}{(1+\eta)^2}.
```

See [the comparison](../DDM/MatrixEnergy.lean#L64), [the single step](../DDM/MatrixEnergy.lean#L156) and [the limit](../DDM/MatrixEnergy.lean#L166). On the matched mesh $N=D$, $\Lambda=2$ and $\omega=\eta=1/4$ give 0.84. The bound applies to the ratio of squared energy norms for nonzero initial error.

**Why the threshold is strict.** For $0\le\eta<1$, take $D=(\Lambda-1)N$, zero loads and $\delta=\eta\Lambda Nx/(1-\eta)$. Then $t=\eta v$ passes with equality. The step multiplies $x$ by $1-\omega\Lambda/(1-\eta)$. At equality in the step restriction this is $-1$. Above equality its magnitude exceeds one. [The obstruction](../DDM/MatrixEnergy.lean#L259) concerns a guarantee over the whole class. Individual problems may permit a larger step.

The [true residual test](../DDM/Guard.lean#L45) requires a lower bound $`\langle x-z,F(x)-F(z)\rangle\ge\alpha\|x-z\|^2`$ with $\alpha>0$ and $F(z)=0$. It gives $`\alpha\|x-z\|\le\|F(x)\|`$ in the coordinate norm. Enumerate each free coordinate once for the Euclidean norm. An interior error bound additionally requires a stable lift or a local solve certificate. A mesh-independent estimate requires constants uniform in the mesh family.

## Reproduction results

| Study | Replay and comparison | Interpretation |
| --- | --- | --- |
| Poisson | [Independent tridiagonal solves](../Verification/check_poisson.py) recomputed 714 sweeps in 19 histories. All first crossings agree. | The discrete solution defines the iteration error. Changing a Robin parameter, load spectrum or overlap law can change the ranking. |
| Learned homogeneous reaction | [Sparse P1 assembly and refits](../Experiments/TraceAudit/study.py) checked every value and decision in [504 rows](figures/matched.csv) within the stated tolerances. | At the original load, the first strict $10^{-8}$ change occurs at update 27 in the maximum norm and 29 in the Euclidean norm. Dividing the latter by the known reference norm gives 27. |
| Linear control | All five full-column-rank designs recover the homogeneous matrix to numerical precision. [The 192 runs](../Experiments/TraceAudit/runs.csv) include 12 FE baselines and 60 runs for each of three alternatives. | A full linear fit is an appropriate comparator for these linear, noiseless labels. The network error at zero is nonzero, so small inputs deserve separate tests. The new mode loads are exploratory. |
| Nonmatching spring networks | [Two load directions and four policies](../Verification/check_mechanics.py) reproduced the trace shifts of 2.402% and 3.534% with the wrong transfer. Selective refresh used 16 versus 18 exact calls forward and 13 versus 15 in reverse. | $P^\top$ acts on integrated nodal forces. A density represented in a different trace basis also needs its integration or mass map. |
| Plane strain | Three fits and five policies. The face map has rank four and the weak reaction map rank six. The guarded IQN runs took 9, 10 and 10 updates, each with three left FE calls. | The [rank obstruction](../Supplements/Reactions/README.md#a-trace-mode-that-edge-averaging-misses) is specific to this mesh and transfer. A field check may incur an additional local solve. |
| Nonlinear interior lift | [9,072 recorded trajectories](../Supplements/Atlas/nonlinear.csv) and [paired comparison](../Verification/check_results.py). Suite C has four fits × eight directions × three amplitudes × three tolerances. The two compared policies save 390 local Newton calls in aggregate, with savings of 98, 97, 98 and 97 per fit. | Repeated uses of a fit or load are dependent. The hybrid loses on 60 pairs, including a higher total at the smallest amplitude. Counts exclude training and residual evaluation. No population confidence interval or wall-clock speedup follows. |
| P2 tube | [External input procedure](../Supplements/Refinement/README.md#reproduce-this-study) and [history checker](../Verification/check_tube.py). All 144 records agree, including update zero for each route. | A reference-normalized trace defect can be small despite substantial FE force imbalance. A finite excursion at relaxation 0.2 does not establish divergence. |

### What the nonlinear comparison isolates

The constrained readout suppresses the linear part of the learned correction. Its effect is easiest to see by keeping the Picard step fixed. In the [stored trajectories](../Supplements/Atlas/nonlinear.csv), match on seed, material strength, load direction, amplitude and acceptance threshold. Every row below covers the same 288 combinations.

| Policy | Trace updates | Local Newton calls | Newton linear systems | Final refreshes | Median online time for 288 trajectories |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two Picard steps | 2,244 | 952 | 1,816 | 124 | 411 ms |
| Network and one Picard step | 2,244 | 567 | 947 | 44 | 281 ms |
| Constrained network and one Picard step | 2,244 | 562 | 945 | 107 | 292 ms |

The two hybrids differ by five calls and two linear systems. The constrained version uses fewer calls on 11 pairs, the same number on 271 and more on six. It refreshes at termination more often. The much larger difference against two Picard steps combines the change of predictor and the change in correction count.

The [five timing repetitions](../Supplements/Atlas/timing.csv) give ranges of 220–412 ms and 212–475 ms for the unconstrained and constrained hybrids. The four data generation and paired fitting runs together took 1.02 s. These timings come from the earlier Windows CPU study. They exclude reference solves, diagnostic checks and mesh preparation. The paired **counts** were rechecked. A time advantage between the hybrids cannot be inferred from these measurements.

The following standard-library check uses the files in this revision. Run from the repository root.

```python
from collections import Counter
from pathlib import Path
from statistics import median
import csv

root = Path("Supplements/Atlas")
def read_table(name):
    with (root / name).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))

cases = read_table("nonlinear.csv")
times = read_table("timing.csv")
keys = ("seed", "strength", "load", "amplitude", "eta")
metrics = ("updates", "local_solves", "newton_systems", "final_refresh")
counts = {}
for name, expected in [("picard2", [2244, 952, 1816, 124]),
                       ("hybrid", [2244, 567, 947, 44]),
                       ("cubic_hybrid", [2244, 562, 945, 107])]:
    rows = [x for x in cases if 625 <= int(x["seed"]) <= 628 and x["policy"] == name]
    assert {float(x["strength"]) for x in rows} == {.45}
    counts[name] = {tuple(r[k] for k in keys): int(r["local_solves"]) for r in rows}
    assert len(rows) == len(counts[name]) == 288
    assert [sum(int(x[k]) for x in rows) for k in metrics] == expected
    elapsed = [int(x["elapsed_ns"])/1e6 for x in times if x["policy"] == name]
    assert len(elapsed) == 5
    print(name, round(median(elapsed)), "ms")

for baseline, expected in [("picard2", (192, 36, 60)), ("hybrid", (11, 271, 6))]:
    a, b = counts[baseline], counts["cubic_hybrid"]
    assert a.keys() == b.keys()
    paired = Counter((a[k] > b[k]) - (a[k] < b[k]) for k in a)
    assert tuple(paired[k] for k in [1, 0, -1]) == expected
```

### The tube experiment

The public input revision is [c912947b9d9f2d143494ee281e9e367567b8a6fc](https://github.com/Centrum-IntelliPhysics/Time-Marching-Non-overlapping-Neural-operator-FE-Coupling/tree/c912947b9d9f2d143494ee281e9e367567b8a6fc/Non_overlapping_cylinder_3D). The local replay used Python 3.13, NumPy 2.3.5, SciPy 1.16.3, Numba 0.62.1 and PyAMG 5.4.1. We checked these Git blob identifiers before rerunning the P2 nodal tie.

| Input | Git blob |
| --- | --- |
| `Tube_inner.msh` | `487d1c7e7a28888babe3ec769f6045deffef892c` |
| `Tube_outer.msh` | `297c2d35aa500aeb16703f3f50d18ac46573925a` |
| `DeepONet_3D_tube_r_2.pkl` | `5593a377eec78125aaf60acca5fcd3cc4581ea55` |

The 882,928-component reference took 119 linear iterations to a relative residual of $9.25\times10^{-11}$. The reference force imbalance was $2.65\times10^{-9}$. At this reference trace the learned force discrepancy was 0.18751 with the implemented normal orientation and 1.98988 with the sign reversed. The nodal tie pairs 15,741 positions, but the opposite diagonals produce different trace interpolants. A [mortar calculation](../Supplements/Refinement/README.md#the-two-interface-meshes) is a separate experiment.

| Quantity | Definition | Relaxation 0.1 | IQN-ILS, depth 8 |
| --- | --- | ---: | ---: |
| Updates | First fixed-point residual below $10^{-7}$ | 118 | 24 |
| Fixed-point residual | $`\Vert T(x)-x\Vert_2/\Vert x_*\Vert_2`$ | 9.46e−8 | 7.13e−8 |
| Trace error | $`\Vert x-x_*\Vert_2/\Vert x_*\Vert_2`$ | 2.094% | 2.094% |
| FE imbalance | $`\Vert f_i(x)+f_o(x)\Vert_2/\Vert f_i(x_*)\Vert_2`$ | 23.16164% | 23.16169% |

Here $`x_*`$ is the tied FE trace, $T$ returns the outer displacement and $f_i,f_o$ are the two outward FE reactions recomputed at the **same** iterate. The network predicts displacement. The implementation differentiates it at fixed branch input, computes stress and integrates traction. This test uses a published checkpoint without training it again. IQN changes the route to a small fixed-point residual. Neither run meets a force balance tolerance of 1%.

### A diagnostic without the joined solve

The [second tube experiment](TubeBalance.md) uses only the current trace and two local Dirichlet solves per sample. The relative trace defect and FE force imbalance move in opposite directions from updates 6 to 24 of IQN-ILS. The denominator of the force ratio changes, so the two experiments report different percentages. The new run checks both the normalized and unscaled discrepancies.

## Literature and scope

### Classical results and qualifications

An apparent discrepancy in Dirichlet–Neumann relaxation comes from the argument carrying the weight. [Gander, Section 2.2, p. 12](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=12) weights the previous trace. [Dubois and Gander, manuscript Section 4, p. 26](https://unige.ch/~gander/Preprints/DuboisGander_OSMDiscontCoeff.pdf#page=26) weight the new trace in the two-half-plane model. Their [Theorem 11](https://unige.ch/~gander/Preprints/DuboisGander_OSMDiscontCoeff.pdf#page=27) gives the optimal parameter for each orientation. The [journal article](https://link.springer.com/article/10.1007/s11075-014-9884-2) lists Gander first. The [translation to the Lean formula](Blueprint/Origins.md#one-interval-and-two-weight-conventions) explains why a single exact trace update can require a further sweep for the fields. The [modal comparison](Blueprint/Origins.md#independent-modes-and-robin-transmission) separates this result from optimization of a Robin reflection.

| Source and location | Comparison with the formalization |
| --- | --- |
| [Schwarz (1870), printed pp. 275–280](https://www.e-rara.ch/download/pdf/29398852.pdf#page=6) and [Lions (1988), pp. 4–5](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf) | The original alternating boundary construction and the later projection formulation motivate separate arguments. The [rectangle](../DDM/Rectangle.lean#L96) uses its own barrier. The [disk and square](Proofs.md#schwarz-on-a-disk-and-a-square) have their own symmetry hypotheses. |
| [Céa (1964)](https://doi.org/10.5802/aif.181) and [Toselli & Widlund, Chapter 2, Assumption 2.2](https://doi.org/10.1007/b137868) | [Céa’s bound](../DDM/Projection.lean#L36) assumes both variational equations and membership of the trial solution. [Stable splitting](../DDM/Stable.lean#L16) bounds a sum of **squared** norms by $`C\Vert x\Vert^2`$. If a source uses $C_0^2$, translate $C=C_0^2$. |
| [Xu (1992), Section 4.1, pp. 591–593](https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12), [DOI](https://doi.org/10.1137/1034116) | Theorem 4.1 concerns the condition number for (3.6). The scan labels $B$ “SSC” in the theorem sentence. We follow the summed operator in (3.6) and Algorithm 3.1 to identify the parallel update. Corollary 4.2 concerns Algorithm 3.1. Theorem 4.4 gives product estimate (4.8) for Algorithm 3.3. [Many.parallel_bound](../DDM/Many.lean#L61) uses weight $1/m$ and gives $1-1/(Cm)$ for the squared error. [Many.sequential_bound](../DDM/Many.lean#L140) has $1-1/(Cmn)$ for $m$ distinct spaces in a list of length $n$. These counting arguments give conservative constants. |
| [Xu & Zikatanov (2002)](https://doi.org/10.1090/S0894-0347-02-00398-3) and [Zhang (2023), Corollary 4.21](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130) | In [XZ.identity](../DDM/XZ.lean#L333) the recursive split projects the remainder after removing the current component. This is the strict tail $i>j$ in (4.21). Including the current term would give the alternative cost (4.22). The exact identity here assumes a nontrivial Hilbert space and full algebraic sum. |
| [Bauschke, Deutsch & Hundal (2007), Section 4](https://arxiv.org/pdf/0710.2387#page=12) and [Ciaramella & Gander (2018), Theorem 2.6](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=11) | The [failed decomposition](../DDM/Obstruction.lean#L144) concerns an intermediate argument. The convergence dichotomy survives. [Closed sum](../DDM/ClosedSum.lean#L68) uses the bounded decomposition criterion on the sum itself. Full-space stability additionally needs coverage. |
| [Ghosh, Theorem 5.3, (5.13)–(5.15)](https://arxiv.org/pdf/2610.13793#page=13) | The truncated spherical kernel uses an odd cutoff and a restricted radius for positivity. Its hypotheses do not follow from the maximum principle on a rectangle. |
| [Gander on optimized transmission](https://doi.org/10.1137/S0036142903425409) and [Bjørstad & Widlund on substructuring](https://doi.org/10.1137/0723075) | [Robin minimax](../DDM/Modes.lean#L83) concerns uncoupled real impedances. [Sharp D–N](../DDM/SharpDN.lean#L269) instead uses the receiving matrix and the generalized spectrum. Their optimal parameters have different meanings. |

### Two questions about published proofs

**Unit eigenvalues.** In [Mandel & Sousedík, assumptions (3)–(7)](https://arxiv.org/pdf/0708.4031#page=3), the averaging operator projects onto the assembled space and the jump map is onto. Its right inverse gives the complementary projection. [Theorem 4.2(b)](https://arxiv.org/pdf/0708.4031#page=8) orders the multiplicities of the eigenvalue one. In the finite real matrix formulation, let $p$ be the assembled dimension and $d$ the number of independent jumps. The [characteristic-polynomial identity](Proofs.md?plain=1#L2206) gives

```math
m_{\mathrm{FETI\text{-}DP}}(1)-m_{\mathrm{BDDC}}(1)=d-p.
```

Thus the proposed ordering needs $d\le p$ in this abstraction. The [three-coordinate example](Proofs.md?plain=1#L2268) has $A=I_3$, projection onto the first axis, and two remaining jump coordinates. The unit multiplicities are two and one. The [equivalence](Proofs.md?plain=1#L2230) leaves the nonunit comparison intact. This check concerns the cited preprint and its stated abstract hypotheses. It does not decide a particular mesh, a different edition or the scope of [Brenner & Sung (2007)](https://doi.org/10.1016/j.cma.2006.03.012). No priority claim is made.

**Restricted Krylov columns.** Compare [Chaouqui et al., proof of Theorem 3.4](https://arxiv.org/pdf/2103.16999v1#page=8) and [the journal proof of Theorem 3](https://doi.org/10.1007/s11075-022-01255-5). Restriction can change the norm of a basis vector as the [four-node example](../Supplements/Atlas/RestrictedBasis.lean#L43) shows. The [parametrization argument](../Supplements/Atlas/RestrictedBasis.lean#L55) uses equality of ranges to compare the minima. The [edition comparison](../Supplements/Atlas/TransferSources.md) specifies the residual representation that remains an assumption.

### Stopping, acceleration and learned subdomains

| Topic | Evidence and boundary of the comparison |
| --- | --- |
| Error norm | [Jiránek et al.](https://doi.org/10.1137/08073706X), [Rey, Rey & Gosselet, Theorem 1, (17)](https://arxiv.org/pdf/1312.4505#page=10) and [Ali Hassan et al.](https://doi.org/10.1515/cmam-2018-0010) discuss algebraic and discretization contributions. The [nonoverlapping estimate](https://doi.org/10.1016/j.cma.2013.12.001) and the mixed Robin criterion use additional reconstruction information. A fixed-mesh residual in this repository bounds a discrete error under its stated hypotheses. |
| Residual used in least squares | [Degroote et al., Section 4, (11a,b)–(15)](https://backoffice.biblio.ugent.be/download/940207/940246#page=10) use residual differences and output differences. Compare the [journal record](https://doi.org/10.1016/j.compstruc.2009.12.006) and [Haelterman et al.](https://doi.org/10.1137/090750354). [The scalar identity](../DDM/Acceleration.lean#L45) needs a nonzero residual difference. [The history analysis](../DDM/Multisecant.lean) keeps current and stored defects separate. Neither establishes unrestricted multicolumn convergence. |
| Convexity assumptions | The [2017 solid mechanics paper](https://doi.org/10.1016/j.cma.2017.02.006) has a [corrigendum](https://doi.org/10.1016/j.cma.2017.10.031). The [authors’ notice](https://www.sandia.gov/research/publications/details/corrigendum-to-the-schwarz-alternating-method-in-solid-mechanics-comput-met-2017-12-06/) dates to 2017 and reports that the strict convexity assumption in Theorem 1 was relaxed. The correction has a 2019 issue date. Consult the corrected hypotheses for any nonlinear extension. [Transient dynamics](https://doi.org/10.1002/nme.6982) adds time integration. |
| Training target | [Lu et al.](https://doi.org/10.1038/s42256-021-00302-5) provide the branch–trunk architecture. [Klawonn, Lanser & Weber](https://doi.org/10.1007/s44207-024-00003-y) survey several roles for learning. Here the 31-node predictor learns a supervised reaction map. The tube checkpoint predicts displacement. The nonlinear lift predicts interior corrections. These tasks have different output norms and training sets. |
| Transmission data | [Wang et al., overlapping Algorithm 1](https://arxiv.org/html/2504.11383v1), [journal](https://doi.org/10.1016/j.cma.2025.118319), exchange displacement. The [nonoverlapping algorithm](https://arxiv.org/html/2606.08796v2#S2.SS3) mixes stress in (26) and measures both local displacement increments in (27). Its [journal record](https://doi.org/10.1016/j.cma.2026.119365) has a 2027 issue year. The 2026 preprint supplies the section numbers. The present trace loop uses a different stopping quantity. |
| Related models | [Moore et al., Section 5](https://arxiv.org/html/2409.01433#S5) study overlapping operator inference for heat flow. [Wentland et al.](https://arxiv.org/html/2410.04668#S5) use sensors in finite-volume coupling. [Rodriguez et al.](https://arxiv.org/html/2509.12228#S5) compare transmission choices for waves. [Tezaur et al.](https://doi.org/10.1002/nme.70408) address operator inference. These comparisons identify model assumptions to test. They do not validate the present network or certify a new mesh. |

## Bibliographic records

The historical citation graph has 513 normalized records after the [five documented identifier reconciliations](../References/Identifiers.md). Its 644 distinct citation pairs come from 40 seeds. The [395 reference fields without DOI links](../References/Unlinked.md) remain visible. The [DOI register](../References/doi_registry.csv) combines these 513 normalized records with 291 distinct DOI resolver links outside Markdown code fences, giving 615 identifiers after deduplication. The register includes generated reading lists. Its size measures metadata coverage.

The check recorded the resolver identifier, returned DOI, title, issue year when present, retrieval date, page paths and publisher update relationships. Crossref supplied the journal metadata. DataCite supplied the [Schwarz facsimile record](https://doi.org/10.3931/e-rara-119443). Normalized titles match the historical records. A title match cannot establish that the cited result supports a mathematical step.

- The original [DtN coarse space paper](https://doi.org/10.1016/j.cam.2014.03.031) has a [2015 addendum](https://doi.org/10.1016/j.cam.2015.04.031). This flags the edition for review before using that construction. No conclusion about its detailed changes follows from the metadata alone.
- The update for [Li et al.](https://doi.org/10.1371/journal.pcbi.1013550) points to the same identifier with a new version. It is one bibliographic work. This application is peripheral to the proof chain.
- The [Vierendeels chapter](https://doi.org/10.1007/3-540-34596-5_1) now has issued year 2006. The [PML chapter](https://doi.org/10.1007/978-3-540-34469-8_21) still has no Crossref issued year in the lookup. [Zschiedrich’s publication list](https://zib.de/members/zschiedrich) records 2007, volume 55, pp. 205–212. The original snapshot is preserved.

The [reading index](../References/reading.json) distinguishes specific passages, abstracts, background and code. Fingerprints and page counts were checked for **23 PDFs and one PostScript file**. The [Mathlib index](../References/mathlib.csv) gives 37 declarations or constructors across 18 source files at the pinned revision. In particular, the [quadratic completion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L382) is in `Hermitian.lean`. A chapter title or an import path alone is insufficient to locate this declaration.

## Scope of the formal statements

The [statement register](../Verification/Proofs.csv) includes 457 core and 1,647 supplementary source locations classified by Lean as theorems. These include one instance and four projections of proof fields. All 457 core statements have a formula, hypotheses and a proof note. Of the 381 individual source relationships, 50 identify a direct library use in the proof body. Other relations include independent derivations, specializations, comparisons and proof tools. The other 76 core records retain their module backgrounds in the export. The [derivation tables](Blueprint/Origins.md) trace all 76 individually, with 77 direct proof references to source-located core theorems. Seven rows compare formulas in specific passages, 56 describe local derivations and 13 describe steps in constructed examples. These are editorial judgements. The replay checks membership, locations and edges. The [combined audit](../References/ClaimAudit.md) joins individual supplementary comparisons to the chapter bibliographies. It also covers the 245 later reaction-study locations, including nine additional projections. See [the row for each source location](../References/coverage.csv). The full Lean types take precedence over summaries. The 3,527 kernel theorem entries include generated declarations, so that count cannot stand for 3,527 separately sourced mathematical results.

The [supplementary index](../References/by_file.csv) identifies the source locations in each chapter. The [Schur review](../References/SchurAudit.md) distinguishes the two weight conventions and checks the optimal coefficient across the curvature family. The [reflected mesh calculation](../References/Interfaces/Mesh.md) uses the weight on the left side of the common edge. Its condition number compares discrete interface eigenvalues for proportional local forms.

The FE experiments report error relative to a monolithic discrete solution, under the stated material parameters, training sets and solver tolerances. The nonlinear diffusion examples use their own constitutive assumptions. Estimates relative to a continuum solution also require a discretization error bound.

[Reproduction commands](../Verification/README.md) · [Literature survey](LiteratureSurvey.md) · [Theory guide](ROADMAP.md)
