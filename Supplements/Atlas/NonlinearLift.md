# A nonlinear subdomain with a verifiable field prediction

[Main theorem](NonlinearLift.lean#L261) · [Small-load theorem](SmallLoad.lean#L85) · [Proof dependencies](Paths.md) · [Experiment](nonlinear.py) · [Raw results](nonlinear.csv) · [Checks](verification.txt)

In the initial nonlinear tests the supervised field map required 846 local solves, its linearization required 1,587 and two Picard iterations required 688. On a separate set of loads the trained field followed by one physical correction reduced the total number of solves relative to two Picard iterations. At the lowest amplitude, the two Picard iterations required fewer solves. The convergence theorem applies to any predictor satisfying the measured acceptance test.

<p align="center"><a href="nonlinear.svg"><picture><source media="(max-width: 680px)" srcset="nonlinear-mobile.svg"><img src="nonlinear.svg" width="1080" alt="Whole-domain finite element solution, hybrid reconstruction and nodal error. The two hybrids coincide on one trajectory. The bars give total local Newton calls for 96 runs at each amplitude."></picture></a></p>

**Fig. 1.** *Panels (a)–(c)* show the global reference, the constrained network with one Picard correction and their absolute nodal difference. The dashed line marks the interface. The two displacement panels share a symmetric color scale. The error scale in (c) is in units of $10^{-8}$. P1 nodal values are shown on the actual triangulation. *Panel (d)* follows the same run, with seed 625, random direction 0, amplitude 0.65 and $\eta=0.075$ in suite C. The maximum nodal difference is $5.82\times10^{-8}$. *Panel (d)* uses concentric circles because the two hybrids request the same Newton calls at every update in this run. *Panel (e)* totals 96 trajectories per method at each amplitude in that suite. Across the full set the two hybrids differ by only five calls. The [paired comparison](../../docs/ScientificReview.md#what-the-nonlinear-comparison-isolates) separates the effect of the constraint from the choice of baseline. [Matplotlib source](plot_lift.py)

## Problem and hypotheses

A fixed nonlinear reaction law generally fails to commute with linear combinations of cached responses. We test the candidate field by evaluating equilibrium at the current state.

Use the inner product of a fixed positive definite reference stiffness $K_0$ after imposing exterior constraints. Identify forces with displacements by the Riesz map $K_0^{-1}$. Let $P$ be the orthogonal projection onto the reference harmonic lift of the trace, with $I-P$ projecting onto interior functions. Equivalently, transform the interior block and its trace Schur complement separately to Euclidean coordinates. Write

```math
\begin{aligned} R(u)&=u+T(u)-f,\\[7pt] T(u)&=cG^*\chi_d(Gu),\\[7pt]
\chi_d(s)&=\frac{s^3}{d^2+s^2}. \end{aligned}
```

Here $c\ge0$, each $d_i>0$, $G$ maps to finitely many scaled strain components and has norm at most one. Its adjoint obeys the work identity and the same norm bound. The nonlinear term is confined to the left half. The right subdomain is linear. This is a scalar, componentwise strain-stiffening model.

## Derivation

For two arguments $s,t$, set $D=(d^2+s^2)(d^2+t^2)$. The secant factor $m=1-d^2(d^2-st)/D$ satisfies $\chi_d(s)-\chi_d(t)=m(s-t)$, including equal arguments. Its numerator is nonnegative. The upper bound $m\le9/8$ follows from

```math
\begin{gathered} D+8d^2(d^2-st)\\[7pt] =(st-3d^2)^2+d^2(s-t)^2. \end{gathered}
```

Summing the component inequalities and applying the work identity gives monotonicity of $T$ and a Lipschitz constant $L=9c/8$. For an equilibrium $R(z)=0$, the squared norm expansion and the triangle inequality yield

```math
\|u-z\|\le\|R(u)\|\le (1+L)\|u-z\|.
```

Accept any field satisfying $`\|(I-P)R(u)\|\le\eta\|R(u)\|`$, with $\eta\ge0$. Otherwise refresh the local Dirichlet solution at the same trace and check it again. Exact interior equilibrium automatically passes. Stop when $`\|R(u)\|\le\varepsilon`$. Otherwise choose the next trace by $Pu^+=Pu-PR(u)$. Set $q=L+\eta(1+L)<1$. For $e=u-z$, the vector $w=e-PR(u)$ satisfies

```math
\begin{gathered} w=-(T(u)-T(z))+(I-P)R(u),\\[7pt] \|w\|\le q\|e\|. \end{gathered}
```

The interior part of $w$ equals that of $e$, and its trace part equals $P(u^+-z)$. Orthogonality therefore gives

```math
\begin{gathered} \|P(u^+-z)\|^2 + (1-q^2)\|u-z\|^2\\[7pt] \le \|P(u-z)\|^2. \end{gathered}
```

Thus the next squared trace error is at most $q^2$ times the current one. The same estimate forces the accepted full-field error and residual to vanish. Every positive tolerance has a finite first hit. This argument permits a different predictor or local solve at every step. The [combined theorem](NonlinearLift.lean#L261) retains the step and admissibility conditions explicitly.


## Existence and fallback

When the energy space is complete and $L<1$, the map $u\mapsto f-T(u)$ is a contraction. Its fixed point is the unique equilibrium. For a given trace $Px$, replace the map by $u\mapsto Px+(I-P)(f-T(u))$. Orthogonal projection does not enlarge distances, so this map also has a fixed point. It has the prescribed trace and zero interior residual. The proof uses exact arithmetic. A floating-point local solve still has to satisfy the measured test before an update. The code checks it before every stop as well.


The proof uses the [scalar secant identity](NonlinearLift.lean#L14), [work and norm estimates](NonlinearLift.lean#L46), [residual bounds](NonlinearLift.lean#L78) and [one-step estimate](NonlinearLift.lean#L111). The [equilibrium](NonlinearLift.lean#L162), [local fallback](NonlinearLift.lean#L175) and [finite stop](NonlinearLift.lean#L243) follow in the same reference geometry. The smallness condition is sufficient. The argument gives no instability conclusion at or above one.

## Small loads and a constrained network

The harmonic extension accounts for the first-order response. If $d_i\ge d_0>0$, the remaining terms satisfy

```math
\begin{gathered} |\chi_{d_i}(s)|\le |s|^3/d_0^2,\\[7pt]
\|T(v)\|\le (c/d_0^2)\|v\|^3. \end{gathered}
```

The second inequality follows by bounding each $|(Gv)_i|^2$ by the squared field norm, summing squares of the components and using the assembly bound. Take a harmonic field $x=Px$ and an equilibrated field $w$ at the same trace and with no interior load. Then $w-x=-(I-P)T(w)$. By nonexpansiveness,

```math
(1-L)\|w-x\|\le\|T(x)\|\le (c/d_0^2)\|x\|^3.
```

Dividing by the trace norm and taking the limit gives zero derivative of the interior correction at the origin. The constant need not be uniform under refinement.

For a global solution, $T(0)=0$ and the residual estimate at the origin gives $`\|z\|\le\|f\|`$. Since $z-f=-T(z)$, the full deviation from the reference linear solve obeys $`\|z-f\|\le(c/d_0^2)\|f\|^3`$ without the contraction restriction when a solution is given.

Lean checks the [component estimate](SmallLoad.lean#L14), [field bound](SmallLoad.lean#L27), [prescribed-trace conclusion](SmallLoad.lean#L71) and [load bound](SmallLoad.lean#L85). The derivative statement is a consequence explained here. These inequalities motivated removing a linear skip from the predicted correction. They do not imply that this change saves any solves.

## Finite element model and field map

Two unit squares meet at $x=1$. Each square has $8\times8$ cells split along the same diagonal, with zero exterior Dirichlet data. The 105 free nodal values comprise two interiors of 49 and a shared trace of seven. Loads act only on the trace. At triangle centroids the left coefficient is $a=1.1+0.6xy$, and the right coefficient is one. For each Cartesian gradient component $e$ the left flux law is

$$
\sigma(e)=a\left(e+c\frac{e^3}{1+e^2}\right).
$$

The right flux is linear. For a left component, $d_i^2$ equals triangle area times $a$, and $(Gu)_i=d_i e_i$. The reference energy sums the squared scaled gradients of both subdomains. Dropping the right terms gives the required norm bound on $G$. Cholesky factors of the left interior stiffness and the sum of the two reference Schur complements turn the energy into Euclidean length squared. Write $u=(y,x)$ in these coordinates. The right field is its exact harmonic extension. On the left, $y$ measures the deviation from that extension and $x$ is the normalized trace. With $G=[A,H]$, the trace force in this basis includes the work of the reference harmonic extension. The update is a projected, preconditioned residual step.

Each model takes seven trace coordinates and predicts 49 interior correction coordinates. A fixed hidden layer computes 256 values $\chi_d(Hx)$. The unconstrained readout is $W_1 x+W_2\chi_d(Hx)$. Its derivative at zero is $W_1$. A second fit omits $W_1x$. Both readouts use ridge regression with penalty $10^{-6}$ and the same 1,024 supervised interior solves per fit pair. Sample directions are normalized Gaussian vectors with log-uniform amplitudes from 0.02 to 5. The network uses material features and labels from nonlinear FE solves. Training and evaluation use the same mesh, so the reported errors describe generalization to new inputs on that mesh.

For a stored pair $(a,y_a)$ each candidate uses $y_a+p(x)-p(a)$. Only a reference solve changes the anchor. The zero pair is known initially. A Picard correction at trace $x$ replaces $y$ by $-cA^T\chi_d(Ay+Hx)$. Two Picard steps start at zero. The hybrids apply one Picard correction to the network map before differencing. The physical harmonic control keeps the stored interior correction unchanged. On failure, Newton starts from the candidate and solves at the same trace. Its internal tolerance is $`3\times10^{-14}(1+\|x\|)`$. All accepted states must satisfy the relative interior test. The outer stopping threshold is $`10^{-6}\|f\|`$.

## Study sequence

The original comparison used six policies on suite A. After inspecting the results, we added the unconstrained hybrid and fixed suite B before evaluating it. The small-amplitude result in B motivated the constrained network and suite C. Earlier suites were rerun with the extra predictors. All 2,592 original records and the 5,040 records from the second comparison were unchanged on replay. The suites test new loads and fits. Each material strength has separate training data.

| Suite | Strength $c$ | Training seeds | Load directions | Normalized amplitudes |
|---|---|---|---|---|
| A | 0, 0.25, 0.5 | 617–620 | Smooth, oscillatory, point, mixed | 0.04, 0.4, 4 |
| B | 0.375 | 621–624 | Eight Gaussian directions, seed 750 | 0.08, 0.8, 3 |
| C | 0.45 | 625–628 | Eight Gaussian directions, seed 751 | 0.03, 0.65, 3.5 |

Every suite uses $\eta$ equal to 0.025, 0.075 or 0.15. The largest $q$ is 0.796875. There are 84 physical systems, 9,072 trajectories and 67,132 accepted states including the initial and final fields. A separately assembled 105-unknown Newton reference supplies the field error. At each state the code also reassembles the force in physical coordinates and checks its transform, both residual bounds and the squared error decrease with floating-point tolerances. The largest measured field error divided by the load norm was $9.282\times10^{-7}$. This is an energy measurement in the reference stiffness. A pointwise stress tolerance would require another estimate.

## Results

Each cell gives **local solves / Newton linear systems** across 288 matched trajectories. Suite A here excludes the linear control. In that control every method needed one trace update, all surrogates required zero local solves and the reference policy made one call with no Newton step. Each reference call includes the stopping test if it triggers a refresh. The counts exclude offline training, residual evaluations, direct feature computations and the independent reference checks.

| Policy | A nonlinear | B | C |
|---|---:|---:|---:|
| solve | 1,884 / 3,648 | 2,184 / 4,272 | 2,244 / 4,416 |
| harmonic | 1,560 / 3,064 | 1,976 / 3,896 | 1,988 / 3,960 |
| tangent | 1,587 / 3,064 | 1,960 / 3,852 | 2,009 / 3,977 |
| network | 846 / 1,444 | 895 / 1,492 | 950 / 1,674 |
| picard1 | 1,004 / 1,876 | 1,332 / 2,548 | 1,404 / 2,676 |
| picard2 | 688 / 1,240 | 840 / 1,500 | 952 / 1,816 |
| hybrid | 498 / 792 | 593 / 1,000 | 567 / 947 |
| cubic | 756 / 1,325 | 856 / 1,462 | 836 / 1,562 |
| cubic_hybrid | 497 / 795 | 557 / 894 | 562 / 945 |

The network alone beat its own tangent on 195 nonlinear A pairs, tied on 92 and lost on one. The unconstrained hybrid beat two Picard steps on 180 B pairs, tied on 58 and lost on 50. At amplitude 0.08 the same hybrid required 142 solves against 92 for two Picard steps.

In C the constrained hybrid saved **390 of 952 local solves** against two Picard steps, with 192 wins, 36 ties and 60 losses. Both took 2,244 trace updates. Against the unconstrained hybrid it saved only **five calls** overall, with 11 wins, 271 ties and six losses. The constrained variant required a final refresh in 107 cases versus 44 for the unconstrained hybrid. The last call and the total work answer different questions.

| C amplitude | Two Picard steps | Hybrid | Constrained hybrid |
|---|---:|---:|---:|
| 0.03 | 28 | 96 | 88 |
| 0.65 | 484 | 234 | 236 |
| 3.5 | 440 | 237 | 238 |

### Timing

[Five local timing blocks](timing.csv) use the 288 C trajectories in shuffled order and rotate method order. Median online times were 702 ms for the tangent, 320 ms for the network, 411 ms for two Picard steps, 281 ms for the unconstrained hybrid and 292 ms for the constrained hybrid. The constrained hybrid ranged from 212 to 475 ms. Two Picard steps ranged from 308 to 563 ms. These are exploratory wall times on one Windows CPU environment with NumPy 2.3.5. The count comparison is more reproducible.

The four supervised data generations and paired fits together took about 1.02 s in this timing run, outside the online timings. Both hybrids share those data. The 288 solves in C alone did not recover the full cost of this training procedure. Mesh setup, independent reference solves and diagnostic checks are excluded. The lower aggregate call count does not establish an end-to-end speedup.

## Relation to the literature

- [Engström and Hansen, 2023 preprint, Theorem 6.2](https://arxiv.org/pdf/2312.11177#page=12) give a preconditioned nonlinear iteration under uniform monotonicity, local Lipschitz continuity and a sufficiently small step. [Theorem 8.1](https://arxiv.org/pdf/2312.11177#page=18) addresses discrete nonlinear Steklov–Poincaré operators. Here we bound the permitted interior residual at each exchange and use the explicit sector of a particular law.
- [Engström, 2024 preprint, Theorem 2.1](https://arxiv.org/pdf/2410.14339#page=4) treats a nonlinear splitting with regularity and local convergence conditions for Dirichlet–Neumann iteration. The projection step above has a fixed reference metric and a different update.
- [Wang, Gupta, Ruan and Goswami, 2026, abstract](https://arxiv.org/abs/2606.08796) describe a non-overlapping FE–neural operator method with displacement-based strain and stress recovery on irregular geometries. Here the displacement prediction also precedes physical force evaluation. Our scalar mesh, supervised readout and trace update are separate choices.

These references establish context. The Lean results check the stated abstraction and rational stress law. They do not verify the Python implementation, certify floating-point arithmetic, establish uniform performance under refinement or settle priority.

## Reproduction

Run at the repository root with the pinned Lean and Python environments. The experiment rebuilds the trained maps, verifies the comparison tables and compares all records. The plot command checks the stored cases and label bounds. Use `--write` with either script only to regenerate its own output. The optional timing command prints a new CSV and has no pass threshold.

~~~sh
lake build
lake env python Supplements/Atlas/check_transfer.py
python Supplements/Atlas/paths.py DDM.NonlinearLift.nonlinear_solve DDM.NonlinearLift.sector
python Supplements/Atlas/paths.py DDM.SmallLoad.load_cubic DDM.NonlinearLift.residual_bounds
python -m pip install -r Experiments/Figures/requirements.txt
python Supplements/Atlas/nonlinear.py
python Supplements/Atlas/plot_lift.py --write
python Supplements/Atlas/time_lift.py
~~~

[Replay and axiom report](verification.txt) · [Earlier linear study](HistoryGuard.md) · [Return to the atlas](README.md)
