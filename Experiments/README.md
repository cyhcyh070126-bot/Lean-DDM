# Numerical experiments and their verification boundary

## Overlapping Schwarz on a triangular mesh

The [overlap study](Figures/README.md) compares three mesh spacings and four overlap widths for harmonic Dirichlet data. Run `python Experiments/Figures/overlap.py --check` after installing [the figure dependencies](Figures/requirements.txt). The [sweep histories](Figures/overlap.csv) record the nodal error, interface change and discrete first-mode factor. [View the field and convergence plots](Figures/overlap.svg).

## Rational regression tests

Run `python Experiments/check.py --check` from the repository root. The [stored results](results.json) require only the Python standard library.

- Two unit rods use seven and five linear elements with zero displacement at the outer endpoints. Exact Gaussian elimination recovers interface stiffnesses 3 and 1.
- Compare algebraic tests with extreme slopes in 16,800 D–N, 1,539 overlapping and 4,608 spectral cases. A three-column IQN example with redundant history tests how fixed bias survives nonunique least-squares coefficients.
- Set $`N=\left(\begin{smallmatrix}3&1\\1&2\end{smallmatrix}\right)`$ and $`D=\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)`$. These matrices do not commute. With $\Lambda=4$, 973 of 1,875 proposals pass and 902 trigger fallback. A separate case with $D=2N$, $\eta=1/4$ and $\omega=1/2$ exhibits a two-cycle at the endpoint.

## Learning a reaction on a fixed mesh

[The script](trace_operator.py) generates the mesh, training data and network. Use Python 3.12 or 3.13 with NumPy 2.3.5. To reproduce [the iteration histories](trace_results.json), run

```sh
python -m pip install -r Experiments/requirements.txt
python Experiments/trace_operator.py --check
```

Omit `--check` to regenerate the records. Seed 617 determines the sampling. Retraining compares discrete branch decisions and counts exactly. Relative and absolute floating-point tolerances are $2\times10^{-4}$ and $10^{-11}$. These are comparison tolerances across libraries.

### Problem and training

Discretize scalar diffusion on $[0,2]\times[0,1]$ with homogeneous Dirichlet exterior values and a cut at $x=1$. Each half contains $8\times8$ squares split into 128 linear triangles. Evaluate $1.1+0.6xy$ at the left element centroids and use unit diffusivity on the right. Each half has 49 interior unknowns. Seven free nodes are shared. Condense to $D,N$, check harmonic extension balance and energy, and compare with the full 105-variable system.

Learn the left nodal reaction $Dx$. The load is $f=(N+D)z$, where the script fixes a combination of seven discrete sine modes for $z$. Independent standard Gaussian coefficients generate 1,536 training and 512 test inputs. A fixed-grid [DeepONet architecture](https://arxiv.org/abs/1910.03193) gives
```math
\begin{gathered} \widehat r(x)=\tanh(FU+d)B^\top\tanh(W^\top x+b),\\[7pt] F_{ij}=\sqrt{2/8}\sin(\pi i j/8). \end{gathered}
```
Use a 32-unit branch, 12 trunk channels, manual backpropagation and 3,000 Adam steps of batch size 128. Central differences check the directional derivative of the objective and the reaction Jacobian at the solution. The experiment uses one grid, distribution, load and seed. It does not use Cylinder or Transolver data.

### Four feedback loops

Factor $N=CC^\top$. Take the largest numerical eigenvalue of $C^{-1}(N+D)C^{-\top}$ plus $10^{-8}$ for $\Lambda$, set $\eta=1/4$ and $\omega=(1-\eta^2)/\Lambda$. The cache uses $P=J_{\widehat r}(0)$ and an estimate of $`\|C^{-1}(P-D)C^{-\top}\|_2`$ plus $10^{-8}$ for $\beta$.

After selecting these empirical margins, convert the stored binary64 values of symmetrized $D,N$ and of $P,\beta,\Lambda$ to exact rationals. Rational elimination checks 35 positive pivots across $D$, $N$, $\Lambda N-(N+D)$ and the [block certificate](../docs/Blueprint/Refresh.md). This checks bounds for the stored matrices. Assembly, online rounding and discretization errors remain outside that check.

We record the true relative residual $`\|(N+D)x_k-f\|_2/\|f\|_2`$, normalized increment $`\|x_k-x_{k-1}\|_2/\|z\|_2`$, relative trace error $`\|x_k-z\|_2/\|z\|_2`$ and squared energy ratio $`Q_{N+D}(x_k-z)/Q_{N+D}(z)`$. Stop below residual $10^{-10}$ or after 32 steps.

| Method | Steps | Final residual | Trace error | Updates |
|---|---:|---:|---:|---|
| FE–FE | 15 | 4.74e−11 | 4.02e−11 | 15 exact |
| Direct FE–NO | 32 | 1.44e−2 | 1.44e−2 | 32 predictions, iteration limit |
| Guarded | 15 | 5.57e−11 | 4.79e−11 | 2 predictions, 13 fallbacks |
| Cached increments | 16 | 2.74e−11 | 2.38e−11 | 8 predicted increments, 8 refreshes |

<p align="center"><a href="traces.svg"><picture><source media="(max-width: 680px)" srcset="traces-mobile.svg"><img src="traces.svg" width="1080" alt="True relative residual versus iteration on a logarithmic scale"></picture></a></p>

**Fig. 1.** Each point shows $\lVert Ax_k-f\rVert_2/\lVert f\rVert_2$ for the FE matrix $A=D+N$ and the applied load $f$. A hollow marker records the decision for the step starting at that point. The FE–FE, guarded and cached histories partially coincide. The [vector plot](traces.svg) includes all 82 samples, including update zero in each series. Run `python Visualization/trace_history.py` from the root to redraw it from [the records](trace_results.json). The [coordinate check](../Visualization/check_points.py) compares the line segments, markers, tooltips and decisions with those records. $k$ counts interface updates.

The held-out relative Frobenius error is 1.656%. At the reference solution the relative reaction error is 2.450% and the relative spectral-norm Jacobian error is 2.545%. The direct update has a Jacobian spectral radius around 0.208 there, yet the reference solution is no longer a fixed point. One spectral radius cannot certify global contraction.

## What the checks establish

Every trajectory uses a true residual at every step for diagnostics and termination. The cache run also checks its bound against exact data. The update counts alone establish no speedup. The acceptance decision itself can avoid the current exact reaction. [MatrixEnergy](../DDM/MatrixEnergy.lean) and [Refresh](../DDM/Refresh.lean) establish conditional real-arithmetic results. [Sensitivity](../DDM/Sensitivity.lean) gives an independent counterexample. The trained network has no verified uniform derivative bound or bit-level equivalence proof.
