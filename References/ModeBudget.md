# A common Robin parameter for mode-dependent errors

[Zero-overlap model](RobinBand.md) · [Lean source](ModeBudget.lean) · [Earlier scalar perturbation bound](../DDM/Robust.lean)

## A shared parameter for a nonempty family

The classical equal-parameter optimum assumes exact scalar reflections. Here let $i$ index any nonempty family, including an infinite one. The impedance $t_i$ is positive, the defect budget $\varepsilon_i$ is nonnegative and both passes use the same parameter $p>0$. Each pass maps $x$ to $r_i x-f_i(x)$, where $r_i=(p-t_i)/(p+t_i)$ and the Lipschitz constant of $f_i$ is at most $\varepsilon_i$. The two functions can differ from one another. The only coupling between modes in this calculation is the shared choice of $p$.

Choose a target amplitude $0\le c<1$, so the target Lipschitz bound for a **full return** is $c^2$. The [one-mode proof](RobinBand.lean) allows linear perturbations attaining the bound. Hence one needs $`|r_i|+\varepsilon_i\le c`$ for each $i$. Set $d_i=c-\varepsilon_i$. If any $d_i$ is negative the target is impossible. Otherwise $0\le d_i<1$ and clearing denominators gives the exact interval

```math
\begin{gathered} L_i=\frac{1-d_i}{1+d_i}t_i,\\[7pt]
U_i=\frac{1+d_i}{1-d_i}t_i,\\[7pt]
L_i\le p\le U_i. \end{gathered}
```

**Criterion.** A common parameter exists precisely if every budget is at most $c$ and $L_i\le U_j$ for all ordered pairs. Necessity follows by inserting $p$. For sufficiency select one upper endpoint to bound all lower endpoints, take $p=\sup_i L_i$, and use every upper endpoint as an upper bound. Nonemptiness supplies a strictly positive lower endpoint. This is the interval case of the finite and compact infinite [Helly theorems, 1.3.2–1.3.3](https://homepages.math.uic.edu/~suk/helly.pdf#page=2). The proof uses order completeness directly.

## A two-mode test

Use impedances 1 and 16 with budgets $4/9$ and zero respectively. With exact maps, [the classical formula](RobinBand.md) gives $p=4$. At this parameter the explicit perturbation $f(x)=g(x)=-4x/9$ on the first mode attains amplitude $3/5+4/9=47/45$. The return sends $x$ to $(47/45)^2x$. At $p=2$ both worst amplitudes equal $7/9$ and the sharp return factor is $49/81$. The optimizer is unique and no smaller bound is possible, since decreasing $p$ increases the high-impedance error and increasing it increases the low-impedance error. This is a test of the assumed uncertainty class, independent of any particular fitted network.

## Relation to learning interface operators

[Taghibakhshi et al. (NeurIPS 2022), Section 3.1 and Theorem 1](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=4) and [MG-GNN (ICML 2023), Theorem 3](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6) use powers of iteration matrices and random test vectors in their training objectives. These are comparisons with a different observation model. A finite sample of output errors alone does not verify our per-mode Lipschitz assumptions or the absence of off-diagonal coupling. This argument does not claim either paper trained a two-mode scalar solver.

See the [probability calculation](PowerTests.md) and the [finite-sample coverage criterion](ProbeCoverage.md) for precise alternatives.
