# Mesh refinement in coupled finite element and neural solvers

[Repository](../../README.md) · [Previous results](../Interfaces/README.md) · [Crossed meshes](#opposite-diagonals-on-matching-nodes) · [Materials and iteration](#a-uniform-iteration-in-the-reference-energy) · [Three strips](#a-trained-interior-solver) · [Quarter tube](#a-three-dimensional-checkpoint-test) · [Sources](#literature-and-scope) · [Reproduction](#reproduce-this-study) · [Formal inventory](#formal-inventory)

The same number and locations of interface nodes can hide a loss of stability. Two continuous quadratic trace spaces on opposite diagonals illustrate the problem. On square arrays with zero end traces we prove that the smallest projected-to-original norm ratio has order $N^{-2}$, where $N$ counts cells per direction. Keeping a fraction $t$ of the nodal displacement gives a lower bound $t/2$ for the modified transfer on this grid family.

A second issue is how to stop an iteration that uses a learned field. We give an energy estimate, a finite local repair, and checks for accelerated steps. We train a branch–trunk operator on a nonlinear three-strip problem. On a separate 3D benchmark we evaluate public weights and independently assemble linear and quadratic tetrahedra.

| Evidence | Result | Scope and assumptions |
| --- | --- | --- |
| Lean 4 | Finite-dimensional statements over the reals, with explicit assumptions. See the [inventory](#formal-inventory). | Particular meshes, floating-point solvers and trained weights must be inspected separately. |
| Exact symbolic calculation | Independent element integration, rational matrix identities and a check on the closed-form cell sums. | The correspondence between the FE geometry and the abstract forms is documented below. |
| Numerical observations | Comparisons at fixed seeds, loads, mesh sizes and solver tolerances. | Each comparison refers to its stated test configuration. |

## Opposite diagonals on matching nodes

<p align="center"><a href="crossed.svg"><picture><source media="(max-width: 680px)" srcset="crossed-mobile.svg"><img src="crossed.svg" width="1080" alt="Opposite quadratic traces with the same nodes and the projected response to a vanishing-end wave under refinement"></picture></a></p>

**Fig. 1.** Panels (a) and (b) interpolate the same nine scalar values. Orange and teal denote opposite signs. Each diagonal joins two vertices through the centre. The traces differ between nodes. For $N$ axial cells, the ratios in (c) and (d) use the original norm as the denominator. Panel (c) shows one specific polynomially modulated wave and its proved upper bound. Panel (d) tests the same wave with both ends fixed. The lower bound applies to every admissible trial, while the curves sample one trial per grid. The ordinates compare the projected and transferred norms with the input norm. [Figure scripts](../../docs/FIGURES.md#supplementary-plots)

### A precise counterexample

Tile a rectangle by $L\ge1$ columns and $N\ge2$ rows of equal rectangles. The target diagonal is $ac$ on every cell and the source diagonal is $bd$. Use scalar continuous piecewise quadratics on each triangulation. Order the four vertices counterclockwise starting at the lower left. Write $e,f,g,h$ for the edge midpoints in the same cyclic order, and $o$ for the diagonal midpoint. On this common list of degrees of freedom let $A$ be the target mass, $B$ the source mass and $C$ the target-by-source cross-mass. All three use the same geometric measure. We divide out the common cell area, which cancels from norm ratios.

A trial vanishes on both horizontal edges. For the upper bound we even allow unrestricted continuous target tests. The pairing constant is

```math
\beta_{L,N}=\inf_{q\ne0}\sup_{v\ne0}
\frac{|v^\top Cq|}{\sqrt{v^\top Av}\sqrt{q^\top Bq}}.
```

The extrema range over the indicated trial and test spaces, with positive masses. In the Lean formulation a positive lower bound means that for every trial of positive mass some test of positive mass attains at least that normalized pairing in absolute value. The witness below works **against every test**. In finite dimensions this gives

```math
\boxed{\quad\beta_{L,N}^2\le\frac{85}{16(6N^2+1)} < \frac{1}{N^2}.\quad}
```

For the exact variational projection $P=A^{-1}C$ on the free degrees of freedom, the supremum for a fixed trial is $`\|Pq\|_A/\|q\|_B`$ by Cauchy–Schwarz and testing with $Pq$ when nonzero. Restricting tests can only reduce the supremum. No conclusion about the rank of each finite global matrix follows just from this upper bound.

### From one cell to the entire grid

The target triangle with vertices $a,b,c$ and edge values $e,f,o$ is split into two triangles through $o$. A quadratic triangle is determined by its six nodal values. On the segment from $a$ to $o$ its midpoint value is $(3a-c+6o)/8$. On the segment from $b$ to $o$ the value is $(-a-c+4e+4f+2o)/8$. Rotating the construction produces the four triangles of a common refinement for both sides.

For ordered triangle values $(a,b,c,ab,bc,ca)$, the mean product uses the matrix

```math
\frac{1}{180}
\begin{pmatrix}
6&-1&-1&0&-4&0\\[0pt]
-1&6&-1&0&0&-4\\[0pt]
-1&-1&6&-4&0&0\\[0pt]
0&0&-4&32&16&16\\[0pt]
-4&0&0&16&32&16\\[0pt]
0&-4&0&16&16&32
\end{pmatrix}.
```

[CrossedCell](#crossedcell-graph) takes this exact mass form as a definition, proves positivity in the nonnegative sense, checks subdivision of the self-mass, and evaluates the mixed form on the four pieces. The polynomial integral itself is checked independently in `symbolic.py`. For coordinates $x,y$ on the reference triangle the normalized monomial moment is $2i!j!/(i+j+2)!$ for $x^i y^j$. The script uses barycentric basis polynomials directly, without using the midpoint formulas above. The single-square normalized cross-matrix has singular values $1$ (six times), $\sqrt{3/8}$ (twice) and $1/4$. This local invertibility is compatible with the assembled obstruction.

At adjacent rows of a given cell take amplitudes $x,y$. Assign source nodal coefficients

```math
\begin{aligned} w(x,y)=\bigl(&x,x,y,y,-x/2,\\[7pt] &-(x+y)/4,-y/2,\\[7pt] &-(x+y)/4,\\[7pt] &(x+y)/2\bigr). \end{aligned}
```

For the local mass matrices $A_0,B_0,C_0$, [the cell split](#crossedcell-graph) gives the following exact identities with $`32p^\top=(-12,0,12,0,7,-11,-7,11,0)`$.

```math
\begin{aligned}
v^\top C_0 w &= \frac{y(v_d-v_c)-x(v_a-v_b)}{60}
             \\[5pt]&\quad+(y-x)v^\top A_0 p,\\[0.95em]
p^\top A_0 p &=17/960,\\[0.95em]
w^\top B_0 w &=x^2/12+xy/30+y^2/12 .
\end{aligned}
```

Set $a_j=j(N-j)$ and put $w(a_j,a_{j+1})$ in every cell of row $j$. Neighbouring cells agree along shared edges. Both end traces vanish, including edge midpoints. The first term telescopes up each column for any continuous target test because the top vertices of one cell are the bottom vertices of the next. By [AxialWave](#axialwave-graph),

```math
\begin{gathered} \sum_{j=0}^{N-1}(a_{j+1}-a_j)^2=\frac{N(N^2-1)}3,\\[7pt]
q^\top Bq=\frac{LN(N^2-1)(6N^2+1)}{900}. \end{gathered}
```

Sum the nonnegative target masses of $v-s(a_{j+1}-a_j)p$ cell by cell for arbitrary real $s$. Continuity of the shifted local test is unnecessary. This gives a nonnegative quadratic in $s$ with coefficients $v^\top Av$, $-2v^\top Cq$ and $17LN(N^2-1)/2880$. Minimize the quadratic and divide by the positive trial mass to obtain the displayed upper bound. [CrossedTrace.no_uniform](#crossedtrace-graph) rules out **every** fixed positive lower bound for all sufficiently many rows, independently of the number of columns.

### Uniform refinement in both directions

The previous bound works for arbitrary aspect ratios of the **array**. On an $N$ by $N$ array the axial witness is more strongly attenuated than that estimate suggests. Let $v_{ij}$ be vertex test values and $h_{ij}$ the midpoint values on vertical edges. Put $\delta_j=a_{j+1}-a_j$ and $D=\sum_j\delta_j^2=N(N^2-1)/3$. When both tests and trials vanish at the two horizontal ends, [Cancellation.twice](#cancellation-graph) gives

```math
\begin{aligned}
&120v^\top Cq=2\sum_{i,j=0}^{N-1}v_{i+1,j}\\[7pt]
&\quad+\sum_{j=0}^{N-1}\delta_j\bigl[(v_{Nj}-2h_{Nj})\\[7pt]
&\qquad\qquad-(v_{0j}-2h_{0j})\bigr]. \end{aligned}
```

Indeed $120v^\top A_0p=v_c-v_a+2v_h-2v_f$ in local notation. Summation by parts uses $\delta_j-\delta_{j+1}=2$. The lateral boundary term survives. Set all test coefficients to zero except $h_{0j}=\delta_j$. This test has mass $4D/45$ and pairing $D/60$. Conversely Cauchy–Schwarz on the three sums and local nodal control give a squared pairing at most $3(N^2+D)v^\top Av/20$. For this **particular** axial trial, [SideEstimate.sandwich](#sideestimate-graph) proves the two sides of

```math
\frac{1}{8N^3}\le\frac{\|Pq\|_A^2}{\|q\|_B^2}\le\frac{45}{2N^3}.
```

This lower bound cannot be transferred to the infimum over trials. To see why, take $N\ge3$ and use the quartic sequence

```math
\begin{aligned} w_i&=i(i+1)(N-i)(N-1-i),\\[7pt] d_i&=w_{i+1}-w_i,\\[7pt] k_i&=d_{i-1}-d_i,\quad d_{-1}=0. \end{aligned}
```

Put $w_iw_j$ at each vertex, minus one half of the endpoint mean at each edge midpoint, and the mean of the four vertices at the centre. Denote this second trial by $Q$. Two consecutive zeros at each end of the extended sequence remove boundary terms in both directions. With $W=\sum_{i=0}^{N-1}w_i^2$ and $K=\sum_{i=0}^{N-1}k_i^2$, [Envelope](#envelope-graph) proves $W>0$, $N^4K\le1600W$ and $(\sum_i d_i^2)^2\le WK$. For example, with $F=N(N^2-1)(N^2-4)$, the exact sums are $\sum_i w_i=F/30$ and $K=4F/5$. The last inequality follows from $\sum_i d_i^2=\sum_i w_i k_i$.

For any continuous test, including free-end tests, [Taper](#taper-graph) expands the mixed cell polynomial and cancels two flux differences. Inside the sum $v_a,\ldots,v_o$ are local coefficients of cell $(i,j)$.

```math
\begin{gathered} 720v^\top CQ\\[7pt]
=\sum_{ij}\bigl[6w_i k_j v_b+6k_i w_j v_d+d_i d_j Z(v)\bigr],\\[7pt]
Z(v)=3v_a-7v_b+15v_c-7v_d\\[7pt]
{}+4(v_e+v_f+v_g+v_h+v_o). \end{gathered}
```

The remaining terms are bounded by Cauchy–Schwarz and local mass estimates. [MixedBound](#mixedbound-graph) proves $(v^\top CQ)^2\le WK v^\top Av$ and $Q^\top BQ\ge W^2/180$. Consequently

```math
\boxed{\quad\beta_{N,N}^2\le\frac{288000}{N^4}.\quad}
```

The constant is conservative. This improves the asymptotic power and does not determine the exact smallest singular value. `sharp.py` independently applies the assembled cross-mass, checks the telescoped formula on the retained rows, and compares the two trials with the smallest mass-normalized singular value for clamped tests and trials.

| $N$ | Axial ratio | Two-direction ratio | Minimum by dense SVD | $N^2$ times the dense minimum |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 0.018128 | 0.019983 | 0.0039563 | 0.56971 |
| 16 | 0.011782 | 0.011215 | 0.0022258 | 0.56980 |
| 20 | 0.008435 | 0.007181 | 0.0014244 | 0.56978 |
| 64 | 0.001476 | 0.000707 | See sparse solve below | — |

### The matching lower bound

The mixed form on a single cell has a nonnegative symmetric part with a one-dimensional kernel, as seen from the eight independent squared coordinates of the form in [TraceBlend](#traceblend-graph). Continuity makes it possible to control that kernel. Write $M=v^\top A_0 v$ and $Z=v^\top C_0v$ on one cell. An exact rational factorization gives

```math
\begin{gathered} 3M+(v_d-v_a)^2\le240Z+v_a^2,\\[7pt] (v_d-v_a)^2\le240Z. \end{gathered}
```

The first inequality follows by expanding the nine squares in [Anchored.local_identity](#anchored-graph). The file `factor.py` reconstructs these squares by rational $LDL^\top$ factorization. Lean checks the identity with the displayed coefficients. The second inequality follows by grouping squares in [TraceBlend](#traceblend-graph). No numerical eigenvalue bound is used.

At the left vertices of a column take the sequence $x_j$ with $x_0=0$. Telescope the increments from the bottom and apply Cauchy–Schwarz to each prefix, bounding its energy by the full sum. This gives $\sum_{j<N} x_j^2\le N^2\sum_{j<N}(x_{j+1}-x_j)^2$. Sum the first local inequality over a column. The right side after moving the differences is at most $`\begin{gathered}240\sum Z+(N^2-1)\sum(v_d-v_a)^2\\\le240N^2\sum Z\end{gathered}`$. Summing over columns proves

```math
q^\top A q\le80N^2 q^\top Cq,\qquad q^\top Bq\le4q^\top Aq.
```

Test against the same nodal vector. The lower bound holds for any number of columns and for either test convention. Combining on square arrays with the two-direction trial gives [Anchored.optimal_order](#anchored-graph) for $N\ge3$.

```math
\boxed{\qquad\frac{1}{160N^2}\le\beta_{N,N}\le\frac{\sqrt{288000}}{N^2}.\qquad}
```

This resolves the power of $N$ for this grid and these spaces. The constants are not sharp. The proof uses clamping of the trial and the two fixed diagonal orientations. Changing the trace degrees, multiplier space or boundary conditions requires a new argument.

### A transfer with a uniform lower bound

Keep a fixed share $0<t\le1$ of nodal copying. Use the same essential boundary constraints on both sides. In common nodal ordering the transfer and dual action are

```math
\begin{gathered} P_t=(1-t)A^{-1}C+tI,\\[7pt] f_{\mathrm{source}}=P_t^\top f_{\mathrm{target}}. \end{gathered}
```

Use the transpose on **assembled load vectors**. If traction coefficients are supplied instead, integrate them against the target shapes first. Work preservation is the identity $(P_t q)^\top f=q^\top P_t^\top f$.

[TraceBlend](#traceblend-graph) certifies two local identities by exact sums of squares. They imply $q^\top C_0q\ge0$ and $q^\top B_0q\le4q^\top A_0q$. The first expression uses the same coefficients on the two different shape functions. It does not require symmetry of the cross-matrix. Summation gives the same inequalities on the assembled grid. Test with the trial coefficients themselves, which respect the same end constraints.

```math
\begin{gathered} q^\top A P_t q\ge t q^\top Aq,\\[7pt]
\boxed{\|P_t q\|_A\ge(t/2)\|q\|_B.} \end{gathered}
```

Lean proves the squared pairing bound and produces the admissible test. The norm form above follows by Cauchy–Schwarz. The result controls loss of information in these two spaces. It gives no optimal mixing parameter or universal PDE error estimate. Orthogonal projection also minimizes target mismatch. For any fixed trace, the extra squared mismatch of the blend equals $`t^2\|(I-P)q\|_A^2`$ by orthogonality in the target space. The cost of extra stability is therefore measurable.

The `waves.py` sweep uses $N=2,4,8,12,16,24,32,48,64,79$ and $L=\max(1,\mathrm{round}(49N/79))$. At $N=79$ the witness has projection ratio 0.001699 with free tests and 0.001363 with the end constraint. Its proved upper bound is 0.011911. The separate sinusoidal probe on the tube appears [below](#the-two-interface-meshes).


### Nodal weight and the pairing constant

<p align="center"><a href="rates.svg"><picture><source media="(max-width: 680px)" srcset="rates-mobile.svg"><img src="rates.svg" width="1080" alt="Mass-normalized singular values for four blends and the same curves after division by their two-scale estimate"></picture></a></p>

**Fig. 2.** Both trial and test traces have zero horizontal ends. In (a) only a fixed positive nodal share stays separated from zero. In (b) division by $t+(1-t)/N^2$ keeps all four curves on the same scale. Each point comes from an assembled matrix, independently of the estimates. The abscissa $N$ counts cells in each direction.

Let $\beta_t$ be the pairing constant for the blended form $(1-t)C+tA$ on a square. [BlendRate](#blendrate-graph) gives the following bounds for all $0\le t\le1$ and $N\ge3$.

```math
\boxed{\begin{aligned}
\frac{t}{2}+\frac{1-t}{160N^2}&\le\beta_t\\[7pt]
&\le\sqrt{8t^2+\frac{576000(1-t)^2}{N^4}} . \end{aligned}}
```

The lower bound adds the contributions on the same test. For the upper bound use the doubly tapered trial. Turning a cell twice restores its self-mass, hence $A\preceq4B$ as well. Expand the nonnegative target mass of $v-sQ$ and optimize in $s$ to obtain $(v^\top AQ)^2\le4(v^\top Av)(Q^\top BQ)$. Combine the two squared estimates with $(a+b)^2\le2(a^2+b^2)$.

A fixed lower target $b>0$ therefore requires $t\ge b/4$ whenever $N^4 b^2\ge1152000$. In particular, no sequence $t_N\to0$ keeps a uniform positive bound within this family. This statement concerns worst-case transmission. A particular smooth solution may be accurately transmitted at $t=0$.

For `spectrum.py` let $F_t=(1-t)C+tA$. Solve the symmetric generalized eigenproblem with off-diagonal blocks $F_t,F_t^\top$ and block mass $\mathrm{diag}(A,B)$. Its eigenvalues occur in opposite pairs of mass-normalized singular values. Sparse shift-invert iterations target the pair nearest zero. We check the normalized residual, the symmetry of the pair and agreement with dense singular values through $N=20$ for $t=0$. At $N=96$ the estimate for $N^2\beta_0$ is 0.56928. The value is a finite-resolution estimate of the scaled singular value.

### Dependence on the pattern of flipped cells

<p align="center"><a href="patterns.svg"><picture><source media="(max-width: 680px)" srcset="patterns-mobile.svg"><img src="patterns.svg" width="1080" alt="Four layouts on identical quadratic nodes and the corresponding smallest singular values as the square grid is refined"></picture></a></p>

**Fig. 3.** The target uses the rising diagonal throughout. Colored cells reverse that diagonal on the source mesh. Panels (b), (c) and (d) reverse exactly half the cells. Panel (e) shows dense singular values of the mass-normalized cross-matrix. All calculations here use pure projection without nodal mixing. $N$ is the number of cells in each direction.

Keep the target triangulation fixed. In each cell the source can either match the target or reverse its diagonal. Suppose that **no two vertically consecutive cells in any column both reverse the diagonal**. Columns can start with either choice, and there is no constraint between columns. Under the same horizontal end conditions as above, [Alternating.uniform](#alternating-graph) gives the mesh-independent bound

```math
\boxed{\qquad\beta\ge\frac1{160}.\qquad}
```

To prove it, let $M_j$ be the target self-mass of the coefficient vector on cell $j$ of a column, and let $Z_j$ be its interaction with the same vector on the source. For a matching cell $Z_j=M_j$. For a reversed cell $Z_j$ is the crossed pairing. At the lower left vertex let $x_j$ be the coefficient. Set $p_j=x_j^2/3$ if the cell reverses the diagonal and $p_j=0$ otherwise. Extend the pattern by a matching row above the domain. Then

```math
M_j+p_{j+1}-p_j\le80 Z_j.
```

On a reversed cell the next cell must match, so $p_{j+1}=0$. The anchored cell estimate gives $M_j\le80 Z_j+x_j^2/3$. On a matching cell the top-left corner estimate $x_{j+1}^2\le180M_j$ gives $M_j+p_{j+1}\le61M_j$. Summing cancels the interior terms and the bottom term vanishes. Thus the target mass is at most 80 times the mixed pairing. The source mass is at most four times the target mass on either cell type. Using the same coefficients as test gives the result.

At $N=20$ the minimum ratios in `motifs.py` are 0.001424 for full reversal, 0.002883 for the left half, 0.252183 for alternate rows and 0.405580 for a checkerboard. Only the last two satisfy the sufficient condition proved here. The block of reversed columns illustrates the importance of location. The ratios refer to that fixed grid.

## A uniform iteration in the reference energy

### Normalization

Let $G_i$ map free interior degrees of freedom to weighted strain coordinates. Let $T_i$ map a physical master trace $x$ to the strain induced by its boundary lift, including any nonmatching transfer. Quadrature weights are absorbed by square roots. Take any finite number of subdomains and any finite sizes. Fixed offsets may be absorbed into the local laws. Interior equilibrium in this formulation has zero interior load after lifting.

Assume $G_i^\top G_i$ is positive definite and the following implication holds for arbitrary $e$ and $b_i$.

```math
(\forall i,\ G_i b_i+T_i e=0)\quad\Longrightarrow\quad e=0.
```

The second assumption rules out a free zero-strain trace. It is a joint condition. A mode lost by just one transfer might still be controlled elsewhere. Define

```math
\begin{aligned}
H_i&=-(G_i^\top G_i)^{-1}G_i^\top T_i,\\[7pt]
D_i&=G_i H_i+T_i,\\[7pt]
K_0&=\sum_i D_i^\top D_i,\\[7pt]
R^\top K_0 R&=I,\qquad B_i=D_iR.
\end{aligned}
```

The columns of $D_i$ are orthogonal to the interior gradients. The stacked map has trivial kernel by the joint assumption. An orthonormal basis of its range yields an invertible $R$ in [HarmonicBasis](#harmonicbasis-graph). [RawMesh](#rawmesh-graph) also constructs finite interior frame bounds from a left inverse. They may depend on the mesh. No uniform bound on the condition number of $G_i$ in nodal coordinates is used.

Write $x=Ry$ and physical interior variables as $H_i x+u_i$. The field is $d_i(y,u_i)=G_i u_i+B_i y$. In these coordinates $`\sum_i\|B_i y\|^2=\|y\|^2`$. The Euclidean trace error is exactly the physical error measured in $K_0$. The code uses the inverse transpose of the Cholesky factor. A normalized residual step maps back to a physical step using $RR^\top=K_0^{-1}$. A fixed contraction factor here does **not** imply bounded cost of applying that inverse or a rate for an unpreconditioned Euclidean iteration.

### Constitutive assumptions

For every block, every pair of inputs and common constants $0\le r<m$, impose

```math
\|\Delta\sigma_i-m\Delta d_i\|\le r\|\Delta d_i\|.
```

This controls differences, so an additive stress offset is allowed. Expansion gives

```math
\|\Delta\sigma_i\|^2+(m^2-r^2)\|\Delta d_i\|^2
\le 2m\langle\Delta d_i,\Delta\sigma_i\rangle .
```

It implies strong monotonicity with $m-r$ and Lipschitz continuity with $m+r$. The earlier [finite-dimensional nonlinear theory](../Interfaces/README.md) supplies interior existence and uniqueness through contraction. Summing the centered inequalities works even when the number and sizes of blocks change.

A useful family from [Directional](#directional-graph) is

```math
\begin{aligned} \sigma(d)&=(m-r)d\\[7pt] &\quad+2r W^\top F(Wd+h)+b,\\[7pt]
\|W\|&\le1,\\[7pt]
\|\Delta F\|^2&\le\langle\Delta a,\Delta F\rangle . \end{aligned}
```

The last inequality is firm nonexpansiveness for inputs $a$. Pulling $F$ back by $W$ preserves it. Twice that pullback minus the identity has Lipschitz constant at most one. The positive part is one example. A separate family $md+rU^\top(Wd+h)+b$ with contractive $U,W$ can have a nonsymmetric tangent. There is no requirement that an arbitrary nonlinear stress law satisfy these bounds. Softening, uncontrolled contact changes and loss of ellipticity lie outside the result.

### A computable certificate

An exact local displacement solves $G_i^\top \sigma_i(d_i)=0$. Let $`y_*`$ denote the normalized trace solving the true force equation. Let $f$ be the external physical interface load, $f_0=R^\top f$. For an arbitrary learned or classical candidate choose stresses $p_i$ satisfying $G_i^\top p_i=0$. Define

```math
\begin{aligned} e&=y-y_*,\\[7pt]
v&=\sum_i B_i^\top p_i-f_0,\\[7pt]
d&=(d_i(y,u_i)-d_i^*)_i,\\[7pt]
g&=(\sigma_i(d_i(y,u_i))-p_i)_i,\\[7pt]
s&=(p_i-\sigma_i(d_i^*))_i . \end{aligned}
```

Here $d$ is the full weighted strain **error**. A balanced stress gives the physical reaction after the correct dual transfer, since $G_i^\top p_i=0$ removes the lift from $\sum_i B_i^\top p_i=R^\top\sum_i T_i^\top p_i$. Four relations make the argument work.

```math
\begin{gathered} \|e\|\le\|d\|,\\[7pt] \|v\|\le\|s\|,\\[7pt]
\langle d,s\rangle=\langle e,v\rangle,\\[7pt]
\|s+g-md\|\le r\|d\|. \end{gathered}
```

The first follows from the orthogonal strain split. The second follows from the adjoint of the normalized stacked map. The third is discrete virtual work. The fourth is the block constitutive estimate. With exact local solutions $g=0$, expanding the last inequality gives the same centered estimate for the exact interface response using the first three relations. This proves existence and uniqueness for every load in [NeuralTrace](#neuraltrace-graph).

For arbitrary candidates, strong monotonicity and virtual work give the certificate

```math
\boxed{\quad \|e\|\le\|d\|\le\frac{\|v\|+\|g\|}{m-r} .\quad}
```

This includes $d=0$ and requires equilibrium of the reconstructed $p_i$. A small force residual alone can coexist with a large constitutive defect.

For $r\le c<m$, accept a continuing step when

```math
(m+c)\|g\|\le(c-r)\|v\|.
```

Indeed $`\|v\|\le(m+r)\|d\|+\|g\|`$ gives $`\|g\|\le(c-r)\|d\|`$. This enlarges the centered radius to $c$ before the projection to the interface. Thus

```math
\begin{gathered}(m-c)\|d\|\le\|v\|\le(m+c)\|e\|,\\[0.7em]
\|v-me\|\le c\|e\|,\\[0.7em]
\|e-v/m\|\le(c/m)\|e\|.\end{gathered}
```

### Quantifiers and finite work

[UniformGrid.simultaneous](#uniformgrid-graph) first fixes $m,r,c$ and a relative tolerance $\epsilon>0$. **Before** choosing any grid, choose an index $N$ satisfying

```math
(m+c)(c/m)^N\le(m-c)\epsilon.
```

For every admissible finite model and every continuing accepted trajectory, all $n\ge N$ then satisfy

```math
\|e_n\|\le\|d_n\|\le\frac{\|v_n\|}{m-c}\le\epsilon\|e_0\|.
```

This is uniform contraction of **algebraic errors relative to each discrete solution** in the respective reference energy. Convergence to a continuum solution, a mesh-independent norm comparison with an unrelated physical norm, and a scalable approximate inverse are different questions.

For an arbitrary neural proposal, hold the trace fixed. Form $h_i=\sigma_i(d_i)$ and use the one reference factorization per subdomain to compute

```math
\begin{gathered} (G_i^\top G_i)w_i=G_i^\top h_i,\\[7pt]
p_i=h_i-G_i w_i,\\[7pt]
u_i^+=u_i-w_i/m. \end{gathered}
```

The new strain equals the old strain minus $g_i/m$. The previous $p_i$ remains an admissible balanced competitor at the next projection. The best-approximation property of the projection and the centered law yield $`\|g^+\|\le(r/m)\|g\|`$ in [LocalRepair](#localrepair-graph). This corrects compatible displacements and balances stresses together.

For a positive absolute budget $\delta$ first stop if $`\|v\|+\|g\|\le\delta`$. Otherwise check the relative test above. If $r<c<m$, a defect below $(c-r)\delta/[(m+c)+(c-r)]$ suffices for one of the two decisions. This handles $`\|v\|=0`$ without dividing by it. The strict slack matters for finite local exit.

[FiniteExit](#finiteexit-graph) proves first local exit and a finite outer bound. For an initial bound $`D\ge\|e_0\|`$, the outer budget is met by any $N$ with $2(m+c)(c/m)^N D\le\delta$. [HybridSolve.certified](#hybridsolve-graph) constructs such an execution for arbitrary initializers and memory updates. It uses an infinite recurrence to specify the trajectory and proves a finite certified prefix. The number of local projections can depend on the quality of each guess.

### Radial saturation and skew response

For a positive radius $a$, set $P_a(z)=z$ when $`\|z\|\le a`$ and $`P_a(z)=az/\|z\|`$ otherwise. The residual $z-P_a(z)$ has nonpositive pairing with $y-P_a(z)$ for every point $y$ in the ball. Apply this normal inequality twice with the two outputs as comparison points and add. The result $`\|\Delta P_a\|^2\le\langle\Delta z,\Delta P_a\rangle`$ passes to stacks with different radii. [RadialLaw.centered_blocks](#radiallaw-graph) gives the centered estimate for $(m-r)z+2r P_a(z)$. It permits a change of branch and a change of direction in the same increment. This is a memoryless constitutive example. A path-dependent plastic return map would need an evolution law and extra state estimates.

### Acceptance test for accelerated steps

In normalized coordinates an accelerator proposes $s$ and the next point is $y'=y-s$. Fix $c/m\le\theta<1$. Two tests have different costs.

1. **Before solving at the trial point.** Require $`\|v-ms\|+c\|s\|\le\theta\|v\|`$. [Inversion.ptolemy](#inversion-graph) implies
   $`\begin{gathered}\|v\|\|e-s\|\\\le\|e\|\|v-ms\|+\|s\|\|v-me\|\end{gathered}`$.
   The centered bound gives $`\|e-s\|\le\theta\|e\|`$ when $v\ne0$. For $v=0$ both $e$ and the allowed $s$ vanish. [SafeStep](#safestep-graph) proves that $s=v/m$ always passes.
2. **After evaluating a trial.** For balanced stresses at the trial point compute $v',g'$. Accept if
   $`(1+\theta)(\|v'\|+\|g'\|)\le\theta(m-r)\|s\|`$.
   The error certificate bounds $`(1+\theta)\|e'\|`$ by $`\theta\|s\|`$. Use $`\|s\|\le\|e\|+\|e'\|`$ to obtain the same contraction. An already certified terminal point can be returned directly.

[TrialAudit.terminates](#trialaudit-graph) covers histories that alternate the two tests, provided every continuing state satisfies the relative defect test. The accelerator can use arbitrary memory. The policy always has a backup, and a sufficiently small geometric error implies termination. Nothing here requires the unguarded extrapolation itself to converge.

## A trained interior solver

<p align="center"><a href="strips.svg"><picture><source media="(max-width: 680px)" srcset="strips-mobile.svg"><img src="strips.svg" width="1080" alt="The global P1 solution and two hybrid reconstructions, with force residuals and strain errors for the same trial"></picture></a></p>

**Fig. 4.** Three antiplane strips, $n=32$, first load, seed 617. The fields use one color scale for the displacement $u$. The ordinates in (d) and (e) are $\lVert v\rVert$ and $\lVert d\rVert$, each divided by $\lVert R^\mathsf{T} f\rVert$. Almost identical displacement plots conceal different errors. At exit the residual-only run has normalized residual $7.20\times10^{-7}$ and strain error 0.0395. The guarded run has strain error $7.33\times10^{-7}$. $k$ counts interface updates. Both histories report relative errors or residuals.

### From a boundary trace to an assembled force

The domain $[0,3]\times[0,1]$ consists of three unit squares with homogeneous exterior Dirichlet data. The two internal lines have $n-1$ free master nodes each. The three strips have $n+1,n,n+3$ intervals per direction and two P1 triangles per cell. The outer traces use $L^2$ projection of the master trace. Simpson integration on the union of both partitions is exact for the quadratic products in the transfer matrices. The reaction is pulled back with the transpose. These one-dimensional interfaces differ from the crossed quadratic surfaces in Figures 1 and 2.

The two outer materials have unit stiffness. For weighted gradients $d$ in each middle element set $w=(0.8,0.6)^\top$ and $\sigma(d)=d+2w\max(w^\top d,0)$. The common centered constants are $m=2,r=1$. The independent reference Newton solve uses the full matrix of weighted gradients $[T,G]$ with all interior unknowns and both trace vectors. It shares element data with the partitioned calculation and does not use the neural predictions or the interface iteration.

**What was trained.** `learn.py` generates 4,096 converged nonlinear FE Dirichlet examples per seed, equally split between $n=8$ and $16$. Each of two independent boundary series has normal sine coefficients scaled by $k^{-2}$ through mode 7. The input is a vector of 15 samples per side, normalized by its RMS with a floor of $10^{-12}$. A 64-component branch is paired with a coordinate trunk using Fourier features and a boundary gate. The output adds the rescaled correction to a prescribed lift of the full trace. The network predicts **interior displacements**. Element differentiation, the material law, equilibration and load assembly supply the reaction.

The training loss is the mean squared weighted strain error divided sample by sample by the squared reference strain norm. This is supervised operator learning with FE labels. Each seed (617, 911, 1217) uses 12,000 AdamW updates with alternating meshes and minibatches of 128. We save and reload parameter arrays locally and record their SHA-256 digest. A second experiment changes only the prescribed lift and trains again with the same seeds and examples.

### Four stopping rules

On $n=4,8,12,16,24,32,48,64$ use a smooth load, its negative, a shifted load and $K_0$ applied to a rough trace. Normalize errors and indicators by $`\|R^\top f\|`$. The target full strain error is $10^{-6}$ in these units. The first lifting rule linearly interpolates the two traces across the strip. All procedures start from the zero trace. `coupled.py` checks every final error against the uncondensed reference.

| Procedure | Runs | Stopped | Met strain target | Median error | Maximum error |
| --- | ---: | ---: | ---: | ---: | ---: |
| Exact subdomains | 32 | 32 | 32 | $7.37\times10^{-7}$ | $9.51\times10^{-7}$ |
| Raw neural stress and residual | 96 | 96 | 0 | 0.0451 | 1.9064 |
| Balanced neural stress and residual | 96 | 96 | 0 | 0.0306 | 1.2314 |
| Relative check with FE fallback | 96 | 96 | 96 | $7.37\times10^{-7}$ | $9.80\times10^{-7}$ |

The raw run uses the reaction from the unbalanced constitutive stress. The balanced run uses the projected stress but ignores its defect at exit. The guard requires $`\|g\|\le\|v\|/8`$, giving $c=10/7$ and a certified contraction factor $5/7$. It stops on the bound $`\|v\|/(2-c)`$ with $c=1$ for a full FE solve. Out of 1,912 inspected neural states, 208 passed directly, including 96 zero initial states. **1,704 required a full local FE fallback.** The success rate of the error test alone would obscure that cost.

A separate diagnostic uses opposite unresolved traces at $n=32$. Their 30 sensor values agree exactly. The prescribed lifts may differ, but the learned corrections coincide. By the triangle inequality one correction error must reach at least half the separation of the true corrections. The lower bound is 17.8225 in absolute weighted strain units and the observed errors are 17.8456 and 17.8538. This construction depends on the sensor map and on the lift.

### Local repair and IQN-ILS

<p align="center"><a href="effort.svg"><picture><source media="(max-width: 680px)" srcset="effort-mobile.svg"><img src="effort.svg" width="1080" alt="Held-out field accuracy by spectrum and mesh, and cumulative outer updates and local checks under five policies"></picture></a></p>

**Fig. 5.** Panel (a) uses the first lift and 128 held-out traces per grid and spectrum. The horizontal coordinate counts the $n$ intervals in the middle strip. The bands span three seed medians. Panel (b) counts work in the original 96 learned runs with local repair. Each check includes one reference backsolve. A rejected trial is charged. These counts omit model evaluation, setup, linear algebra outside the checks and wall-clock costs. The ordinate in (a) gives the median relative strain error.

Use the preceding repaired field plus either the difference of two predictions or the harmonic lift of the trace increment. Starting from this guess, `repair.py` iterates the local correction to the absolute or relative threshold. It never needs a new nonlinear factorization. In `robust.py` we vary $`\eta=\|g\|_{\mathrm{allowed}}/\|v\|`$ across $1/32,1/16,1/8,3/16,15/64$, using the equivalent product inequality even at zero. There are 96 new load cases, three predictors and five thresholds. All 1,440 runs meet the target, with maximum error $9.68\times10^{-7}$ rounded upward.

The acceleration step uses at most eight consecutive differences of normalized states and residuals. The least-squares coefficients $\alpha$ determine the step $s$ through

```math
\begin{gathered} \|\Delta V\alpha-v\|_2=\min_a\|\Delta V a-v\|_2,\\[7pt]
s=\tfrac12 v+(\Delta Y-\tfrac12\Delta V)\alpha . \end{gathered}
```

The numerical least-squares solve uses a relative singular cutoff of $10^{-8}$. We choose $\theta=0.95$. The prior rule checks the entire proposal. Clipping uses 24 bisections toward $v/2$. Rechecking evaluates a repaired candidate and applies the second test or the terminal certificate.

| Policy | Neural updates | Neural checks | Classical updates | Classical checks |
| --- | ---: | ---: | ---: | ---: |
| Fixed | 1,835 | 5,395 | 612 | 1,275 |
| Prior test | 1,835 | 5,395 | 612 | 1,275 |
| Clipped | 1,531 | 4,823 | 511 | 1,147 |
| Rechecked | 702 | 3,530 | 243 | 816 |
| Unguarded IQN-ILS | 700 | 3,488 | 245 | 809 |

Neural columns aggregate **96** runs and classical harmonic transport aggregates **32**. Compare policies within a column. Rechecking rejected 10 of 606 learned trials, including terminal trials in the denominator. The prior test accepted no full extrapolations. Unguarded performance on these loads gives no convergence guarantee.

### Cost of the neural prediction and correction

The harmonic lift $H_i x$ is available from the same reference operator used for repair. Train a correction about this lift instead of the straight interpolation. At $n=32$ the median of the three held-out seed medians drops from 0.05001 to 0.03290 on smooth traces and from 2.31649 to 0.17387 on rough traces. The latter use amplitudes proportional to $k^{-0.65}$ through mode 19, clipped to $n-1$. On the original 96 runs, rechecked harmonic-lift predictions use 699 updates and 2,411 checks, just below $3\times816$ checks for the classical baseline.

On a fresh paired test use $n=8,16,32,64$, two spectra, 12 draws each, and all three seeds for each learned model. The neutral comparison repeats the deterministic baseline three times arithmetically.

| Starting rule | Updates over 288 equivalents | Checks | Loads with fewer / equal / more checks than classical |
| --- | ---: | ---: | ---: |
| Harmonic transport | 2,268 | 7,464 | — |
| Network with straight lift | 2,197 | 12,171 | 2 / 2 / 92 |
| Network with harmonic lift | 2,233 | 7,775 | 27 / 7 / 62 |

The harmonic network needs **4.17% more checks** than harmonic transport on this test. Prediction accuracy improved markedly, yet even this limited accounting gives no consistent speed advantage. We make no wall-clock speedup claim.

### Different constitutive laws

`materials.py` changes all three subdomains. One test uses $\sigma(d)=d+2P_a(d)$ with physical radii 0.07, 0.18 and 0.29, scaled by the square root of element area in weighted coordinates. A second uses $2d+Jd$ on the outside and $2d-Jd$ inside, where $J$ rotates by 90 degrees. Both fit $m=2,r=1$. We test three loads on eight grids with harmonic transport or the mismatched harmonic network from seed 617, with or without rechecked acceleration. All 192 runs meet the full strain target against a separately assembled reference, with maximum error below $8.93\times10^{-7}$.

| Material | Start | Fixed updates / checks | Rechecked updates / checks |
| --- | --- | ---: | ---: |
| Radial | Classical | 458 / 928 | 218 / 921 |
| Radial | Learned | 458 / 1,185 | 220 / 1,069 |
| Skew | Classical | 401 / 425 | 225 / 316 |
| Skew | Learned | 401 / 782 | 225 / 587 |

The results separate the effect of the accelerator from that of the initializer. For the first row, halving the number of outer iterations saves only seven checks.

## A three-dimensional checkpoint test

<p align="center"><a href="tube.svg"><picture><source media="(max-width: 680px)" srcset="tube-mobile.svg"><img src="tube.svg" width="1080" alt="Quarter-tube cross sections from the full quadratic solve and the learned coupling with their difference, the coupling residual and interface error"></picture></a></p>

**Fig. 6.** The section at $z=2$ samples 15,385 points in each subdomain, slightly inside the faceted walls. The first two panels show $10^3\lVert u\rVert_2$ on a common scale. The third shows $10^3\lVert u-u_{\mathrm{FE}}\rVert_2$. The hybrid reconstruction combines the learned inner nodal field with an outer Dirichlet FE solve at the final iterate. No averaging across the seam is used. The residual and trace error are normalized by the Euclidean norm of the reference trace. $k$ counts interface updates. Both color scales are in units of $10^{-3}$.

### Network and finite element models for the tube

We use [Wang, Gupta, Ruan and Goswami, Sections 2 and 3.4, Case 5](https://arxiv.org/html/2606.08796) and the [published inner and outer tube meshes and DeepONet weights at a fixed revision](https://github.com/Centrum-IntelliPhysics/Time-Marching-Non-overlapping-Neural-operator-FE-Coupling/tree/c912947b9d9f2d143494ee281e9e367567b8a6fc/Non_overlapping_cylinder_3D). This part evaluates an existing checkpoint. It is independent of our six strip training runs. We implement our own numerical comparison for the static configuration. These measurements describe our discretization, input ordering, traction integration and iteration. They should not be attributed to the paper.

The quarter tube has radii 1, 2 and 4 and height 4. We use small-strain isotropic elasticity with $E=0.0021,\ \nu=0.3$. The inner wall carries $(0.01x^2,0.01y^2,0.005(z-4)z)$. Normal components vanish on the two symmetry planes and both ends. The outer wall is free. The volume meshes have 195,958 and 28,845 tetrahedra. We use straight-sided geometry for both polynomial degrees.

* **P1.** Assemble the stiffness explicitly. Tie coincident vertices. Supply interpolated edge values to the neural sensors. The coupled matrix has 125,418 displacement components before constraints.
* **P2.** Use vertex and edge unknowns, with a matrix-free action and a linear auxiliary correction plus edge scaling. The assembled nodal tie has 319,543 nodes and 882,928 free components. Check the restriction to P1 and solve to a relative linear residual of $9.25\times10^{-11}$. The residual force balance of this reference is $2.65\times10^{-9}$ in the normalization below.

The branch input pairs positions in the checkpoint ordering with the displacements multiplied by 500. The trunk gives spatial basis functions. We divide the contracted displacement by 500 and differentiate at fixed branch data. With $`\varepsilon=\mathrm{sym}\,\nabla u`$ and outward radial unit normal $n_i$, the predictions supply

```math
t_i=(2\mu\varepsilon+\lambda\mathrm{tr}(\varepsilon)I)n_i,
\qquad f_o=-M_\Gamma t_i .
```

Here $M_\Gamma$ integrates the nodal traction interpolant in the tied calculation. The sign sends the opposite load to the outer subdomain. At the P2 reference displacement the relative force discrepancy is 0.18751. Reversing the sign would give 1.98988. This comparison tests the assembled reaction directly.

### Finite element residual at the coupled fixed point

Let $T(x)$ denote the returned exterior trace. We track $`\|T(x)-x\|_2/\|x_*\|_2`$ and $`\|x-x_*\|_2/\|x_*\|_2`$, where $`x_*`$ is the tied FE reference for the given degree. This normalization deliberately uses the known reference for diagnosis. At exit, impose the same candidate $x$ on both FE subdomains, recompute their Dirichlet reactions on free components and report

```math
\rho_{\mathrm{FE}}(x)=
\frac{\|f_i^{\mathrm{FE}}(x)+f_o^{\mathrm{FE}}(x)\|_2}{\|f_i^{\mathrm{FE}}(x_*)\|_2}.
```

| Degree | Relaxation 0.1 | Depth-eight IQN | Final IQN residual | Trace error | True force imbalance |
| --- | ---: | ---: | ---: | ---: | ---: |
| P1 | 118 steps | 23 steps | $8.81\times10^{-8}$ | 2.129% | 31.11% |
| P2 | 118 steps | 24 steps | $7.13\times10^{-8}$ | 2.094% | 23.16% |

The iteration starts at zero. Both columns target $10^{-7}$. The loop also stops if the relative trace error exceeds five or the iteration cap is reached. Relaxation 0.2 leaves the monitored neighbourhood in both discretizations. A finite excursion does not prove divergence. Here IQN accelerates the unguarded displacement fixed point. The strip certificate is not applied to these 3D runs.

At the P2 stopping point the relative nodal errors are 0.945% inside and 1.969% outside. The broken relative energy error is 2.303%, obtained by summing both local error quadratic forms before dividing by the reference energy and taking a square root. The learned inner trace also differs from the imposed iterate by 2.101% relative to the iterate. Small changes in the interface iterate alone do not certify either force balance or kinematic continuity.

### The two interface meshes

There are 4,000 shared vertex locations and 15,741 matched P2 locations, but **none of the 7,742 triangular faces has the same vertex triple**. Their 49 by 79 quadrilateral cells use opposite diagonals. Consequently even tied reference fields need not match between nodes. On the common chord geometry the relative $L^2$ jumps are $2.479\times10^{-4}$ for P1 and $3.265\times10^{-6}$ for P2. These jumps concern two interpolants of the same data. They differ from the network trace defect.

`bridge.py` reconstructs the face pairs. `mortar3.py` repeats both the FE reference solve and the coupling with an outer-to-inner displacement map and its work-conjugate force map. The integration uses the ideal common chord rectangles. Fixed components are restricted separately. For the sinusoidal probe, multiply the nodal pattern in Figure 1 by $\sin(\pi z/4)$ and use the axial component.

| P2 transfer | FE trace change from nodal tie | Retained probe norm | Hybrid trace error against its own reference | True force imbalance |
| --- | ---: | ---: | ---: | ---: |
| Nodal tie | 0 | 1 | 2.0935% | 23.162% |
| Variational projection | $4.280\times10^{-6}$ | 0.001358 | 2.0936% | 23.165% |
| One eighth nodal | $3.546\times10^{-6}$ | 0.125063 | 2.0936% | 23.165% |

The smooth reference is almost insensitive to this choice. The deliberately oscillatory probe is highly sensitive. The transfer change does not remove the much larger hybrid force discrepancy on this load.

### Dependence on sensor ordering

We checked the independent NumPy trunk derivative against centred differences and a separate PyTorch differentiation. For the latter, relative displacement and traction discrepancies are $1.70\times10^{-15}$ and $1.43\times10^{-14}$ in float64, and $8.75\times10^{-7}$ and $8.83\times10^{-6}$ in float32.

In this implementation two consecutive nonoverlapping averages each use complete groups of eight and discard any incomplete tail. Shared pointwise transformations sit between them. A global maximum over the resulting groups precedes the final branch layers. Permuting complete input pairs within each first group or permuting whole groups of 64 changes the measured traction by less than $2\times10^{-14}$ relatively. Randomly reordering the 15,680 retained pairs across groups changes it by a relative norm of **40.93**. This last perturbation is a stress test of the input representation.

[Sampling.tube](#sampling-graph) proves a structural fact for any such two-window map applied to 15,741 entries. The final 61 entries cannot influence any downstream function of the pooled output. If two true responses for the same retained prefix differ, at least one absolute prediction error is at least half their separation. This is a theorem about the specified map. Identifying the ordering and pooling in a concrete checkpoint is a separate code and data check.

`order.py` perturbs the omitted 183 free scalar components with opposite signs, each perturbation having norm 1% of the reference trace norm. Predictions coincide bit for bit. A homogeneous P2 solve in `omission.py` gives a reaction increment of norm **4.357 times** the reference inner reaction norm. By linearity this increment is half the separation for the two perturbed inputs. Thus even perfect performance at the central sample cannot resolve this deliberately concentrated pair. It does not estimate error frequency under the training distribution.

### Restarting the full solve

As an alternative use of the network, enforce the prescribed values again and run the same full P2 preconditioned CG solve. Initializing the free components at zero takes 119 iterations. The hybrid initializer takes 96. Interpolating the P1 reference takes 94. All reach a relative residual below $10^{-10}$. These counts omit the expense of constructing each initializer. The comparison gives a reason to keep the simpler coarse FE control in subsequent experiments.

## Literature and scope

The sources below address stability in the subdomain norm, information loss in trace transfer and residual tests for approximate solvers. Each entry specifies how the published hypotheses compare with the [interface results](../Interfaces/README.md) used here.

| Topic | Reference and location | Relation to this study |
| --- | --- | --- |
| Stability of discrete pairings | [Wohlmuth, 2002, pp. 995–1012, especially pp. 1002–1003](https://www.numdam.org/item/10.1051/m2an:2003002.pdf) | Choice and stability of multiplier spaces in mortar discretizations. Our example pairs two primal P2 traces on a particular pair of triangulations. It does not contradict stability theorems for other multiplier choices. |
| Projection and common refinement | [Farrell and Maddison, 2011](https://www.sciencedirect.com/science/article/pii/S0045782510002276) and [Gander and Japhet, 2013, Algorithm 932](https://www.unige.ch/~gander/Preprints/TOMS2013.pdf) | Galerkin transfer and the computation of grid intersections. Our crossed cell has an explicit four-triangle subdivision. |
| Reference norm | [Mardal and Winther, 2011](https://onlinelibrary.wiley.com/doi/abs/10.1002/nla.716) | Operator preconditioning motivates the choice of norm. Our contraction calculation assumes exact normalization by the discrete harmonic operator. |
| Nonlinear iteration | [Gantner, Haberl, Praetorius and Stiftner, Section 2, 2017 revision](https://arxiv.org/pdf/1611.05212) | Strong monotonicity, Lipschitz estimates and inexact stopping in adaptive FEM. The centered incremental bound and balanced-defect rule here have their own proof. |
| Interface acceleration | [Degroote et al., 2009](https://biblio.ugent.be/publication/533424) and [Zhang, O'Donoghue and Boyd, 2020](https://stanford.edu/~boyd/papers/nonexp_global_aa1.html) | Interface quasi-Newton updates and safeguarded acceleration. The two acceptance tests above are derived from the present error bounds. |
| Finite sensors | [Lanthaler, Mishra and Karniadakis, Section 3.5](https://arxiv.org/pdf/2102.09618) and [Qi et al., Section 3](https://arxiv.org/pdf/1612.00593) | Encoding error and symmetric set aggregation. The complete-window calculation depends on where grouping occurs in the evaluated branch. |
| Nonoverlapping FE–NO | [Wang et al., 2026, Algorithm 1 and Section 3.4](https://arxiv.org/html/2606.08796) and [associated implementation](https://github.com/Centrum-IntelliPhysics/Time-Marching-Non-overlapping-Neural-operator-FE-Coupling/tree/c912947b9d9f2d143494ee281e9e367567b8a6fc/Non_overlapping_cylinder_3D) | Static data and architecture. See `prepare_DeepONet_3D_tube_r_2_final_regularization.py` around lines 212–233 and `FE_NO_static_coupling_r_2_sigma_save_iters.py` around lines 181, 203–209, 421 and 547 for implementation choices. |

**Evidence and priority.** Searches for opposite diagonals, crossed triangular grids, quadratic cross-mass matrices, unstable discrete pairings, mortar multipliers and checkerboard modes informed the examples. We derived and checked the displayed estimates for this study. No claim of priority or exhaustive coverage is made. The Lean proof begins with the discrete forms. The analytic integration check, mesh interpretation, floating-point calculations and model diagnostics remain separately identified.

### Progress and next tests

1. The axial trial first gave a bound of order $N^{-1}$ on general arrays. A second summation by parts identified the lateral contribution on squares. The two-direction trial and a matching coercivity estimate then established the $N^{-2}$ order of the minimum. A subsequent proof covers mixed orientations with no vertically adjacent reversals. The rate statement uses the prescribed cell weights and reversal pattern.
2. A normalized iteration and a terminating correction policy cover arbitrary finite block counts under the stated hypotheses. Both estimates use the exact reference inverse and concern the discrete solution.
3. The paired tests retain a classical control because a better field predictor need not reduce work. More informative tests would separate setup time, inference, local factorizations and communications. For the tube, a future comparison should use a newly trained encoder that consumes every point and should retain the same force checks. No result here establishes that changing the encoder alone fixes the benchmark.

## Reproduce this study

The repository toolchain and manifest pin Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The supplement is self-contained in Markdown apart from earlier repository results, the stated software and the three public benchmark files. It introduces no new default Lake target. Run from a checkout containing the other supplements, without Python optimization. The following extractor creates a fresh directory and refuses to overwrite an existing one. Run this block as Python from the repository root.

```python
from pathlib import Path
import re,hashlib
s=Path("Supplements/Refinement/README.md").read_text(encoding="utf8")
p=Path("run-refinement")
p.mkdir(exist_ok=False)
files=re.findall(r"^```python ([a-zA-Z0-9_]+\.py)\n(.*?)^```$",s,re.M|re.S)
assert sorted(name for name,t in files)==['ablation.py', 'bridge.py', 'check40.py', 'coupled.py', 'factor.py', 'iqn.py', 'learn.py', 'materials.py', 'mesh.py', 'mortar3.py', 'motif_plot.py', 'motifs.py', 'omission.py', 'order.py', 'posterior.py', 'proofmap.py', 'quadratic.py', 'repair.py', 'restart.py', 'robust.py', 'section.py', 'sharp.py', 'spec_plot.py', 'spectrum.py', 'strip_plot.py', 'style.py', 'symbolic.py', 'tube.py', 'tube2.py', 'tube_plot.py', 'wave_plot.py', 'waves.py']
for name,src in files:
    (p/name).write_bytes(src.encode("utf8"))
print(len(files),"standalone files extracted")
```

### Proof replay and dependency graph

```sh
lake build DDM.Assembly Mathlib.Analysis.InnerProductSpace.PiL2
lake env python run-refinement/check40.py
```

Use the printed artifacts directory in place of `ARTIFACTS`. Keep the working directory at the repository root.

```sh
python run-refinement/proofmap.py "ARTIFACTS"
python run-refinement/proofmap.py "ARTIFACTS" DDM.Anchored.optimal_order DDM.Anchored.local_identity
python run-refinement/proofmap.py "ARTIFACTS" DDM.TrialAudit.terminates
```

The replay extracts the 53 supplementary modules, checks source hashes, rejects proof placeholders, compiles with implicit variable creation disabled and warnings treated as errors, runs `leanchecker -v`, inspects axiom dependencies, verifies the reference hashes and checks each displayed arrow against the corresponding proof body. This module count covers the supplementary chain starting with `Substructures`. The separate [core audit](../../Verification/README.md) supplies `Verification/kernel.json`.

| Verification record | Result |
| --- | --- |
| Core replay | 51 core mathematical modules replayed independently. The existing core export supplies 1,051 kernel declarations. |
| This chapter | 28 modules, 202 explicitly named theorems, 305 named declarations, 573 kernel declarations and 3,059 project reference pairs. |
| Supplementary replay | 1,595 kernel declarations and 7,886 reference pairs. All 19 distinct external project targets resolve to core declarations. |
| Merged graph | 2,646 unique kernel declarations, 10,826 distinct non-self ordered pairs, 9,927 with a body reference and 4,827 with a type reference. A further 17 typed self references are recorded separately. A pair can have both kinds. |
| Axioms observed | Only `propext`, `Classical.choice` and `Quot.sound`. The inventory counts declarations that pass the kernel and axiom checks. |

The graph counts cover the core and this supplementary chain. Other standalone examples embedded only in the [proof companion](../../docs/Proofs.md) are outside this export. For example, the replay reads the `Patches` module from the acceleration supplement, using its source hash to distinguish it from an earlier same-name demonstration in the [proof companion](../../docs/Proofs.md).

The recorded verification used the pinned, already built core, with successive clean-directory replay batches of 43, 7, 1, 1 and 1 modules. Earlier declarations and their checked source data were retained between batches. The distributed script performs these steps in one run. `dependency_graph.json` uses result-to-prerequisite pairs. `combined.json` and `combined.graphml` export the reverse direction for browsing, with self references recorded separately in the JSON. A topological sort checks the remaining graph. The query above traces the lower estimate from the main theorem to the cell identity. In the diagrams below an arrow points to a prerequisite.

### Numerical replay

Run the scripts from `run-refinement`. Two CPU environments were used. The proof scripts need only the standard library. Set `OMP_NUM_THREADS`, `MKL_NUM_THREADS` and `OPENBLAS_NUM_THREADS` to 1 before starting numerical work.

| Interpreter below | Tested environment |
| --- | --- |
| `python-fe` | Python 3.13.9, NumPy 2.3.5, SciPy 1.16.3, SymPy 1.14.0, Numba 0.62.1, PyAMG 5.4.1, Matplotlib 3.10.6 |
| `python-ml` | Python 3.12.12, NumPy 2.3.5, SciPy 1.17.0, PyTorch 2.10.0+cu130 on CPU |

Replace `python-fe` and `python-ml` with the corresponding interpreter paths. The commands are ordered so every input exists when it is needed. The strip and symbolic studies can run without the public benchmark data. The tube run uses substantial memory. Run the 3D jobs sequentially.

```sh
cd run-refinement
python-fe symbolic.py
python-fe factor.py
python-ml learn.py
python-ml coupled.py
python-ml repair.py
python-ml robust.py
python-ml iqn.py
python-ml posterior.py
python-ml ablation.py
python-ml materials.py
python-fe strip_plot.py

python-fe tube.py
python-fe quadratic.py
python-fe tube2.py
python-fe section.py
python-fe tube_plot.py
python-fe bridge.py
python-fe mortar3.py
python-fe restart.py
python-ml order.py
python-fe omission.py
python-fe waves.py
python-fe sharp.py
python-fe spectrum.py
python-fe wave_plot.py
python-fe spec_plot.py
python-fe motifs.py
python-fe motif_plot.py
```

`tube.py` downloads only the two meshes and the numeric checkpoint if absent, verifies their Git blob IDs and reads the array payload without executing pickle instructions. The original data and weights are not redistributed. The strip training commands regenerate all six sets of parameters. `mesh.py` and `style.py` are supporting imports.

The numerical replay in a second directory started with only the extracted programs and the three checked input files. Of 26 JSON results, 23 matched byte for byte. For `bridge.json`, `restart.json` and `tube.json` every key and discrete count matched, with maximum $\frac{|a-b|}{\max(1,|a|,|b|)}\lt 3.1\times10^{-12}$. All six SVG plots matched byte for byte on this machine. The programs also write 600 dpi PNGs and smaller previews. Floating-point order, library versions and fonts can change exact bytes on other systems.

## Formal inventory

Each arrow in the small diagrams runs from a result to a declaration used in its proof body. These views omit external prerequisites. The full export distinguishes type references, proof references, definition bodies and self references. Node and edge counts include compiler-generated declarations. The last column counts distinct referenced project targets per declaration, including self references.

| Module | Named theorems | Named declarations | Kernel declarations | Reference pairs |
| --- | ---: | ---: | ---: | ---: |
| [StressBall](#stressball-graph) | 12 | 14 | 15 | 40 |
| [Directional](#directional-graph) | 8 | 11 | 14 | 40 |
| [EnergyTrace](#energytrace-graph) | 10 | 15 | 16 | 70 |
| [GapCone](#gapcone-graph) | 9 | 9 | 10 | 48 |
| [NeuralTrace](#neuraltrace-graph) | 8 | 11 | 14 | 142 |
| [HarmonicBasis](#harmonicbasis-graph) | 7 | 9 | 13 | 54 |
| [UniformGrid](#uniformgrid-graph) | 5 | 6 | 6 | 53 |
| [LocalRepair](#localrepair-graph) | 5 | 7 | 9 | 53 |
| [FiniteExit](#finiteexit-graph) | 7 | 10 | 10 | 66 |
| [HybridSolve](#hybridsolve-graph) | 3 | 5 | 5 | 39 |
| [RawMesh](#rawmesh-graph) | 5 | 6 | 7 | 37 |
| [Inversion](#inversion-graph) | 6 | 7 | 8 | 31 |
| [SafeStep](#safestep-graph) | 5 | 7 | 8 | 49 |
| [Sampling](#sampling-graph) | 6 | 8 | 13 | 20 |
| [CrossedCell](#crossedcell-graph) | 7 | 24 | 92 | 405 |
| [AxialWave](#axialwave-graph) | 7 | 16 | 41 | 112 |
| [CrossedTrace](#crossedtrace-graph) | 12 | 21 | 49 | 234 |
| [TraceBlend](#traceblend-graph) | 9 | 13 | 39 | 237 |
| [TrialAudit](#trialaudit-graph) | 4 | 6 | 8 | 67 |
| [RadialLaw](#radiallaw-graph) | 5 | 7 | 7 | 25 |
| [Cancellation](#cancellation-graph) | 12 | 17 | 27 | 195 |
| [SideEstimate](#sideestimate-graph) | 9 | 9 | 10 | 106 |
| [Envelope](#envelope-graph) | 7 | 14 | 20 | 50 |
| [Taper](#taper-graph) | 5 | 11 | 25 | 195 |
| [MixedBound](#mixedbound-graph) | 8 | 10 | 13 | 155 |
| [Anchored](#anchored-graph) | 9 | 10 | 65 | 338 |
| [BlendRate](#blendrate-graph) | 6 | 9 | 13 | 92 |
| [Alternating](#alternating-graph) | 6 | 13 | 16 | 106 |
| **Total** | 202 | 305 | 573 | 3059 |

### StressBall graph

Centered increments yield strong monotonicity and a sector inequality. A Euclidean norm is derived from the squared dot product used by the earlier supplements.

<p id="chapter-route-43" align="center"><a href="../../Visualization/routes/chapter-route-43.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-43-mobile.svg"><img src="../../Visualization/routes/chapter-route-43.svg" width="1080" alt="Stress increments and secants"></picture></a></p><p><strong>Fig. A1.</strong> Stress increments and secants.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    triangle --> euclidean
    dilation --> euclidean
    size_iff --> size_nn
    size_iff --> size_sq
    size_iff --> square_iff
    slope --> secant_iff
    law_of_centered --> secant_iff
    law_of_centered --> slope
    independent --> scalar_centered
```</pre></details>

<details>
<summary>Lean 4 · StressBall</summary>

```lean4 StressBall
module
public import FreeTrace

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly
namespace DDM.StressBall

variable {J : Type} [Fintype J] {m r : ℝ}

def size (x : J → ℝ) := Real.sqrt (L2 x)

theorem size_nn (x : J → ℝ) : 0 ≤ size x := Real.sqrt_nonneg _

theorem size_sq (x : J → ℝ) : size x ^ 2 = L2 x := Real.sq_sqrt (l2_nn _)

theorem euclidean (x : J → ℝ) : size x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ := by
  have h := metric_square (WithLp.toLp 2 x) (0 : EuclideanSpace ℝ J)
  rw [dist_zero_right] at h
  change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖^2 = L2 (x-0) at h
  rw [sub_zero] at h
  rw [size,← h,Real.sqrt_sq (norm_nonneg _)]

theorem triangle (x y : J → ℝ) : size (x+y) ≤ size x + size y := by
  rw [euclidean,euclidean,euclidean]
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ J) (WithLp.toLp 2 y)

theorem dilation (hm : 0 ≤ m) (x : J → ℝ) : size (m • x) = m * size x := by
  rw [euclidean,euclidean]
  change ‖m • (WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ = _
  rw [norm_smul,Real.norm_of_nonneg hm]

theorem square_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x^2 ≤ y^2 ↔ x ≤ y :=
  ⟨fun h => le_of_sq_le_sq h hy,fun h => pow_le_pow_left₀ hx h 2⟩

theorem size_iff (x : J → ℝ) {t : ℝ} (ht : 0 ≤ t) : size x ≤ t ↔ L2 x ≤ t^2 := by
  rw [← square_iff (size_nn _) ht,size_sq]

def Centered (F : (J → ℝ) → J → ℝ) (m r : ℝ) : Prop :=
  ∀ x y, L2 (F x-F y-m • (x-y)) ≤ r^2 * L2 (x-y)

theorem secant_iff (d s : J → ℝ) :
    L2 (s-m • d) ≤ r^2 * L2 d ↔
    L2 s+(m-r)*(m+r)*L2 d ≤ 2*m*(d ⬝ᵥ s) := by
  rw [step_square,dotProduct_comm]
  constructor <;> intro h <;> linarith only [h]

theorem slope {d s : J → ℝ} (hr : 0 ≤ r)
    (h : L2 (s-m • d) ≤ r^2 * L2 d) : (m-r)*L2 d ≤ d ⬝ᵥ s := by
  rcases hr.eq_or_lt with he|hp
  · subst r
    have h0 : s-m • d = 0 := dotProduct_self_eq_zero.mp
      (le_antisymm (by simp only [sq,zero_mul] at h; exact h) (l2_nn _))
    rw [sub_eq_zero.mp h0, dotProduct_smul, smul_eq_mul, sub_zero]
    exact le_rfl
  · have h0 := l2_nn (s-(m-r) • d)
    rw [step_square,dotProduct_comm] at h0
    apply le_of_mul_le_mul_left _ hp
    linarith only [h0,(secant_iff d s).mp h]

theorem law_of_centered {F : (J → ℝ) → J → ℝ} (hr : 0 ≤ r) (hm : r < m)
    (h : Centered F m r) : Law F (m-r) (m+r) := by
  refine ⟨sub_pos.mpr hm,by linarith,?_⟩
  intro x y
  have h1 := slope hr (h x y)
  have h2 := (secant_iff _ _).mp (h x y)
  refine ⟨h1,?_⟩
  have h3 := l2_nn (F x-F y-(m+r) • (x-y))
  rw [step_square,dotProduct_comm] at h3
  have high : (x-y) ⬝ᵥ (F x-F y) ≤ (m+r)*L2 (x-y) := by
    rcases hr.eq_or_lt with he|hp
    · subst r
      have h0 := h x y
      have hq : F x-F y-m • (x-y) = 0 := dotProduct_self_eq_zero.mp
        (le_antisymm (by simp only [sq,zero_mul] at h0; exact h0) (l2_nn _))
      rw [sub_eq_zero.mp hq, dotProduct_smul,smul_eq_mul,add_zero]
      exact le_rfl
    · apply le_of_mul_le_mul_left _ hp
      linarith only [h3,h2]
  linarith only [h2,mul_le_mul_of_nonneg_left high (sub_pos.mpr hm).le]

theorem scalar_centered {φ : ℝ → ℝ} (h : ScalarSector φ (m-r) (m+r)) (x y : ℝ) :
    (φ x-φ y-m*(x-y))^2 ≤ r^2*(x-y)^2 := by
  have aux (a b : ℝ) (hab : b ≤ a) :
      (φ a-φ b-m*(a-b))^2 ≤ r^2*(a-b)^2 := by
    obtain ⟨hl,hu⟩ := h a b hab
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rcases le_total y x with hxy|hyx
  · exact aux x y hxy
  · linarith only [aux y x hyx]

theorem independent (φ : J → ℝ → ℝ)
    (h : ∀ j, ScalarSector (φ j) (m-r) (m+r)) :
    Centered (fun x j => φ j (x j)) m r := by
  intro x y
  unfold L2 dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [sq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
    scalar_centered (h j) (x j) (y j)

end DDM.StressBall
```

</details>

### Directional graph

Linear contractions, vector projections and a one-sided directional law supply concrete centered materials.

<p id="chapter-route-44" align="center"><a href="../../Visualization/routes/chapter-route-44.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-44-mobile.svg"><img src="../../Visualization/routes/chapter-route-44.svg" width="1080" alt="Direction-dependent corrections"></picture></a></p><p><strong>Fig. A2.</strong> Direction-dependent corrections. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    firm_pullback --> adjoint
    centered_map --> firm_pullback
    component_firm --> scalar_firm
    unilateral --> centered_map
    unilateral --> component_firm
    unilateral --> positive_part
    tilted --> adjoint
```</pre></details>

<details>
<summary>Lean 4 · Directional</summary>

```lean4 Directional
module
public import StressBall

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall
namespace DDM.Directional

variable {J K : Type} [Fintype J] [Fintype K] {m r : ℝ}

def Nonexpanding (R : Matrix K J ℝ) : Prop := ∀ x, L2 (R *ᵥ x) ≤ L2 x

def Firm (F : (K → ℝ) → K → ℝ) : Prop :=
  ∀ x y, L2 (F x-F y) ≤ (x-y) ⬝ᵥ (F x-F y)

def responseMap (m r : ℝ) (R : Matrix K J ℝ) (F : (K → ℝ) → K → ℝ)
    (h : K → ℝ) (b x : J → ℝ) :=
  (m-r) • x + (2*r) • (Rᴴ *ᵥ F (R *ᵥ x + h)) + b

theorem adjoint {R : Matrix K J ℝ} (h : Nonexpanding R) : Nonexpanding Rᴴ := by
  intro x
  simpa only [one_mul] using
    adjoint_bound (G := R) (show (0:ℝ)<1 by norm_num) (fun u => by rw [one_mul];exact h u) x

theorem firm_pullback {R : Matrix K J ℝ} {F : (K → ℝ) → K → ℝ}
    (h : Nonexpanding R) (hf : Firm F) (b : K → ℝ) :
    Firm (fun x => Rᴴ *ᵥ F (R *ᵥ x+b)) := by
  intro x y
  have ht := hf (R *ᵥ x+b) (R *ᵥ y+b)
  rw [add_sub_add_right_eq_sub,← mulVec_sub] at ht
  rw [← mulVec_sub,scatter]
  exact (adjoint h _).trans ht

theorem centered_map {R : Matrix K J ℝ} {F : (K → ℝ) → K → ℝ}
    (h : Nonexpanding R) (hf : Firm F) (d : K → ℝ) (b : J → ℝ) :
    Centered (responseMap m r R F d b) m r := by
  intro x y
  let z := Rᴴ *ᵥ F (R *ᵥ x+d)-Rᴴ *ᵥ F (R *ᵥ y+d)
  have hz : L2 z ≤ (x-y) ⬝ᵥ z := firm_pullback h hf d x y
  have he : responseMap m r R F d b x-responseMap m r R F d b y-m • (x-y) =
      (-r) • (x-y) + (2*r) • z := by
    unfold responseMap z
    rw [add_sub_add_right_eq_sub,add_sub_add_comm,← smul_sub,← smul_sub,sub_smul,neg_smul]
    abel
  rw [he,SecantLaw.expand]
  nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg r)]

theorem scalar_firm {φ : ℝ → ℝ} (hf : ScalarSector φ 0 1) (x y : ℝ) :
    (φ x-φ y)*(φ x-φ y) ≤ (x-y)*(φ x-φ y) := by
  have aux (a b : ℝ) (ht : b ≤ a) : (φ a-φ b)*(φ a-φ b) ≤ (a-b)*(φ a-φ b) := by
    obtain ⟨hp,hq⟩ := hf a b ht
    simp only [zero_mul] at hp
    simp only [one_mul] at hq
    exact mul_le_mul_of_nonneg_right hq hp
  rcases le_total y x with h|h
  · exact aux x y h
  · linarith only [aux y x h]

theorem component_firm (φ : K → ℝ → ℝ) (hf : ∀ j, ScalarSector (φ j) 0 1) :
    Firm (fun x j => φ j (x j)) := by
  intro x y
  exact Finset.sum_le_sum fun i _ => scalar_firm (hf i) (x i) (y i)

theorem positive_part : ScalarSector (fun t : ℝ => max t 0) 0 1 := by
  intro x y h
  dsimp only
  rcases le_total 0 y with hy|hy
  · rw [max_eq_left (hy.trans h),max_eq_left hy]
    constructor <;> linarith
  · rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right hy]
      constructor <;> linarith
    · rw [max_eq_right hx,max_eq_right hy]
      constructor <;> linarith

theorem unilateral {R : Matrix K J ℝ} (h : Nonexpanding R) :
    Centered (fun x => x + (2:ℝ) • (Rᴴ *ᵥ (fun j => max ((R *ᵥ x) j) 0))) 2 1 := by
  have H := centered_map (m := 2) (r := 1) h
    (component_firm (fun _ t => max t 0) (fun _ => positive_part)) 0 0
  intro x y
  specialize H x y
  norm_num [responseMap] at H ⊢
  exact H

theorem tilted {R U : Matrix K J ℝ} (h : Nonexpanding R) (hu : Nonexpanding U)
    (d : K → ℝ) (b : J → ℝ) :
    Centered (fun x => m • x + r • (Uᴴ *ᵥ (R *ᵥ x + d)) + b) m r := by
  intro x y
  rw [add_sub_add_right_eq_sub,add_sub_add_comm,← smul_sub,← smul_sub,
    ← mulVec_sub,add_sub_add_right_eq_sub,← mulVec_sub,add_sub_cancel_left]
  rw [show ∀ u : J → ℝ, L2 (r • u) = r^2*L2 u by
    intro u
    simp only [L2,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring]
  exact mul_le_mul_of_nonneg_left ((adjoint hu _).trans (h _)) (sq_nonneg r)

end DDM.Directional
```

</details>

### EnergyTrace graph

A harmonic frame preserves trace energy. Virtual work links the normalized force to the assembled stress.

<p id="chapter-route-45" align="center"><a href="../../Visualization/routes/chapter-route-45.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-45-mobile.svg"><img src="../../Visualization/routes/chapter-route-45.svg" width="1080" alt="Trace energy and virtual work"></picture></a></p><p><strong>Fig. A3.</strong> Trace energy and virtual work.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    squared --> inner_pack
    shifted --> squared
    dual --> inner_pack
    dual --> squared
    split --> squared
    dominates --> split
    work --> inner_pack
    assemble --> squared
    assemble --> shifted
```</pre></details>

<details>
<summary>Lean 4 · EnergyTrace</summary>

```lean4 EnergyTrace
module
public import Directional

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall
namespace DDM.EnergyTrace

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

def pack (p : ∀ i, S i → ℝ) : (Σ i, S i) → ℝ := fun j => p j.1 j.2

theorem inner_pack (p q : ∀ i, S i → ℝ) :
    pack p ⬝ᵥ pack q = ∑ i, p i ⬝ᵥ q i := by
  unfold dotProduct
  rw [Fintype.sum_sigma]
  rfl

theorem squared (p : ∀ i, S i → ℝ) : L2 (pack p) = ∑ i, L2 (p i) :=
  inner_pack p p

theorem shifted {p q : ∀ i, S i → ℝ} (m : ℝ) :
    L2 (pack p-m • pack q) = ∑ i, L2 (p i-m • q i) :=
  squared (fun i => p i-m • q i)

def Isometry (B : ∀ i, Matrix (S i) J ℝ) : Prop :=
  ∀ y, (∑ i, L2 (B i *ᵥ y)) = L2 y

def Harmonic (G : ∀ i, Matrix (S i) (I i) ℝ) (B : ∀ i, Matrix (S i) J ℝ) : Prop :=
  ∀ i y, (G i)ᴴ *ᵥ (B i *ᵥ y) = 0

def Geometry : Prop := Isometry A.B ∧ Harmonic A.G A.B

theorem gram {B : ∀ i, Matrix (S i) J ℝ} [DecidableEq J]
    (h : ∑ i, (B i)ᴴ * B i = 1) : Isometry B := by
  intro y
  have hy (i : ι) : L2 (B i *ᵥ y) = y ⬝ᵥ (((B i)ᴴ * B i) *ᵥ y) := by
    rw [← mulVec_mulVec,scatter]
    rfl
  simp_rw [hy]
  rw [← dotProduct_sum,← sum_mulVec,h,one_mulVec]
  rfl

theorem dual (hi : Isometry A.B) (s : ∀ i, S i → ℝ) :
    L2 (force A s) ≤ L2 (pack s) := by
  let v := force A s
  have h := l2_nn (pack (fun i => A.B i *ᵥ v)- (1:ℝ) • pack s)
  rw [step_square,inner_pack,squared,← sum_work,hi] at h
  change 0 ≤ L2 v - 2*1*L2 v + 1^2*L2 (pack s) at h
  change L2 v ≤ L2 (pack s)
  linarith

theorem split (hg : Geometry A) (x z : J → ℝ) (u b : ∀ i, I i → ℝ) :
    L2 (pack (field A x u-field A z b)) =
    (∑ i, L2 (A.G i *ᵥ (u i-b i))) + L2 (x-z) := by
  rw [squared,← hg.1 (x-z),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : (field A x u-field A z b) i =
      A.G i *ᵥ (u i-b i)+A.B i *ᵥ (x-z) := by
    simp only [Pi.sub_apply,field,WeakReaction.strain,mulVec_sub]
    abel
  rw [he,CoupledGuard.sum_square,← scatter (A.G i),hg.2,dotProduct_zero,mul_zero,add_zero]

theorem dominates (hg : Geometry A) (x z : J → ℝ) (u b : ∀ i, I i → ℝ) :
    L2 (x-z) ≤ L2 (pack (field A x u-field A z b)) := by
  rw [split A hg]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => l2_nn _)

theorem work {p q : ∀ i, S i → ℝ} (hp : staticField A p) (hq : staticField A q)
    (x z : J → ℝ) (u b : ∀ i, I i → ℝ) :
    pack (field A x u-field A z b) ⬝ᵥ pack (p-q) = (x-z) ⬝ᵥ (force A p-force A q) := by
  rw [inner_pack,assemble_work A hp hq x z u b]
  rfl

def Materials (m r : ℝ) : Prop := ∀ i, Centered (A.σ i) m r

theorem assemble {m r : ℝ} (h : Materials A m r) (a b : ∀ i, S i → ℝ) :
    L2 (pack (fun i => A.σ i (a i)-A.σ i (b i))-m • pack (a-b)) ≤
    r^2*L2 (pack (a-b)) := by
  rw [shifted,squared, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i (a i) (b i)

theorem project_estimate {K : Type} [Fintype K] {m c : ℝ} (hc : 0 ≤ c) (hm : c < m)
    {e v : J → ℝ} {d s : K → ℝ}
    (hd : L2 e ≤ L2 d) (hs : L2 v ≤ L2 s)
    (hw : d ⬝ᵥ s = e ⬝ᵥ v)
    (h : L2 (s-m • d) ≤ c^2*L2 d) :
    L2 (v-m • e) ≤ c^2*L2 e := by
  have h1 := (secant_iff d s).mp h
  rw [hw] at h1
  rw [secant_iff]
  exact (add_le_add hs (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (sub_nonneg.mpr hm.le) (add_nonneg (hc.trans hm.le) hc)))).trans h1

end DDM.EnergyTrace
```

</details>

### GapCone graph

The constitutive defect can be absorbed into a larger incremental ball. Absolute error control holds before testing the relative defect.

<p id="chapter-route-46" align="center"><a href="../../Visualization/routes/chapter-route-46.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-46-mobile.svg"><img src="../../Visualization/routes/chapter-route-46.svg" width="1080" alt="An interface bound for the constitutive defect"></picture></a></p><p><strong>Fig. A4.</strong> An interface bound for the constitutive defect.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    control --> dot_size
    shifted_error --> size_mul
    absolute --> control
    absolute --> shifted_error
    guard --> upper_size
    guard --> size_mul
    guard --> shifted_error
    bounds --> upper_size
    bounds --> size_mul
    bounds --> control
```</pre></details>

<details>
<summary>Lean 4 · GapCone</summary>

```lean4 GapCone
module
public import EnergyTrace

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace
namespace DDM.GapCone

variable {J K : Type} [Fintype J] [Fintype K] {m c r : ℝ}

theorem lower_size {x y : J → ℝ} (hm : 0 ≤ m) :
    m*size x ≤ size y+size (y-m • x) := by
  have h := triangle y (m • x-y)
  rw [add_sub_cancel] at h
  have hn : size (m • x-y) = size (y-m • x) := by
    rw [← neg_sub,euclidean,euclidean]
    change ‖-(WithLp.toLp 2 (y-m • x) : EuclideanSpace ℝ J)‖ = _
    exact norm_neg _
  rw [dilation hm,hn] at h
  exact h

theorem upper_size {x y : J → ℝ} (hm : 0 ≤ m) :
    size y ≤ size (y-m • x)+m*size x := by
  have h := triangle (y-m • x) (m • x)
  rwa [sub_add_cancel,dilation hm] at h

theorem size_mul {x y : J → ℝ} (hr : 0 ≤ r) :
    L2 x ≤ r^2*L2 y ↔ size x ≤ r*size y := by
  rw [size_iff _ (mul_nonneg hr (size_nn _)),mul_pow,size_sq]

theorem dot_size (x y : J → ℝ) : x ⬝ᵥ y ≤ size x*size y := by
  by_cases hx : x=0
  · simp [hx,size,L2]
  have hp : 0 < size x := lt_of_le_of_ne (size_nn _) (by
    intro h0
    apply hx
    apply dotProduct_self_eq_zero.mp
    change L2 x = 0
    rw [← size_sq,← h0]
    norm_num)
  have h := l2_nn (size y • x+(-size x) • y)
  rw [SecantLaw.expand,← size_sq x,← size_sq y] at h
  by_cases hy : y=0
  · simp [hy,size,L2]
  have hp' : 0 < size y := lt_of_le_of_ne (size_nn _) (by
    intro h0
    apply hy
    apply dotProduct_self_eq_zero.mp
    change L2 y = 0
    rw [← size_sq,← h0]
    norm_num)
  apply le_of_mul_le_mul_left _ (mul_pos hp hp')
  linarith only [h]

theorem control {d s : K → ℝ} {e v : J → ℝ}
    (hd : L2 e ≤ L2 d) (hw : d ⬝ᵥ s = e ⬝ᵥ v) :
    m * size d ≤ size v + size (s-m • d) := by
  by_cases h : size d = 0
  · rw [h,mul_zero]
    exact add_nonneg (size_nn _) (size_nn _)
  have hp := lt_of_le_of_ne (size_nn d) (Ne.symm h)
  have hh := dot_size (s-m • d) (-d)
  rw [dotProduct_neg,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm s d,hw,show size (-d)=size d by simp [size,L2]] at hh
  have hz := (dot_size e v).trans (mul_le_mul_of_nonneg_right
    ((square_iff (size_nn e) (size_nn d)).mp (by rwa [size_sq,size_sq])) (size_nn v))
  apply le_of_mul_le_mul_left _ hp
  change -(e ⬝ᵥ v-m*L2 d) ≤ _ at hh
  rw [← size_sq d] at hh
  linarith only [hh,hz]

theorem shifted_error {d s g : K → ℝ} (hr : 0 ≤ r)
    (hs : L2 (s+g-m • d) ≤ r^2*L2 d) :
    size (s-m • d) ≤ r*size d+size g := by
  have h := (triangle (s+g-m • d) (-g)).trans
    (add_le_add_left ((size_mul hr).mp hs) _)
  rwa [show s+g-m • d+-g = s-m • d by abel,
    show size (-g)=size g by simp [size,L2]] at h

theorem absolute {d s g : K → ℝ} {e v : J → ℝ}
    (hr : 0 ≤ r) (hd : L2 e ≤ L2 d) (hw : d ⬝ᵥ s = e ⬝ᵥ v)
    (hs : L2 (s+g-m • d) ≤ r^2*L2 d) :
    (m-r)*size d ≤ size v+size g := by
  linarith only [control (m := m) hd hw,shifted_error hr hs]

theorem guard {d s g : K → ℝ} {v : J → ℝ} (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m)
    (hv : L2 v ≤ L2 s) (hs : L2 (s+g-m • d) ≤ r^2*L2 d)
    (test : (m+c)*size g ≤ (c-r)*size v) :
    L2 (s-m • d) ≤ c^2*L2 d := by
  have hmc := (hr.trans hc).trans hm.le
  have hv' : size v ≤ size (s-m • d)+m*size d :=
    ((square_iff (size_nn v) (size_nn s)).mp (by rwa [size_sq,size_sq])).trans
      (upper_size hmc)
  rw [size_mul (hr.trans hc)]
  apply le_of_mul_le_mul_left _ (show 0 < m+r by linarith)
  have hu := mul_le_mul_of_nonneg_left (shifted_error hr hs)
    (add_nonneg hmc (hr.trans hc))
  linarith only [hu,test,mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr hc)]

theorem bounds {d s : K → ℝ} {e v : J → ℝ}
    (hc : 0 ≤ c) (hm : c < m) (hd : L2 e ≤ L2 d) (hv : L2 v ≤ L2 s)
    (hw : d ⬝ᵥ s = e ⬝ᵥ v) (hs : L2 (s-m • d) ≤ c^2*L2 d) :
    (m-c)*size d ≤ size v ∧ size v ≤ (m+c)*size e ∧
      size (e-m⁻¹ • v) ≤ c/m*size e := by
  have ht := project_estimate hc hm hd hv hw hs
  have hp := hc.trans_lt hm
  refine ⟨by linarith only [control (m := m) hd hw,(size_mul hc).mp hs],?_,?_⟩
  · linarith only [(size_mul hc).mp ht,upper_size (x := e) (y := v) hp.le]
  · rw [show e-m⁻¹ • v = m⁻¹ • (m • e-v) by
          rw [smul_sub,inv_smul_smul₀ hp.ne'],dilation (inv_nonneg.mpr hp.le),
        show size (m • e-v) = size (v-m • e) by
          rw [← neg_sub]
          exact (show ∀ t : J → ℝ, size (-t) = size t by
            intro t
            simp [size,L2]) _,div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left ((size_mul hc).mp ht) (inv_nonneg.mpr hp.le)]

end DDM.GapCone
```

</details>

### NeuralTrace graph

The exact response has a unique solution. Equilibrated surrogate states give a full-field certificate and a guarded step.

<p id="chapter-route-47" align="center"><a href="../../Visualization/routes/chapter-route-47.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-47-mobile.svg"><img src="../../Visualization/routes/chapter-route-47.svg" width="1080" alt="Equilibrium with a learned trace"></picture></a></p><p><strong>Fig. A5.</strong> Equilibrium with a learned trace.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    unique --> exact_ball
    certificate --> gap_identity
    certificate --> transfer
    guarded --> gap_identity
    guarded --> transfer
    exact_step --> always_pass
    exact_step --> guarded
```</pre></details>

<details>
<summary>Lean 4 · NeuralTrace</summary>

```lean4 NeuralTrace
module
public import GapCone

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace DDM.GapCone
namespace DDM.NeuralTrace

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

variable {m r c : ℝ}

def defect (x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) :=
  pack (fun i => A.σ i (field A x u i)-p i)

def strains (x z : J → ℝ) (u : ∀ i, I i → ℝ) :=
  pack (field A x u - field A z (recover A z))

def Pass (m r c : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) : Prop :=
  staticField A p ∧ (m+c)*size (defect A x u p) ≤ (c-r)*size (force A p-f)

theorem exact_ball (hg : Geometry A) (ht : Materials A m r) (hr : 0 ≤ r) (hm : r < m) :
    Centered (response A) m r := by
  intro x z
  have hd := dominates A hg x z (recover A x) (recover A z)
  have hv := dual A hg.1 (stress A x-stress A z)
  rw [force_sub] at hv
  exact project_estimate hr hm hd hv
    (work A (balanced A x) (balanced A z) x z (recover A x) (recover A z))
    (assemble A ht (field A x (recover A x)) (field A z (recover A z)))

theorem unique (hg : Geometry A) (ht : Materials A m r) (hr : 0 ≤ r) (hm : r < m)
    (f : J → ℝ) : ∃! z, response A z = f :=
  law_solve (law_of_centered hr hm (exact_ball A hg ht hr hm)) f

theorem always_pass (hc : r ≤ c) (m : ℝ) (f x : J → ℝ) :
    Pass A m r c f x (recover A x) (stress A x) := by
  refine ⟨balanced A x,?_⟩
  have h0 : defect A x (recover A x) (stress A x) = 0 := by
    funext j
    simp [defect,stress,pack]
  rw [h0,show size (0 : (Σ i,S i) → ℝ) = 0 by simp [size,L2],mul_zero]
  exact mul_nonneg (sub_nonneg.mpr hc) (size_nn _)

theorem gap_identity (ht : Materials A m r) (x z : J → ℝ) (u : ∀ i, I i → ℝ)
    (p : ∀ i, S i → ℝ) :
    L2 (pack (p-stress A z)+defect A x u p-m • strains A x z u) ≤
    r^2*L2 (strains A x z u) := by
  have h : pack (p-stress A z)+defect A x u p =
      pack (fun i => A.σ i (field A x u i)-A.σ i (field A z (recover A z) i)) := by
    funext j
    simp only [Pi.add_apply,pack,Pi.sub_apply,stress,defect]
    abel
  rw [h]
  exact assemble A ht _ _

theorem transfer (hg : Geometry A) {z f : J → ℝ} (hz : response A z = f)
    {p : ∀ i, S i → ℝ} (hp : staticField A p) (x : J → ℝ) (u : ∀ i, I i → ℝ) :
    L2 (x-z) ≤ L2 (strains A x z u) ∧
    L2 (force A p-f) ≤ L2 (pack (p-stress A z)) ∧
    strains A x z u ⬝ᵥ pack (p-stress A z) = (x-z) ⬝ᵥ (force A p-f) := by
  rw [← hz]
  have h := dual A hg.1 (p-stress A z)
  rw [force_sub] at h
  exact ⟨dominates A hg _ _ _ _,h,work A hp (balanced A z) _ _ _ _⟩

theorem certificate (hg : Geometry A) (ht : Materials A m r) (hr : 0 ≤ r)
    {z f : J → ℝ} (hz : response A z = f)
    {p : ∀ i, S i → ℝ} (hp : staticField A p) (x : J → ℝ) (u : ∀ i, I i → ℝ) :
    size (x-z) ≤ size (strains A x z u) ∧
    (m-r)*size (strains A x z u) ≤ size (force A p-f)+size (defect A x u p) := by
  obtain ⟨hd,_,hw⟩ := transfer A hg hz hp x u
  refine ⟨(square_iff (size_nn _) (size_nn _)).mp ?_,
    GapCone.absolute hr hd hw (gap_identity A ht x z u p)⟩
  rwa [size_sq,size_sq]

theorem guarded (hg : Geometry A) (ht : Materials A m r) (hr : 0 ≤ r)
    (hc : r ≤ c) (hm : c < m) {z x f : J → ℝ} (hz : response A z = f)
    {p : ∀ i, S i → ℝ} {u : ∀ i, I i → ℝ} (h : Pass A m r c f x u p) :
    (m-c)*size (strains A x z u) ≤ size (force A p-f) ∧
    size (force A p-f) ≤ (m+c)*size (x-z) ∧
    size (x-m⁻¹ • (force A p-f)-z) ≤ c/m*size (x-z) := by
  obtain ⟨hd,hv,hw⟩ := transfer A hg hz h.1 x u
  have hb := GapCone.guard hr hc hm hv (gap_identity A ht x z u p) h.2
  rw [sub_right_comm]
  exact bounds (hr.trans hc) hm hd hv hw hb

theorem exact_step (hg : Geometry A) (ht : Materials A m r) (hr : 0 ≤ r)
    (hm : r < m) {z f : J → ℝ} (hz : response A z = f) (x : J → ℝ) :
    size (x-m⁻¹ • (response A x-f)-z) ≤ r/m*size (x-z) :=
  (guarded A hg ht hr le_rfl hm hz (always_pass A le_rfl m f x)).2.2

end DDM.NeuralTrace
```

</details>

### HarmonicBasis graph

The kernel-free trace admits an invertible normalized basis and a harmonic lift. Transformations of physical fields and balanced reaction loads are explicit.

<p id="chapter-route-48" align="center"><a href="../../Visualization/routes/chapter-route-48.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-48-mobile.svg"><img src="../../Visualization/routes/chapter-route-48.svg" width="1080" alt="A normalized harmonic basis"></picture></a></p><p><strong>Fig. A6.</strong> A normalized harmonic basis.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    make_basis --> faithful
    make_basis --> metric
    from_lifts --> make_basis
    reference_exists --> from_lifts
```</pre></details>

<details>
<summary>Lean 4 · HarmonicBasis</summary>

```lean4 HarmonicBasis
module
public import NeuralTrace

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace
namespace DDM.HarmonicBasis

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

def traceMap (B : ∀ i, Matrix (S i) J ℝ) :
    (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Σ i, S i) where
  toFun x := WithLp.toLp 2 (pack (fun i => B i *ᵥ x))
  map_add' x y := by
    simp only [mulVec_add]
    rfl
  map_smul' a x := by
    simp only [mulVec_smul]
    rfl

def Separates (B : ∀ i, Matrix (S i) J ℝ) : Prop :=
  ∀ e, (∀ i, B i *ᵥ e = 0) → e = 0

omit [Fintype ι] [∀ i, Fintype (S i)] in
theorem faithful {B : ∀ i, Matrix (S i) J ℝ} (h : Separates B) :
    Function.Injective (traceMap B) := by
  intro x y he
  change WithLp.toLp 2 (pack (fun i => B i *ᵥ x)) =
    WithLp.toLp 2 (pack (fun i => B i *ᵥ y)) at he
  apply sub_eq_zero.mp
  apply h
  intro i
  rw [mulVec_sub,sub_eq_zero]
  funext j
  exact congrFun (WithLp.toLp_injective 2 he) ⟨i,j⟩

theorem metric {B : ∀ i, Matrix (S i) J ℝ} (x : J → ℝ) :
    ‖traceMap B x‖^2 = ∑ i, L2 (B i *ᵥ x) := by
  change ‖(WithLp.toLp 2 (pack (fun i => B i *ᵥ x)) : EuclideanSpace ℝ (Σ i, S i))‖^2 = _
  rw [← euclidean,size_sq,squared]

theorem make_basis {B : ∀ i, Matrix (S i) J ℝ} (h : Separates B) [DecidableEq J] :
    ∃ R : Matrix J J ℝ, IsUnit R ∧ Isometry (fun i => B i * R) := by
  let F := traceMap B
  let U := LinearEquiv.ofInjective F (faithful h)
  have hf : Fintype.card J = Module.finrank ℝ (LinearMap.range F) :=
    (Module.finrank_pi ℝ).symm.trans U.finrank_eq
  let o := (stdOrthonormalBasis ℝ (LinearMap.range F)).reindex
    (Fintype.equivFinOfCardEq hf).symm
  let V : (J → ℝ) ≃ₗ[ℝ] LinearMap.range F :=
    (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm.trans o.repr.symm.toLinearEquiv
  let Z := V.trans U.symm
  let R := LinearMap.toMatrix' Z.toLinearMap
  have hr (x : J → ℝ) : R *ᵥ x = Z x := LinearMap.toMatrix'_mulVec _ _
  refine ⟨R,mulVec_injective_iff_isUnit.mp ?_,?_⟩
  · intro x y he
    apply Z.injective
    rwa [← hr,← hr]
  intro x
  simp_rw [← mulVec_mulVec,hr]
  rw [← metric]
  have he : F (Z x) = (V x).val := by
    change (U (U.symm (V x))).val = _
    rw [U.apply_symm_apply]
  change ‖F (Z x)‖^2 = _
  rw [he]
  change ‖o.repr.symm (WithLp.toLp 2 x)‖^2 = _
  rw [LinearIsometryEquiv.norm_map,← euclidean,size_sq]

theorem from_lifts (G : ∀ i, Matrix (S i) (I i) ℝ)
    (T : ∀ i, Matrix (S i) J ℝ) (H : ∀ i, Matrix (I i) J ℝ)
    (ha : ∀ i, (G i)ᴴ * WeakReaction.liftOp (G i) (T i) (H i) = 0)
    (hs : ∀ e (b : ∀ i, I i → ℝ), (∀ i, G i *ᵥ b i + T i *ᵥ e = 0) → e = 0)
    [DecidableEq J] :
    ∃ R : Matrix J J ℝ, IsUnit R ∧
      Isometry (fun i => WeakReaction.liftOp (G i) (T i) (H i) * R) ∧
      Harmonic G (fun i => WeakReaction.liftOp (G i) (T i) (H i) * R) := by
  have h : Separates (fun i => WeakReaction.liftOp (G i) (T i) (H i)) := by
    intro e he
    apply hs e (fun i => H i *ᵥ e)
    intro i
    have hh := he i
    dsimp only at hh
    rw [WeakReaction.lift_apply] at hh
    exact hh
  obtain ⟨R,hr,hi⟩ := make_basis h
  refine ⟨R,hr,hi,?_⟩
  intro i y
  rw [mulVec_mulVec,← Matrix.mul_assoc,ha,Matrix.zero_mul,zero_mulVec]

theorem reference_exists [∀ i, DecidableEq (I i)] [DecidableEq J]
    (G : ∀ i, Matrix (S i) (I i) ℝ) (T : ∀ i, Matrix (S i) J ℝ)
    (ha : ∀ i, ((G i)ᴴ * G i).PosDef)
    (hs : ∀ e (b : ∀ i, I i → ℝ), (∀ i, G i *ᵥ b i + T i *ᵥ e = 0) → e = 0) :
    ∃ (H : ∀ i, Matrix (I i) J ℝ) (R : Matrix J J ℝ),
      IsUnit R ∧ Isometry (fun i => WeakReaction.liftOp (G i) (T i) (H i) * R) ∧
      Harmonic G (fun i => WeakReaction.liftOp (G i) (T i) (H i) * R) := by
  let H := fun i => -(((G i)ᴴ * G i)⁻¹ * ((G i)ᴴ * T i))
  refine ⟨H,from_lifts G T H ?_ hs⟩
  intro i
  unfold WeakReaction.liftOp H
  rw [Matrix.mul_add,← Matrix.mul_assoc,Matrix.mul_neg,← Matrix.mul_assoc,
    mul_nonsing_inv _ (((G i)ᴴ * G i).isUnit_iff_isUnit_det.mp (ha i).isUnit),Matrix.one_mul,neg_add_cancel]

theorem physical_field (R : Matrix J J ℝ) (T : ∀ i, Matrix (S i) J ℝ)
    (H : ∀ i, Matrix (I i) J ℝ)
    (h : ∀ i, A.B i = WeakReaction.liftOp (A.G i) (T i) (H i) * R)
    (y : J → ℝ) (u : ∀ i, I i → ℝ) (i : ι) :
    field A y u i = A.G i *ᵥ (u i + H i *ᵥ (R *ᵥ y)) + T i *ᵥ (R *ᵥ y) := by
  rw [field,WeakReaction.strain,h,← mulVec_mulVec,WeakReaction.lift_apply,
    WeakReaction.strain,mulVec_add,add_assoc]

theorem physical_force (R : Matrix J J ℝ) (T : ∀ i, Matrix (S i) J ℝ)
    (H : ∀ i, Matrix (I i) J ℝ)
    (h : ∀ i, A.B i = WeakReaction.liftOp (A.G i) (T i) (H i) * R)
    {p : ∀ i, S i → ℝ} (hp : staticField A p) :
    force A p = Rᴴ *ᵥ (∑ i, (T i)ᴴ *ᵥ p i) := by
  rw [force,mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h,conjTranspose_mul,← mulVec_mulVec,WeakReaction.liftOp,conjTranspose_add,
      conjTranspose_mul,add_mulVec,← mulVec_mulVec,hp i,mulVec_zero,zero_add]

end DDM.HarmonicBasis
```

</details>

### UniformGrid graph

The tolerance index precedes the choice of grid and space dimensions in the quantifiers.

<p id="chapter-route-49" align="center"><a href="../../Visualization/routes/chapter-route-49.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-49-mobile.svg"><img src="../../Visualization/routes/chapter-route-49.svg" width="1080" alt="Error control across meshes"></picture></a></p><p><strong>Fig. A7.</strong> Error control across meshes.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    estimates --> decay
    simultaneous --> common_index
    simultaneous --> estimates
```</pre></details>

<details>
<summary>Lean 4 · UniformGrid</summary>

```lean4 UniformGrid
module
public import NeuralTrace

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace DDM.NeuralTrace
namespace DDM.UniformGrid

variable {m r c ε : ℝ}

theorem common_index (hc : 0 ≤ c) (hm : c < m) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (m+c)*(c/m)^n ≤ (m-c)*ε := by
  have h := hc.trans_lt hm
  have hp : 0 < (m-c)*ε/(m+c) := div_pos (mul_pos (sub_pos.mpr hm) hε)
    (add_pos_of_pos_of_nonneg h hc)
  have hl : c/m < 1 := (div_lt_one h).mpr hm
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hp hl
  refine ⟨N,?_⟩
  intro n hn
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < m+c)]
  exact (pow_le_pow_of_le_one (div_nonneg hc h.le) hl.le hn).trans hN.le

section
variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

variable {f z : J → ℝ}
variable (X : ℕ → J → ℝ) (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ)

def Accepted (m r c : ℝ) (f : J → ℝ) : Prop :=
  ∀ n, Pass A m r c f (X n) (U n) (P n) ∧
    X (n+1) = X n - m⁻¹ • (force A (P n)-f)

theorem decay (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hz : response A z = f)
    (hs : Accepted A X U P m r c f) (n : ℕ) :
    size (X n-z) ≤ (c/m)^n * size (X 0-z) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := (guarded A hg ht hr hc hm hz (hs k).1).2.2
    rw [(hs k).2,pow_succ',mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih
      (div_nonneg (hr.trans hc) ((hr.trans hc).trans hm.le)))

theorem estimates (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hz : response A z = f)
    (hs : Accepted A X U P m r c f) (n : ℕ) :
    size (X n-z) ≤ size (strains A (X n) z (U n)) ∧
    (m-c)*size (strains A (X n) z (U n)) ≤ size (force A (P n)-f) ∧
    size (force A (P n)-f) ≤ ((m+c)*(c/m)^n)*size (X 0-z) := by
  obtain ⟨hl,hu,_⟩ := guarded A hg ht hr hc hm hz (hs n).1
  refine ⟨(certificate A hg ht hr hz (hs n).1.1 _ _).1,hl,hu.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay A X U P hg ht hr hc hm hz hs n)
    (by linarith)

theorem initial (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hm : r < m) (hz : response A z = f) (x : J → ℝ) :
    (m-r)*size (x-z) ≤ size (response A x-f) := by
  have h := (certificate A hg ht hr hz (balanced A x) x (recover A x)).1
  exact (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hm.le)).trans
    (guarded A hg ht hr le_rfl hm hz (always_pass A le_rfl m f x)).1

end

theorem simultaneous (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
      [∀ i, Fintype (I i)] [∀ i, Fintype (S i)] (A : Model ι J I S),
      Geometry A → Materials A m r →
      ∀ (f : J → ℝ) (X : ℕ → J → ℝ) (U : ℕ → ∀ i, I i → ℝ)
        (P : ℕ → ∀ i, S i → ℝ), Accepted A X U P m r c f →
      ∃! z, response A z = f ∧ ∀ n ≥ N,
        size (X n-z) ≤ size (strains A (X n) z (U n)) ∧
        size (strains A (X n) z (U n)) ≤ size (force A (P n)-f)/(m-c) ∧
        size (force A (P n)-f)/(m-c) ≤ ε*size (X 0-z) := by
  obtain ⟨N,hN⟩ := common_index (hr.trans hc) hm hε
  refine ⟨N,?_⟩
  intro ι J I S fi fj fI fS A hg ht f X U P hs
  obtain ⟨z,hz,hq⟩ := unique A hg ht hr (hc.trans_lt hm) f
  refine ⟨z,⟨hz,?_⟩,fun b hb => hq b hb.1⟩
  intro n hn
  obtain ⟨he,hl,hu⟩ := estimates A X U P hg ht hr hc hm hz hs n
  refine ⟨he,?_,?_⟩
  · rwa [le_div_iff₀ (sub_pos.mpr hm),mul_comm]
  · rw [div_le_iff₀ (sub_pos.mpr hm)]
    exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right (hN n hn) (size_nn (X 0-z))])

end DDM.UniformGrid
```

</details>

### LocalRepair graph

A local stress projection is solvable and repeated corrections shrink its defect by at most the material ratio.

<p id="chapter-route-50" align="center"><a href="../../Visualization/routes/chapter-route-50.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-50-mobile.svg"><img src="../../Visualization/routes/chapter-route-50.svg" width="1080" alt="Repeated local repair"></picture></a></p><p><strong>Fig. A8.</strong> Repeated local repair.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    contraction --> change_field
    contraction --> centered_step
    trajectory --> exists_project
```</pre></details>

<details>
<summary>Lean 4 · LocalRepair</summary>

```lean4 LocalRepair
module
public import UniformGrid

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace DDM.NeuralTrace
namespace DDM.LocalRepair

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

variable {m r : ℝ} {x : J → ℝ} {u w : ∀ i, I i → ℝ} {p : ∀ i, S i → ℝ}

def Project (x : J → ℝ) (u w : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) : Prop :=
  staticField A p ∧ ∀ i, A.G i *ᵥ w i = A.σ i (field A x u i)-p i

theorem exists_project (x : J → ℝ) (u : ∀ i, I i → ℝ) :
    ∃ w p, Project A x u w p := by
  have h (i : ι) : ∃ q : S i → ℝ, Repair (A.G i)ᴴ 0 (A.σ i (field A x u i)) q :=
    repair_exists ⟨0,mulVec_zero _⟩ _
  choose p hp using h
  choose w hw using fun i => (hp i).2
  exact ⟨w,p,fun i => (hp i).1,fun i => by simpa using hw i⟩

def correct (m : ℝ) (u w : ∀ i, I i → ℝ) := u-m⁻¹ • w

theorem change_field (hp : Project A x u w p) (m : ℝ) (i : ι) :
    field A x (correct m u w) i - field A x u i =
      (-m⁻¹) • (A.σ i (field A x u i)-p i) := by
  simp only [field, WeakReaction.strain,correct,Pi.sub_apply,Pi.smul_apply,mulVec_sub,
    mulVec_smul,hp.2 i,neg_smul]
  abel

theorem centered_step {S : Type} [Fintype S] {σ : (S → ℝ) → S → ℝ}
    (h : Centered σ m r) (hm : 0 < m) {a b q : S → ℝ}
    (he : b-a = (-m⁻¹) • (σ a-q)) :
    L2 (σ b-q) ≤ (r/m)^2 * L2 (σ a-q) := by
  have hc := h b a
  rw [he,smul_smul,mul_neg,mul_inv_cancel₀ hm.ne',neg_smul,one_smul,
    sub_neg_eq_add,sub_add_sub_cancel] at hc
  unfold L2 at *
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hc
  exact hc.trans_eq (by ring)

theorem contraction (ht : Materials A m r) (hr : 0 ≤ r) (hm : 0 < m)
    (hp : Project A x u w p) {d : ∀ i, I i → ℝ} {q : ∀ i, S i → ℝ}
    (hq : Project A x (correct m u w) d q) :
    size (NeuralTrace.defect A x (correct m u w) q) ≤ r/m * size (NeuralTrace.defect A x u p) := by
  rw [size_iff _ (mul_nonneg (div_nonneg hr hm.le) (size_nn _)),mul_pow,size_sq]
  unfold NeuralTrace.defect
  rw [squared,squared,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh : Repair (A.G i)ᴴ 0 (A.σ i (field A x (correct m u w) i)) (q i) :=
    ⟨hq.1 i,d i,by simpa using hq.2 i⟩
  exact (repair_min hh (hp.1 i)).trans
    (centered_step (ht i) hm (change_field A hp m i))

theorem trajectory (x : J → ℝ) (u : ∀ i, I i → ℝ) (m : ℝ) :
    ∃ (U W : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ), U 0 = u ∧
      ∀ k, Project A x (U k) (W k) (P k) ∧ U (k+1) = correct m (U k) (W k) := by
  choose w p hp using exists_project A x
  let U : ℕ → ∀ i, I i → ℝ := Nat.rec u (fun _ y => correct m y (w y))
  exact ⟨U,w ∘ U,p ∘ U,rfl,fun k => ⟨hp (U k),rfl⟩⟩

end DDM.LocalRepair
```

</details>

### FiniteExit graph

Local exit includes the zero residual case. The outer loop stops by a geometric index for any trajectory following the decision rule.

<p id="chapter-route-51" align="center"><a href="../../Visualization/routes/chapter-route-51.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-51-mobile.svg"><img src="../../Visualization/routes/chapter-route-51.svg" width="1080" alt="Termination of the local and outer solves"></picture></a></p><p><strong>Fig. A9.</strong> Termination of the local and outer solves.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    finite_local --> small_power
    finite_local --> decision
    finite_local --> local_rate
    finite_outer --> cheap_exit
    limit_index --> small_power
```</pre></details>

<details>
<summary>Lean 4 · FiniteExit</summary>

```lean4 FiniteExit
module
public import LocalRepair

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace DDM.NeuralTrace DDM.LocalRepair
namespace DDM.FiniteExit

variable {m r c ε : ℝ}

theorem small_power {q t a : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (ht : 0 < t) (ha : 0 ≤ a) :
    ∃ N : ℕ, ∀ n ≥ N, q^n*a ≤ t := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos ht
    (add_pos_of_nonneg_of_pos ha zero_lt_one)) hl
  refine ⟨N,fun n hn => ?_⟩
  have h := (pow_le_pow_of_le_one hq hl.le hn).trans hN.le
  rw [le_div_iff₀ (by linarith : 0 < a+1)] at h
  exact (mul_le_mul_of_nonneg_left (by linarith : a ≤ a+1) (pow_nonneg hq n)).trans h

theorem decision (hr : 0 ≤ r) (hc : r < c) (hm : c < m) {g v : ℝ}
    (h : g ≤ (c-r)*ε/((m+c)+(c-r))) :
    v+g ≤ ε ∨ (m+c)*g ≤ (c-r)*v := by
  rw [le_div_iff₀ (by linarith : 0 < m+c+(c-r))] at h
  by_cases hv : v+g ≤ ε
  · exact Or.inl hv
  · exact Or.inr (by linarith only [h,mul_le_mul_of_nonneg_left (le_of_not_ge hv) (sub_nonneg.mpr hc.le)])

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

variable {f z x : J → ℝ} {u : ∀ i, I i → ℝ} {p : ∀ i, S i → ℝ}

def Done (ε : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) : Prop :=
  staticField A p ∧ size (force A p-f) + size (NeuralTrace.defect A x u p) ≤ ε

def Ready (m r c ε : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) :=
  Done A ε f x u p ∨ Pass A m r c f x u p

theorem local_rate (ht : Materials A m r) (hr : 0 ≤ r) (hm : r < m)
    {U W : ℕ → ∀ i, I i → ℝ} {P : ℕ → ∀ i, S i → ℝ}
    (h : ∀ k, Project A x (U k) (W k) (P k) ∧ U (k+1) = correct m (U k) (W k))
    (k : ℕ) : size (NeuralTrace.defect A x (U k) (P k)) ≤
      (r/m)^k * size (NeuralTrace.defect A x (U 0) (P 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn := (h (k+1)).1
    rw [(h k).2] at hn ⊢
    rw [pow_succ',mul_assoc]
    exact (contraction A ht hr (hr.trans_lt hm) (h k).1 hn).trans
      (mul_le_mul_of_nonneg_left ih (div_nonneg hr (hr.trans hm.le)))

theorem finite_local (ht : Materials A m r) (hr : 0 ≤ r) (hc : r < c)
    (hm : c < m) (hε : 0 < ε) (f : J → ℝ)
    {U W : ℕ → ∀ i, I i → ℝ} {P : ℕ → ∀ i, S i → ℝ}
    (h : ∀ k, Project A x (U k) (W k) (P k) ∧ U (k+1) = correct m (U k) (W k)) :
    ∃ N : ℕ, Ready A m r c ε f x (U N) (P N) ∧
      ∀ k < N, ¬ Ready A m r c ε f x (U k) (P k) := by
  have hb : ∃ n, Ready A m r c ε f x (U n) (P n) := by
    have hm0 := hr.trans_lt (hc.trans hm)
    have hg : 0 < (c-r)*ε/((m+c)+(c-r)) :=
      div_pos (mul_pos (sub_pos.mpr hc) hε) (by linarith)
    obtain ⟨n,hn⟩ := small_power (div_nonneg hr hm0.le)
      ((div_lt_one hm0).mpr (hc.trans hm)) hg
      (size_nn (NeuralTrace.defect A x (U 0) (P 0)))
    have hh := (local_rate A ht hr (hc.trans hm) h n).trans (hn n le_rfl)
    refine ⟨n,?_⟩
    rcases decision (v := size (force A (P n)-f)) hr hc hm hh with h1|h2
    · exact Or.inl ⟨(h n).1.1,h1⟩
    · exact Or.inr ⟨(h n).1.1,h2⟩
  exact ⟨Nat.find hb,Nat.find_spec hb,fun _ hk => Nat.find_min hb hk⟩

theorem cheap_exit (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hz : response A z = f)
    (hs : Pass A m r c f x u p) (h : 2*(m+c)*size (x-z) ≤ ε) :
    Done A ε f x u p := by
  have hv := (guarded A hg ht hr hc hm hz hs).2.1
  have hl := mul_le_mul_of_nonneg_right
    (by linarith : c-r ≤ m+c) (size_nn (force A p-f))
  have hh := le_of_mul_le_mul_left (hs.2.trans hl) (by linarith : 0 < m+c)
  exact ⟨hs.1,by linarith only [hh,hv,h]⟩

def Run (m r c ε : ℝ) (f : J → ℝ) (X : ℕ → J → ℝ)
    (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ) : Prop :=
  ∀ k, Done A ε f (X k) (U k) (P k) ∨
    (Pass A m r c f (X k) (U k) (P k) ∧ X (k+1) = X k - m⁻¹ • (force A (P k)-f))

theorem finite_outer (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hz : response A z = f)
    {X : ℕ → J → ℝ} {U : ℕ → ∀ i, I i → ℝ} {P : ℕ → ∀ i, S i → ℝ}
    (hs : Run A m r c ε f X U P) {N : ℕ}
    (hN : 2*(m+c)*((c/m)^N * size (X 0-z)) ≤ ε) :
    ∃ n ≤ N, Done A ε f (X n) (U n) (P n) ∧
      size (X n-z) ≤ size (strains A (X n) z (U n)) ∧
      size (strains A (X n) z (U n)) ≤ ε/(m-r) := by
  have hit : ∃ n ≤ N, Done A ε f (X n) (U n) (P n) := by
    by_contra! hn
    have h (k : ℕ) (hk : k ≤ N) := (hs k).resolve_left (hn k hk)
    have rate (k : ℕ) (hk : k ≤ N) :
        size (X k-z) ≤ (c/m)^k * size (X 0-z) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have he := Nat.le_of_succ_le hk
        have hp := h k he
        rw [hp.2,pow_succ',mul_assoc]
        exact (guarded A hg ht hr hc hm hz hp.1).2.2.trans
          (mul_le_mul_of_nonneg_left (ih he) (div_nonneg (hr.trans hc) (by linarith)))
    exact hn N le_rfl (cheap_exit A hg ht hr hc hm hz (h N le_rfl).1
      ((mul_le_mul_of_nonneg_left (rate N le_rfl) (by linarith : 0 ≤ 2*(m+c))).trans hN))
  obtain ⟨n,hn,h⟩ := hit
  have hh := certificate A hg ht hr hz h.1 (X n) (U n)
  refine ⟨n,hn,h,hh.1,?_⟩
  rw [le_div_iff₀ (by linarith : 0 < m-r),mul_comm]
  exact hh.2.trans h.2

theorem limit_index (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hε : 0 < ε)
    {D : ℝ} (hD : 0 ≤ D) : ∃ N : ℕ, ∀ n ≥ N, ∀ a ≤ D, 2*(m+c)*((c/m)^n*a) ≤ ε := by
  have hm0 := (hr.trans hc).trans_lt hm
  have hq := div_nonneg (hr.trans hc) hm0.le
  have hh : 0 < 2*(m+c) := by linarith
  obtain ⟨N,hN⟩ := small_power hq ((div_lt_one hm0).mpr hm) (div_pos hε hh) hD
  refine ⟨N,fun n hn a ha => ?_⟩
  rw [mul_comm,← le_div_iff₀ hh]
  exact (mul_le_mul_of_nonneg_left ha (pow_nonneg hq n)).trans (hN n hn)

end DDM.FiniteExit
```

</details>

### HybridSolve graph

An arbitrary stateful initializer can generate a trajectory with finite local work at each step and a certified finite exit.

<p id="chapter-route-52" align="center"><a href="../../Visualization/routes/chapter-route-52.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-52-mobile.svg"><img src="../../Visualization/routes/chapter-route-52.svg" width="1080" alt="Solvability from an arbitrary initializer"></picture></a></p><p><strong>Fig. A10.</strong> Solvability from an arbitrary initializer.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    exists_execution --> local_output
    certified --> exists_execution
```</pre></details>

<details>
<summary>Lean 4 · HybridSolve</summary>

```lean4 HybridSolve
module
public import FiniteExit

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace DDM.NeuralTrace DDM.LocalRepair DDM.FiniteExit
namespace DDM.HybridSolve

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

variable {m r c ε : ℝ}

def First (m r c ε : ℝ) (f x : J → ℝ) (guess u : ∀ i, I i → ℝ)
    (p : ∀ i, S i → ℝ) : Prop :=
  ∃ (U W : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ) (k : ℕ),
    U 0 = guess ∧ U k = u ∧ P k = p ∧
    (∀ t, Project A x (U t) (W t) (P t) ∧ U (t+1) = correct m (U t) (W t)) ∧
    (∀ j < k, ¬ Ready A m r c ε f x (U j) (P j)) ∧ Ready A m r c ε f x u p

theorem local_output (ht : Materials A m r) (hr : 0 ≤ r) (hc : r < c)
    (hm : c < m) (hε : 0 < ε) (f x : J → ℝ) (y : ∀ i, I i → ℝ) :
    ∃ u p, First A m r c ε f x y u p ∧ Ready A m r c ε f x u p := by
  obtain ⟨U,W,P,h0,hstep⟩ := trajectory A x y m
  obtain ⟨k,hk,hmin⟩ := finite_local A ht hr hc hm hε f hstep
  exact ⟨U k,P k,⟨U,W,P,k,h0,rfl,rfl,hstep,hmin,hk⟩,hk⟩

variable {D : Type}

def Execution (m r c ε : ℝ) (f : J → ℝ)
    (start : ℕ → D → (J → ℝ) → ∀ i, I i → ℝ)
    (save : ℕ → D → (J → ℝ) → (∀ i, I i → ℝ) → D)
    (X : ℕ → J → ℝ) (Y : ℕ → D) (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ) :=
  ∀ n, First A m r c ε f (X n) (start n (Y n) (X n)) (U n) (P n) ∧
    Y (n+1) = save n (Y n) (X n) (U n) ∧ X (n+1) = X n - m⁻¹ • (force A (P n)-f)

theorem exists_execution (ht : Materials A m r) (hr : 0 ≤ r) (hc : r < c)
    (hm : c < m) (hε : 0 < ε) (f x : J → ℝ) (d : D)
    (start : ℕ → D → (J → ℝ) → ∀ i, I i → ℝ)
    (save : ℕ → D → (J → ℝ) → (∀ i, I i → ℝ) → D) :
    ∃ X Y U P, X 0 = x ∧ Y 0 = d ∧ Execution A m r c ε f start save X Y U P ∧
      Run A m r c ε f X U P := by
  choose u p hu using local_output A ht hr hc hm hε f
  let step (n : ℕ) (a : (J → ℝ) × D) : (J → ℝ) × D :=
    let y := start n a.2 a.1
    (a.1-m⁻¹ • (force A (p a.1 y)-f), save n a.2 a.1 (u a.1 y))
  let s : ℕ → (J → ℝ) × D := Nat.rec (x,d) step
  let y (n : ℕ) := start n (s n).2 (s n).1
  refine ⟨fun n => (s n).1,fun n => (s n).2,fun n => u (s n).1 (y n),
    fun n => p (s n).1 (y n),rfl,rfl,fun n => ⟨(hu _ _).1,rfl,rfl⟩,?_⟩
  intro n
  rcases (hu (s n).1 (y n)).2 with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h,rfl⟩

theorem certified (hg : Geometry A) (ht : Materials A m r) (hr : 0 ≤ r) (hc : r < c)
    (hm : c < m) (hε : 0 < ε) (f x : J → ℝ) (d : D)
    (start : ℕ → D → (J → ℝ) → ∀ i, I i → ℝ)
    (save : ℕ → D → (J → ℝ) → (∀ i, I i → ℝ) → D) :
    ∃ z X Y U P, response A z = f ∧ X 0 = x ∧ Y 0 = d ∧
      Execution A m r c ε f start save X Y U P ∧
      ∃ n, Done A ε f (X n) (U n) (P n) ∧
        size (X n-z) ≤ size (strains A (X n) z (U n)) ∧
        size (strains A (X n) z (U n)) ≤ ε/(m-r) := by
  obtain ⟨z,hz,_⟩ := unique A hg ht hr (hc.trans hm) f
  obtain ⟨X,Y,U,P,hx,hd,he,hs⟩ := exists_execution A ht hr hc hm hε f x d start save
  obtain ⟨N,hN⟩ := limit_index hr hc.le hm hε (size_nn (X 0-z))
  obtain ⟨n,_,hn⟩ := finite_outer A hg ht hr hc.le hm hz hs (hN N le_rfl _ le_rfl)
  exact ⟨z,X,Y,U,P,hz,hx,hd,he,n,hn⟩

end DDM.HybridSolve
```

</details>

### RawMesh graph

No extra frame estimate is required for a full-rank interior gradient. Build the abstract model from physical blocks.

<p id="chapter-route-53" align="center"><a href="../../Visualization/routes/chapter-route-53.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-53-mobile.svg"><img src="../../Visualization/routes/chapter-route-53.svg" width="1080" alt="From a mesh to trace coordinates"></picture></a></p><p><strong>Fig. A11.</strong> From a mesh to trace coordinates.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    left_frame --> rows_nn
    left_frame --> estimate
    gram_frame --> left_frame
    assemble_model --> gram_frame
```</pre></details>

<details>
<summary>Lean 4 · RawMesh</summary>

```lean4 RawMesh
module
public import HarmonicBasis
public import HybridSolve

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace DDM.NeuralTrace DDM.HarmonicBasis
namespace DDM.RawMesh

section
variable {I S : Type} [Fintype I] [Fintype S]

def rows (G : Matrix S I ℝ) := ∑ i, L2 (G i)

theorem rows_nn (G : Matrix S I ℝ) : 0 ≤ rows G := Finset.sum_nonneg fun _ _ => l2_nn _

theorem estimate (G : Matrix S I ℝ) (u : I → ℝ) :
    L2 (G *ᵥ u) ≤ rows G * L2 u := by
  rw [rows,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := q_cauchy (K := (1 : Matrix I I ℝ)) PosSemidef.one (G i) u
  rw [Q,Q,one_mulVec,one_mulVec,sq] at h
  exact h

theorem left_frame [DecidableEq I] (G : Matrix S I ℝ) (D : Matrix I S ℝ)
    (h : D*G=1) : ∃ m M, Frame G m M := by
  have hD := rows_nn D
  have hG := rows_nn G
  have hp : 0 < 1+rows D := by linarith
  have he : (1+rows D)⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr (by linarith)
  refine ⟨(1+rows D)⁻¹,1+rows G,inv_pos.mpr hp,by linarith,fun u => ⟨?_,?_⟩⟩
  · have hb := estimate D (G *ᵥ u)
    rw [mulVec_mulVec,h,one_mulVec] at hb
    rw [inv_mul_le_iff₀ hp]
    linarith only [hb,l2_nn (G *ᵥ u)]
  · linarith only [estimate G u,l2_nn u]

theorem gram_frame [DecidableEq I] (G : Matrix S I ℝ) (h : (Gᴴ*G).PosDef) :
    ∃ m M, Frame G m M := by
  apply left_frame G ((Gᴴ*G)⁻¹ * Gᴴ)
  rw [Matrix.mul_assoc,nonsing_inv_mul _ ((Gᴴ*G).isUnit_iff_isUnit_det.mp h.isUnit)]

end

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable [∀ i, DecidableEq (I i)] [DecidableEq J]
variable {m r : ℝ}

theorem assemble_model (G : ∀ i, Matrix (S i) (I i) ℝ) (T : ∀ i, Matrix (S i) J ℝ)
    (ha : ∀ i, ((G i)ᴴ * G i).PosDef)
    (hs : ∀ e (b : ∀ i, I i → ℝ), (∀ i, G i *ᵥ b i + T i *ᵥ e = 0) → e = 0)
    (σ : ∀ i, (S i → ℝ) → S i → ℝ)
    (hr : 0 ≤ r) (hm : r < m) (hσ : ∀ i, Centered (σ i) m r) :
    ∃ (H : ∀ i, Matrix (I i) J ℝ) (R : Matrix J J ℝ) (A : Model ι J I S),
      IsUnit R ∧ A.G = G ∧ A.σ = σ ∧
      (∀ i, A.B i = WeakReaction.liftOp (G i) (T i) (H i) * R) ∧
      Geometry A ∧ Materials A m r ∧ ∀ f, ∃! z, response A z = f := by
  obtain ⟨H,R,hR,hi,hh⟩ := reference_exists G T ha hs
  let B := fun i => WeakReaction.liftOp (G i) (T i) (H i) * R
  let A : Model ι J I S :=
    { G := G
      B := B
      σ := σ
      α := fun _ => m-r
      β := fun _ => m+r
      κ := m+r
      law := fun i => law_of_centered hr hm (hσ i)
      frame := fun i => gram_frame _ (ha i)
      pos := by linarith
      cover := fun x => by
        rw [← Finset.mul_sum,hi x] }
  have hg : Geometry A := ⟨hi,hh⟩
  exact ⟨H,R,A,hR,rfl,rfl,fun _ => rfl,hg,hσ,unique A hg hσ hr hm⟩

end DDM.RawMesh
```

</details>

### Inversion graph

A Euclidean inversion identity yields a scaled Ptolemy inequality, including zero vectors.

<p id="chapter-route-54" align="center"><a href="../../Visualization/routes/chapter-route-54.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-54-mobile.svg"><img src="../../Visualization/routes/chapter-route-54.svg" width="1080" alt="Euclidean inversion and the distance estimate"></picture></a></p><p><strong>Fig. A12.</strong> Euclidean inversion and the distance estimate.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    ptolemy --> vanishes
    ptolemy --> distance
    ptolemy --> scaled
    ptolemy --> combine
    ptolemy --> subtraction
```</pre></details>

<details>
<summary>Lean 4 · Inversion</summary>

```lean4 Inversion
module
public import GapCone

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.GapCone
namespace DDM.Inversion

variable {J : Type} [Fintype J]

theorem vanishes {x : J → ℝ} (h : size x = 0) : x = 0 := by
  have h0 := size_sq x
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at h0
  exact dotProduct_self_eq_zero.mp h0.symm

def inverted (m : ℝ) (x v : J → ℝ) := L2 v • x - (m*L2 x) • v

theorem distance (m : ℝ) (x v : J → ℝ) :
    size (inverted m x v) = size x * size v * size (v-m • x) := by
  have h : L2 (inverted m x v) = L2 x*L2 v*L2 (v-m • x) := by
    unfold L2 inverted
    simp only [L2,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm v x]
    ring
  have hh : size (inverted m x v)^2 = (size x*size v*size (v-m • x))^2 := by
    rw [mul_pow,mul_pow,size_sq,size_sq,size_sq,size_sq,h]
  exact (sq_eq_sq₀ (size_nn _) (mul_nonneg (mul_nonneg (size_nn _) (size_nn _))
    (size_nn _))).mp hh

theorem scaled (x y : J → ℝ) : size (L2 x • y) = size x^2 * size y := by
  rw [dilation (l2_nn x),size_sq]

theorem combine (m : ℝ) (x s v : J → ℝ) :
    L2 s • inverted m x v - L2 x • inverted m s v =
      L2 v • inverted 1 x s := by
  simp only [inverted,smul_sub,smul_smul,one_mul]
  module

theorem subtraction (x y : J → ℝ) : size (x-y) ≤ size x + size y := by
  have h := triangle x (-y)
  have e : size (-y) = size y := by
    rw [euclidean,euclidean]
    exact norm_neg (WithLp.toLp 2 y : EuclideanSpace ℝ J)
  rwa [e,← sub_eq_add_neg] at h

theorem ptolemy (m : ℝ) (x s v : J → ℝ) :
    size v * size (x-s) ≤ size x * size (v-m • s) + size s * size (v-m • x) := by
  rcases (size_nn x).eq_or_lt with hx|hx
  · rw [vanishes hx.symm]
    simp only [zero_sub,smul_zero,sub_zero]
    have hn : size (-s) = size s := by
      rw [euclidean,euclidean]
      exact norm_neg (WithLp.toLp 2 s : EuclideanSpace ℝ J)
    rw [hn,mul_comm (size v)]
    exact le_add_of_nonneg_left (mul_nonneg (size_nn _) (size_nn _))
  rcases (size_nn s).eq_or_lt with hs|hs
  · rw [vanishes hs.symm,smul_zero,sub_zero,sub_zero,mul_comm (size v)]
    exact le_add_of_nonneg_right (mul_nonneg (size_nn _) (size_nn _))
  rcases (size_nn v).eq_or_lt with hv|hv
  · rw [← hv,zero_mul]
    exact add_nonneg (mul_nonneg (size_nn _) (size_nn _)) (mul_nonneg (size_nn _) (size_nn _))
  have h := subtraction (L2 s • inverted m x v) (L2 x • inverted m s v)
  rw [combine,scaled,scaled,scaled,distance,distance,distance,one_smul] at h
  have he : size (s-x) = size (x-s) := by
    rw [← neg_sub,euclidean,euclidean]
    change ‖-(WithLp.toLp 2 (x-s) : EuclideanSpace ℝ J)‖ = _
    exact norm_neg _
  rw [he] at h
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hx hs) hv)
  linarith only [h]

end DDM.Inversion
```

</details>

### SafeStep graph

A single residual plus a proposed correction suffices to test a worst-case contraction. The base step remains admissible.

<p id="chapter-route-55" align="center"><a href="../../Visualization/routes/chapter-route-55.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-55-mobile.svg"><img src="../../Visualization/routes/chapter-route-55.svg" width="1080" alt="A residual test for a proposed correction"></picture></a></p><p><strong>Fig. A13.</strong> A residual test for a proposed correction.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    approved --> backup
    guarded_proposal --> approved
    guarded_proposal --> certified_step
    history --> guarded_proposal
```</pre></details>

<details>
<summary>Lean 4 · SafeStep</summary>

```lean4 SafeStep
module
public import Inversion
public import HybridSolve

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.EnergyTrace DDM.NeuralTrace DDM.Inversion
namespace DDM.SafeStep

variable {m c r θ : ℝ}
section
variable {J : Type} [Fintype J]

def Check (m c θ : ℝ) (v s : J → ℝ) : Prop :=
  size (v-m • s) + c*size s ≤ θ*size v

theorem backup (hm : 0 < m) (hθ : c/m ≤ θ) (v : J → ℝ) :
    Check m c θ v (m⁻¹ • v) := by
  rw [Check,smul_smul,mul_inv_cancel₀ hm.ne',one_smul,sub_self,
    show size (0 : J → ℝ) = 0 by simp [size,L2],zero_add,dilation (inv_nonneg.mpr hm.le),
    ← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hθ (size_nn v)

def chooseStep (m c θ : ℝ) (v s : J → ℝ) :=
  if Check m c θ v s then s else m⁻¹ • v

theorem approved (hm : 0 < m) (hθ : c/m ≤ θ) (v s : J → ℝ) :
    Check m c θ v (chooseStep m c θ v s) := by
  unfold chooseStep
  split
  · assumption
  · exact backup hm hθ _

theorem certified_step (hc : 0 ≤ c) (hm : c < m)
    {v e s : J → ℝ} (h : size (v-m • e) ≤ c*size e)
    (hs : Check m c θ v s) :
    size (e-s) ≤ θ*size e := by
  have hp := hc.trans_lt hm
  rcases (size_nn v).eq_or_lt with he|hv
  · have hx := GapCone.lower_size (x := e) (y := v) hp.le
    have hy := GapCone.lower_size (x := s) (y := v) hp.le
    unfold Check at hs
    rw [← he,mul_zero] at hs
    have h0 : size e = 0 := le_antisymm (le_of_mul_le_mul_left
      (by linarith only [he,h,hx] : (m-c)*size e ≤ (m-c)*0)
      (sub_pos.mpr hm)) (size_nn _)
    have h1 : size s = 0 := le_antisymm (le_of_mul_le_mul_left
      (by linarith only [he,hs,hy] : (m+c)*size s ≤ (m+c)*0)
      (by linarith : 0 < m+c)) (size_nn _)
    rw [vanishes h1,sub_zero,h0,mul_zero]
  · apply le_of_mul_le_mul_left _ hv
    unfold Check at hs
    linarith only [ptolemy m e s v,mul_le_mul_of_nonneg_left h (size_nn s),
      mul_le_mul_of_nonneg_left hs (size_nn e)]

end

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

theorem guarded_proposal (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hθ : c/m ≤ θ)
    {z x f : J → ℝ} (hz : response A z = f)
    {p : ∀ i, S i → ℝ} {u : ∀ i, I i → ℝ} (h : Pass A m r c f x u p) (s : J → ℝ) :
    size (x-chooseStep m c θ (force A p-f) s-z) ≤ θ*size (x-z) := by
  obtain ⟨hd,hv,hw⟩ := transfer A hg hz h.1 x u
  have hb := GapCone.guard hr hc hm hv (gap_identity A ht x z u p) h.2
  have h0 := hr.trans hc
  have hh := project_estimate h0 hm hd hv hw hb
  rw [sub_right_comm]
  exact certified_step h0 hm ((GapCone.size_mul h0).mp hh)
    (approved (h0.trans_lt hm) hθ _ _)

theorem history (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hθ : c/m ≤ θ)
    {z f : J → ℝ} (hz : response A z = f)
    (X S₀ : ℕ → J → ℝ) (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ)
    (h : ∀ k, Pass A m r c f (X k) (U k) (P k) ∧
      X (k+1) = X k - chooseStep m c θ (force A (P k)-f) (S₀ k)) (n : ℕ) :
    size (X n-z) ≤ θ^n * size (X 0-z) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h0 := hr.trans hc
    have hp := (div_nonneg h0 (h0.trans hm.le)).trans hθ
    rw [(h k).2,pow_succ',mul_assoc]
    exact (guarded_proposal A hg ht hr hc hm hθ hz (h k).1 _).trans
      (mul_le_mul_of_nonneg_left ih hp)

end DDM.SafeStep
```

</details>

### Sampling graph

Indistinguishable observations imply a minimax lower bound. Two disjoint valid pools ignore the incomplete suffix.

<p id="chapter-route-56" align="center"><a href="../../Visualization/routes/chapter-route-56.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-56-mobile.svg"><img src="../../Visualization/routes/chapter-route-56.svg" width="1080" alt="Indistinguishable observations"></picture></a></p><p><strong>Fig. A14.</strong> Indistinguishable observations.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    alias_bound --> reversed
    tube --> same_prefix
    invisible_pair --> alias_bound
    invisible_pair --> same_prefix
```</pre></details>

<details>
<summary>Lean 4 · Sampling</summary>

```lean4 Sampling
module
public import StressBall

@[expose] public section
noncomputable section
open DDM.StressBall
namespace DDM.Sampling

variable {X Y J : Type} [Fintype J]

theorem reversed (x y : J → ℝ) : size (x-y) = size (y-x) := by
  rw [euclidean,euclidean]
  change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J) - WithLp.toLp 2 y‖ =
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ J) - WithLp.toLp 2 x‖
  exact norm_sub_rev _ _

theorem alias_bound (S : X → Y) (U L : X → J → ℝ) (N : Y → J → ℝ)
    {x y : X} (hs : S x = S y) :
    size ((U x-L x)-(U y-L y))/2 ≤
      max (size (U x-(L x+N (S x)))) (size (U y-(L y+N (S y)))) := by
  rw [hs]
  let a := U x-(L x+N (S y))
  let b := U y-(L y+N (S y))
  have h : (U x-L x)-(U y-L y) = a + ((L y+N (S y))-U y) := by
    dsimp [a]
    abel
  rw [h]
  have h1 := triangle a ((L y+N (S y))-U y)
  rw [reversed (L y+N (S y))] at h1
  change size (a+((L y+N (S y))-U y))/2 ≤ max (size a) (size b)
  change size (a+((L y+N (S y))-U y)) ≤ size a + size b at h1
  linarith only [h1,le_max_left (size a) (size b),le_max_right (size a) (size b)]

def windows (n : ℕ) (first : (Fin 8 → X) → Y) (x : Fin n → X) : Fin (n/8) → Y :=
  fun i => first (fun j => x ⟨8*i.val+j.val,by omega⟩)

def pool {Z : Type} (n : ℕ) (first : (Fin 8 → X) → Y)
    (second : (Fin 8 → Y) → Z) (x : Fin n → X) :=
  windows (n/8) second (windows n first x)

theorem retained (n : ℕ) : n/8/8 = n/64 := by omega

theorem same_prefix {Z : Type} {n : ℕ} (first : (Fin 8 → X) → Y)
    (second : (Fin 8 → Y) → Z) {x y : Fin n → X}
    (h : ∀ i : Fin n, i.val < 64*(n/64) → x i = y i) :
    pool n first second x = pool n first second y := by
  funext i
  unfold pool windows
  apply congrArg second
  funext j
  apply congrArg first
  funext k
  apply h
  dsimp only
  omega

theorem tube {Z W : Type} (first : (Fin 8 → X) → Y) (second : (Fin 8 → Y) → Z)
    (downstream : (Fin (15741/8/8) → Z) → W) {x y : Fin 15741 → X}
    (h : ∀ i : Fin 15741, i.val < 15680 → x i = y i) :
    downstream (pool 15741 first second x) = downstream (pool 15741 first second y) :=
  congrArg downstream (same_prefix first second h)

theorem invisible_pair {Z : Type} (first : (Fin 8 → X) → Y)
    (second : (Fin 8 → Y) → Z) (readout : (Fin (15741/8/8) → Z) → J → ℝ)
    (U : (Fin 15741 → X) → J → ℝ) {x y : Fin 15741 → X}
    (h : ∀ i : Fin 15741, i.val < 15680 → x i = y i) :
    size (U x-U y)/2 ≤ max (size (U x-readout (pool 15741 first second x)))
      (size (U y-readout (pool 15741 first second y))) := by
  simpa using alias_bound (pool 15741 first second) U (fun _ => 0) readout
    (same_prefix first second h)

end DDM.Sampling
```

</details>

### CrossedCell graph

Integrate quadratic nodal traces with exact element mass forms. A special mode reduces the mixed pairing to a boundary term and one linear functional.

<p id="chapter-route-57" align="center"><a href="../../Visualization/routes/chapter-route-57.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-57-mobile.svg"><img src="../../Visualization/routes/chapter-route-57.svg" width="1080" alt="Quadratic traces on intersecting meshes"></picture></a></p><p><strong>Fig. A15.</strong> Quadratic traces on intersecting meshes.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    mass_nonneg --> positive
    corner_rule --> split
```</pre></details>

<details>
<summary>Lean 4 · CrossedCell</summary>

```lean4 CrossedCell
module
public import StressBall

@[expose] public section
noncomputable section
namespace DDM.CrossedCell

structure Tri where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  bc : ℝ
  ca : ℝ

def pair (u v : Tri) :=
  (7*(u.a*v.a+u.b*v.b+u.c*v.c) - (u.a+u.b+u.c)*(v.a+v.b+v.c)
  - 4*(u.a*v.bc+u.b*v.ca+u.c*v.ab+v.a*u.bc+v.b*u.ca+v.c*u.ab)
  + 16*(u.ab*v.ab+u.bc*v.bc+u.ca*v.ca)
  + 16*(u.ab+u.bc+u.ca)*(v.ab+v.bc+v.ca))/180

def normSq (u : Tri) := pair u u

theorem positive (u : Tri) : 0 ≤ normSq u := by
  have h : 180*normSq u = 3*(u.a^2+u.b^2+u.c^2)+
      (u.a-u.b)^2+(u.b-u.c)^2+(u.c-u.a)^2+
      (u.a-4*u.bc)^2+(u.b-4*u.ca)^2+(u.c-4*u.ab)^2+
      16*(u.ab+u.bc+u.ca)^2 := by
    unfold normSq pair
    ring
  have t : 0 ≤ 180*normSq u := by rw [h]; positivity
  linarith

structure Patch where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  o : ℝ

def turn (u : Patch) : Patch := ⟨u.b,u.c,u.d,u.a,u.f,u.g,u.h,u.e,u.o⟩

def lower (u : Patch) : Tri := ⟨u.a,u.b,u.c,u.e,u.f,u.o⟩
def upper (u : Patch) : Tri := ⟨u.c,u.d,u.a,u.g,u.h,u.o⟩

def inner (u v : Patch) := (pair (lower u) (lower v) + pair (upper u) (upper v))/2

def mass (u : Patch) := inner u u

theorem mass_nonneg (u : Patch) : 0 ≤ mass u :=
  div_nonneg (add_nonneg (positive _) (positive _)) (by norm_num : (0:ℝ) ≤ 2)

def near (a c o : ℝ) := (3*a-c+6*o)/8
def away (a c e f o : ℝ) := (-a-c+4*e+4*f+2*o)/8

def evenSide (u : Patch) : Tri :=
  ⟨u.a,u.b,u.o,u.e,away u.a u.c u.e u.f u.o,near u.a u.c u.o⟩
def oddSide (u : Patch) : Tri :=
  ⟨u.a,u.b,u.o,u.e,near u.b u.d u.o,away u.d u.b u.h u.e u.o⟩

def tile (u v : Patch) := pair (evenSide u) (oddSide v) + pair (oddSide (turn u)) (evenSide (turn v))

def cross (u v : Patch) := (tile u v + tile (turn (turn u)) (turn (turn v)))/4

theorem subdivision (u : Patch) :
    normSq (evenSide u) + normSq (oddSide (turn u)) = 2*normSq (lower u) := by
  simp only [evenSide,oddSide,turn,lower,near,away,normSq,pair]
  ring

def wave (x y : ℝ) : Patch :=
  ⟨x,x,y,y,-x/2,-(x+y)/4,-y/2,-(x+y)/4,(x+y)/2⟩

theorem wave_mass (x y : ℝ) :
    mass (turn (wave x y)) = x^2/12+x*y/30+y^2/12 := by
  simp only [mass,inner,lower,upper,pair,turn,wave]
  ring

def representer : Patch := ⟨-3/8,0,3/8,0,7/32,-11/32,-7/32,11/32,0⟩

theorem representer_mass : mass representer = 17/960 := by
  norm_num [mass,inner,pair,lower,upper,representer]

theorem split (u : Patch) (x y : ℝ) :
    cross u (wave x y) =
      (y*(u.d-u.c)-x*(u.a-u.b))/60 + (y-x)*inner u representer := by
  simp only [cross,tile,evenSide,oddSide,turn,lower,upper,near,away,wave,inner,pair,representer]
  ring

theorem corner_rule (u : Patch) :
    cross u (wave 1 1) = (-u.a+u.b-u.c+u.d)/60 := by
  rw [split]
  ring

end DDM.CrossedCell
```

</details>

### AxialWave graph

A polynomial envelope enforces both axial endpoints. Finite sums give its exact squared mass and increment budget.

<p id="chapter-route-58" align="center"><a href="../../Visualization/routes/chapter-route-58.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-58-mobile.svg"><img src="../../Visualization/routes/chapter-route-58.svg" width="1080" alt="An axial mode with fixed ends"></picture></a></p><p><strong>Fig. A16.</strong> An axial mode with fixed ends.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    trial_mass --> sum_amp
    trial_mass --> sum_delta
    budget_eq --> sum_delta
```</pre></details>

<details>
<summary>Lean 4 · AxialWave</summary>

```lean4 AxialWave
module
public import CrossedCell

@[expose] public section
noncomputable section
open DDM.CrossedCell
open Finset
namespace DDM.AxialWave

def amp (n j : ℕ) : ℝ := (j:ℝ)*(n-j:ℝ)
def delta (n j : ℕ) := amp n (j+1)-amp n j
def mode (n j : ℕ) := wave (amp n j) (amp n (j+1))

def primitive (n t : ℝ) :=
  n^2*t*(t-1)*(2*t-1)/6 - n*t^2*(t-1)^2/2 +
    (t-1)*t*(2*t-1)*(3*t^2-3*t-1)/30

def increment (n t : ℝ) :=
  t*(n-1)^2-2*(n-1)*t*(t-1)+2*t*(t-1)*(2*t-1)/3

theorem sum_amp (n k : ℕ) :
    (∑ j ∈ range k, (amp n j)^2) = primitive n k := by
  induction k with
  | zero => simp [primitive]
  | succ k ih =>
    rw [sum_range_succ,ih]
    unfold primitive amp
    push_cast
    ring

theorem sum_delta (n k : ℕ) :
    (∑ j ∈ range k, (delta n j)^2) = increment n k := by
  induction k with
  | zero => simp [increment]
  | succ k ih =>
    rw [sum_range_succ,ih]
    unfold increment delta amp
    push_cast
    ring

def factor (n : ℕ) : ℝ := (n:ℝ)*(n-1:ℝ)*(n+1:ℝ)
def energy (n : ℕ) := factor n * (6*(n:ℝ)^2+1)/900
def budget (n : ℕ) := factor n * 17/2880

theorem trial_mass (n : ℕ) :
    (∑ j ∈ range n, mass (turn (mode n j))) = energy n := by
  have h (j : ℕ) : mass (turn (mode n j)) =
      (amp n j)^2/5 + ((amp n (j+1))^2-(amp n j)^2)/10 - (delta n j)^2/60 := by
    rw [mode,wave_mass,delta]
    ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,← sum_div,← sum_div,
    sum_amp,sum_delta,sum_range_sub (fun j => (amp n j)^2)]
  simp only [primitive,increment,energy,factor,amp,Nat.cast_zero]
  ring

theorem budget_eq (n : ℕ) :
    (∑ j ∈ range n, (delta n j)^2*(17/960)) = budget n := by
  rw [← sum_mul,sum_delta,increment,budget,factor]
  ring

theorem positive_mass {n : ℕ} (h : 2 ≤ n) : 0 < energy n ∧ 0 < budget n := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h
  have hp : 0 < factor n := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  unfold energy budget
  constructor <;> positivity

def ratio (n : ℕ) := 85 / (16*(6*(n:ℝ)^2+1))

theorem relative_budget (n : ℕ) : budget n = ratio n * energy n := by
  unfold budget ratio energy
  field_simp
  ring

theorem ratio_decay {n : ℕ} (h : 2 ≤ n) : ratio n < 1/(n:ℝ)^2 := by
  have hh : 0 < (n:ℝ) := by exact_mod_cast Nat.lt_of_succ_lt h
  rw [ratio,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (n:ℝ)]

end DDM.AxialWave
```

</details>

### CrossedTrace graph

Telescoping and completion of a square give an upper bound on the inf-sup constant that tends to zero even with unrestricted tests.

<p id="chapter-route-59" align="center"><a href="../../Visualization/routes/chapter-route-59.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-59-mobile.svg"><img src="../../Visualization/routes/chapter-route-59.svg" width="1080" alt="The upper bound for crossed traces"></picture></a></p><p><strong>Fig. A17.</strong> The upper bound for crossed traces.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    column --> square
    column --> cancel
    total --> column
    inf_sup_upper --> amount
    inf_sup_upper --> total
    small_pairing --> ends
    small_pairing --> amount
    small_pairing --> left_nn
    small_pairing --> inf_sup_upper
    fails --> small_pairing
    no_uniform --> fails
```</pre></details>

<details>
<summary>Lean 4 · CrossedTrace</summary>

```lean4 CrossedTrace
module
public import AxialWave

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.AxialWave
namespace DDM.CrossedTrace

def shift (u : Patch) (s : ℝ) : Patch :=
  ⟨u.a+3*s/8,u.b,u.c-3*s/8,u.d,u.e-7*s/32,u.f+11*s/32,u.g+7*s/32,
   u.h-11*s/32,u.o⟩

theorem square (u : Patch) (s : ℝ) :
    mass (shift u s) = mass u - 2*s*CrossedCell.inner u representer + s^2*(17/960) := by
  simp only [mass,CrossedCell.inner,lower,upper,pair,shift,representer]
  ring

structure Grid where
  vertex : ℕ → ℕ → ℝ
  horiz : ℕ → ℕ → ℝ
  vert : ℕ → ℕ → ℝ
  center : ℕ → ℕ → ℝ

def cell (U : Grid) (i j : ℕ) : Patch :=
  ⟨U.vertex i j,U.vertex (i+1) j,U.vertex (i+1) (j+1),U.vertex i (j+1),
    U.horiz i j,U.vert (i+1) j,U.horiz i (j+1),U.vert i j,U.center i j⟩

def trial (n : ℕ) : Grid where
  vertex := fun _ j => amp n j
  horiz := fun _ j => -amp n j/2
  vert := fun _ j => -(amp n j + amp n (j+1))/4
  center := fun _ j => (amp n j + amp n (j+1))/2

theorem restriction (n i j : ℕ) : cell (trial n) i j = mode n j := rfl

def clamped (n : ℕ) (Q : Grid) : Prop :=
  ∀ i, Q.vertex i 0 = 0 ∧ Q.vertex i n = 0 ∧ Q.horiz i 0 = 0 ∧ Q.horiz i n = 0

theorem ends (n : ℕ) : clamped n (trial n) := by
  intro i
  simp [trial,amp]

def leftMass (l n : ℕ) (U : Grid) :=
  ∑ i ∈ range l, ∑ j ∈ range n, mass (cell U i j)

def rightMass (l n : ℕ) (Q : Grid) :=
  ∑ i ∈ range l, ∑ j ∈ range n, mass (turn (cell Q i j))

def mixed (l n : ℕ) (U Q : Grid) :=
  ∑ i ∈ range l, ∑ j ∈ range n, cross (cell U i j) (cell Q i j)

theorem amount (l n : ℕ) : rightMass l n (trial n) = (l:ℝ)*energy n := by
  simp only [rightMass,restriction,trial_mass,sum_const,card_range,nsmul_eq_mul]

theorem left_nn (l n : ℕ) (U : Grid) : 0 ≤ leftMass l n U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _

theorem cancel (U : Grid) (i n : ℕ) :
    (∑ j ∈ range n, cross (cell U i j) (cell (trial n) i j)) =
      ∑ j ∈ range n, delta n j*CrossedCell.inner (cell U i j) representer := by
  let w (j : ℕ) := amp n j*(U.vertex i j-U.vertex (i+1) j)
  have h (j : ℕ) : cross (cell U i j) (cell (trial n) i j) =
      (w (j+1)-w j)/60 + delta n j*CrossedCell.inner (cell U i j) representer :=
    CrossedCell.split _ _ _
  simp_rw [h]
  rw [sum_add_distrib,← sum_div,sum_range_sub]
  simp [w,amp]

theorem column (U : Grid) (i n : ℕ) (s : ℝ) :
    0 ≤ (∑ j ∈ range n, mass (cell U i j)) -
      2*s*(∑ j ∈ range n, cross (cell U i j) (cell (trial n) i j)) +
      s^2*budget n := by
  rw [cancel,← budget_eq,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro j _
  have hs := mass_nonneg (shift (cell U i j) (s*delta n j))
  rw [square] at hs
  exact hs.trans_eq (by ring)

theorem total (U : Grid) (l n : ℕ) (s : ℝ) :
    0 ≤ leftMass l n U - 2*s*mixed l n U (trial n) + s^2*((l:ℝ)*budget n) := by
  have h := sum_nonneg (s := range l) (fun i _ => column U i n s)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  unfold leftMass mixed
  exact h.trans_eq (by ring)

theorem inf_sup_upper {l n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) (U : Grid) :
    (mixed l n U (trial n))^2 ≤
      ratio n * leftMass l n U * rightMass l n (trial n) := by
  have hb : 0 < (l:ℝ)*budget n := mul_pos (by exact_mod_cast hl) (positive_mass hn).2
  have h := total U l n (mixed l n U (trial n)/((l:ℝ)*budget n))
  have ht := (positive_mass hn).2
  field_simp at h
  have hi : (mixed l n U (trial n))^2 ≤ leftMass l n U * ((l:ℝ)*budget n) := by
    linarith only [h]
  rw [amount]
  rw [relative_budget] at hi
  exact hi.trans_eq (by ring)

theorem small_pairing {l n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) :
    ∃ Q : Grid, clamped n Q ∧ 0 < rightMass l n Q ∧
      ∀ U : Grid, (mixed l n U Q)^2 ≤
        (1/(n:ℝ)^2) * leftMass l n U * rightMass l n Q := by
  have hp : 0 < rightMass l n (trial n) := by
    rw [amount]
    exact mul_pos (by exact_mod_cast hl) (positive_mass hn).1
  refine ⟨trial n,ends n,hp,fun U => (inf_sup_upper hl hn U).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ratio_decay hn).le (left_nn _ _ _)) hp.le

def Stable (l n : ℕ) (b : ℝ) : Prop :=
  ∀ Q, clamped n Q → 0 < rightMass l n Q →
    ∃ U, 0 < leftMass l n U ∧
      b^2 * leftMass l n U * rightMass l n Q ≤ (mixed l n U Q)^2

theorem fails {l n : ℕ} {b : ℝ} (hl : 0 < l) (hn : 2 ≤ n)
    (hb : 1/(n:ℝ) < b) : ¬ Stable l n b := by
  obtain ⟨Q,hq,hr,h⟩ := small_pairing hl hn
  intro hs
  obtain ⟨U,hu,hm⟩ := hs Q hq hr
  have hk : 1/(n:ℝ)^2 < b^2 := by
    have hp := pow_lt_pow_left₀ hb (by positivity) (by decide : (2:ℕ) ≠ 0)
    simpa only [div_pow,one_pow] using hp
  exact (not_le.mpr (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk hu) hr))
    (hm.trans (h U))

theorem no_uniform {b : ℝ} (hb : 0 < b) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ l : ℕ, 0 < l → ¬ Stable l n b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/b)
  refine ⟨max k 2,fun n hn l hl => fails hl ((le_max_right _ _).trans hn) ?_⟩
  have hn' : 1/b < (n:ℝ) := hk.trans_le
    (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have hp := (one_div_pos.mpr hb).trans hn'
  rw [div_lt_iff₀ hp,mul_comm]
  exact (div_lt_iff₀ hb).mp hn'

end DDM.CrossedTrace
```

</details>

### TraceBlend graph

Two rational sums of squares imply a uniform lower bound for a fixed positive share of nodal transfer.

<p id="chapter-route-60" align="center"><a href="../../Visualization/routes/chapter-route-60.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-60-mobile.svg"><img src="../../Visualization/routes/chapter-route-60.svg" width="1080" alt="A lower bound for blended transfer"></picture></a></p><p><strong>Fig. A18.</strong> A lower bound for blended transfer.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    compatible --> cross_identity
    direct --> mass_identity
    comparison --> direct
    nonnegative --> compatible
    diagonal --> nonnegative
    lower_bound --> comparison
    lower_bound --> diagonal
    uniform --> comparison
    uniform --> lower_bound
```</pre></details>

<details>
<summary>Lean 4 · TraceBlend</summary>

```lean4 TraceBlend
module
public import CrossedTrace

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.CrossedTrace
namespace DDM.TraceBlend

def first (x p y q z a b e o : ℝ) :=
  6*(x+p)^2 + 6*p^2 + 6*(y+q)^2 + 6*q^2 + 8*z^2 +
    2*(a+b-4*o)^2 + 5*(a-b)^2 + 20*(e+2*o)^2

def second (x p y q z a b e o : ℝ) :=
  50*(x+8*p/25)^2 + (72/25)*p^2 + 10*(y-2*q/5)^2 + (432/5)*q^2 +
    24*z^2 + 34*(a-3*b/17-8*e/17+4*o/17)^2 +
    (220/17)*(b+e/11-26*o/11)^2 + (708/11)*(e+94*o/59)^2 + (8640/59)*o^2

def coords (u : Patch) (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :=
  f (u.a-u.c) (u.e-u.f-u.g+u.h) (u.b-u.d) (u.e+u.f-u.g-u.h)
    (u.e-u.f+u.g-u.h) (u.a+u.c) (u.b+u.d) (u.e+u.f+u.g+u.h) u.o

theorem cross_identity (u : Patch) : 720*cross u u = coords u first := by
  simp only [cross,tile,evenSide,oddSide,turn,near,away,pair,coords,first]
  ring

theorem mass_identity (u : Patch) :
    720*(4*mass u-mass (turn u)) = coords u second := by
  simp only [mass, CrossedCell.inner,lower,upper,turn,pair,coords,second]
  ring

theorem compatible (u : Patch) : 0 ≤ cross u u := by
  have h : 0 ≤ coords u first := by unfold coords first; positivity
  rw [← cross_identity] at h
  linarith

theorem direct (u : Patch) : mass (turn u) ≤ 4*mass u := by
  have h : 0 ≤ coords u second := by unfold coords second; positivity
  rw [← mass_identity] at h
  linarith

theorem comparison (l n : ℕ) (Q : Grid) : rightMass l n Q ≤ 4*leftMass l n Q := by
  rw [rightMass,leftMass,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  exact sum_le_sum fun _ _ => direct _

theorem nonnegative (l n : ℕ) (Q : Grid) : 0 ≤ mixed l n Q Q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => compatible _

def blend (t : ℝ) (l n : ℕ) (U Q : Grid) :=
  (1-t)*mixed l n U Q + t*(∑ i ∈ range l, ∑ j ∈ range n,
    CrossedCell.inner (cell U i j) (cell Q i j))

theorem diagonal {t : ℝ} (ht : t ≤ 1) (l n : ℕ) (Q : Grid) :
    t*leftMass l n Q ≤ blend t l n Q Q :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht) (nonnegative l n Q))

theorem lower_bound {t : ℝ} (hp : 0 < t) (ht : t ≤ 1) (l n : ℕ) (Q : Grid) :
    (t/2)^2 * leftMass l n Q * rightMass l n Q ≤ (blend t l n Q Q)^2 := by
  have hq := left_nn l n Q
  calc
    _ ≤ (t/2)^2 * leftMass l n Q * (4*leftMass l n Q) :=
      mul_le_mul_of_nonneg_left (comparison _ _ _) (by positivity)
    _ = (t*leftMass l n Q)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hp.le hq) (diagonal ht l n Q) 2

theorem uniform {t : ℝ} (hp : 0 < t) (ht : t ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (l n : ℕ) (Q : Grid), clamped n Q → 0 < rightMass l n Q →
      ∃ U : Grid, clamped n U ∧ 0 < leftMass l n U ∧
        b^2 * leftMass l n U * rightMass l n Q ≤ (blend t l n U Q)^2 := by
  refine ⟨t/2,by positivity,?_⟩
  intro l n Q hq hr
  exact ⟨Q,hq,by linarith only [hr,comparison l n Q],lower_bound hp ht _ _ _⟩

end DDM.TraceBlend
```

</details>

### TrialAudit graph

Certify an evaluated history proposal by its full defect estimate. Finite termination allows either check and immediate exit on a certified candidate.

<p id="chapter-route-61" align="center"><a href="../../Visualization/routes/chapter-route-61.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-61-mobile.svg"><img src="../../Visualization/routes/chapter-route-61.svg" width="1080" alt="Checking a proposal from iteration history"></picture></a></p><p><strong>Fig. A19.</strong> Checking a proposal from iteration history.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    accepted --> reverse_bound
    terminates --> accepted
    terminates --> prior
```</pre></details>

<details>
<summary>Lean 4 · TrialAudit</summary>

```lean4 TrialAudit
module
public import SafeStep

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly
open DDM.StressBall DDM.EnergyTrace DDM.NeuralTrace DDM.FiniteExit
namespace DDM.TrialAudit

variable {m c r θ ε : ℝ}

theorem reverse_bound {J : Type} [Fintype J] {x y z : J → ℝ}
    (hθ : 0 ≤ θ) (h : (1+θ)*size (y-z) ≤ θ*size (x-y)) :
    size (y-z) ≤ θ*size (x-z) := by
  have hh := Inversion.subtraction (x-z) (y-z)
  rw [show x-z-(y-z) = x-y by abel] at hh
  linarith only [h,mul_le_mul_of_nonneg_left hh hθ]

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

variable {x y z f : J → ℝ} {u : ∀ i, I i → ℝ} {p : ∀ i, S i → ℝ}

def After (m r θ : ℝ) (f x y : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) :=
  staticField A p ∧ (1+θ)*(size (force A p-f)+size (NeuralTrace.defect A y u p)) ≤
    θ*(m-r)*size (x-y)

theorem accepted (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hm : r < m) (hθ : 0 ≤ θ) (hz : response A z = f)
    (h : After A m r θ f x y u p) : size (y-z) ≤ θ*size (x-z) := by
  obtain ⟨he,hg'⟩ := certificate A hg ht hr hz h.1 y u
  have hh := (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm.le)).trans hg'
  have hb := (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1+θ)).trans h.2
  apply reverse_bound hθ
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  linarith only [hb]

def Policy (m r c θ ε : ℝ) (f : J → ℝ) (X : ℕ → J → ℝ)
    (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ) :=
  ∀ j, Done A ε f (X j) (U j) (P j) ∨
    (Pass A m r c f (X j) (U j) (P j) ∧
      (Done A ε f (X (j+1)) (U (j+1)) (P (j+1)) ∨
       After A m r θ f (X j) (X (j+1)) (U (j+1)) (P (j+1)) ∨
       SafeStep.Check m c θ (force A (P j)-f) (X j-X (j+1))))

theorem prior (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hz : response A z = f)
    (h : Pass A m r c f x u p)
    (hs : SafeStep.Check m c θ (force A p-f) (x-y)) :
    size (y-z) ≤ θ*size (x-z) := by
  obtain ⟨hd,hv,hw⟩ := transfer A hg hz h.1 x u
  have hb := GapCone.guard hr hc hm hv (gap_identity A ht x z u p) h.2
  have h0 := hr.trans hc
  have hh := project_estimate h0 hm hd hv hw hb
  have hk := SafeStep.certified_step h0 hm ((GapCone.size_mul h0).mp hh) hs
  rwa [show x-z-(x-y) = y-z by abel] at hk

theorem terminates (hg : Geometry A) (ht : Materials A m r)
    (hr : 0 ≤ r) (hc : r ≤ c) (hm : c < m) (hθ : 0 ≤ θ) (hl : θ < 1)
    (hε : 0 < ε) (hz : response A z = f)
    {X : ℕ → J → ℝ} {U : ℕ → ∀ i, I i → ℝ} {P : ℕ → ∀ i, S i → ℝ}
    (hs : Policy A m r c θ ε f X U P) :
    ∃ n, Done A ε f (X n) (U n) (P n) ∧
      size (X n-z) ≤ size (strains A (X n) z (U n)) ∧
      size (strains A (X n) z (U n)) ≤ ε/(m-r) := by
  have event : ∃ n, Done A ε f (X n) (U n) (P n) := by
    by_contra! h
    have H (j : ℕ) := (hs j).resolve_left (h j)
    have bound (j : ℕ) : size (X j-z) ≤ θ^j*size (X 0-z) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',mul_assoc]
        apply le_trans _ (mul_le_mul_of_nonneg_left ih hθ)
        rcases (H j).2.resolve_left (h (j+1)) with ha | hb
        · exact accepted A hg ht hr (hc.trans_lt hm) hθ hz ha
        · exact prior A hg ht hr hc hm hz (H j).1 hb
    have hp : 0 < 2*(m+c) := by linarith
    obtain ⟨n,hn⟩ := small_power hθ hl (div_pos hε hp) (size_nn (X 0-z))
    have hh := (bound n).trans (hn n le_rfl)
    rw [le_div_iff₀ hp,mul_comm] at hh
    exact h n (cheap_exit A hg ht hr hc hm hz (H n).1 hh)
  obtain ⟨n,hn⟩ := event
  have ht' := certificate A hg ht hr hz hn.1 (X n) (U n)
  refine ⟨n,hn,ht'.1,?_⟩
  rw [le_div_iff₀ (by linarith : 0 < m-r),mul_comm]
  exact ht'.2.trans hn.2

end DDM.TrialAudit
```

</details>

### RadialLaw graph

Euclidean clipping is firmly nonexpansive. Stack balls with distinct radii before applying a contractive pullback.

<p id="chapter-route-62" align="center"><a href="../../Visualization/routes/chapter-route-62.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-62-mobile.svg"><img src="../../Visualization/routes/chapter-route-62.svg" width="1080" alt="Radial clipping of stress blocks"></picture></a></p><p><strong>Fig. A20.</strong> Radial clipping of stress blocks.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    firm_clip --> inside
    firm_clip --> normal
    firm_each --> firm_clip
    centered_blocks --> firm_each
```</pre></details>

<details>
<summary>Lean 4 · RadialLaw</summary>

```lean4 RadialLaw
module
public import GapCone

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.StressBall DDM.Directional
namespace DDM.RadialLaw

variable {J : Type} [Fintype J] {a m r : ℝ}

def clip (a : ℝ) (x : J → ℝ) :=
  if size x ≤ a then x else (a/size x) • x

theorem inside (ha : 0 < a) (x : J → ℝ) : size (clip a x) ≤ a := by
  unfold clip
  split
  · assumption
  · rename_i h
    have hp := ha.trans (lt_of_not_ge h)
    rw [dilation (div_nonneg ha.le hp.le),div_mul_cancel₀ _ hp.ne']

theorem normal (ha : 0 < a) (x y : J → ℝ) (hy : size y ≤ a) :
    0 ≤ (x-clip a x) ⬝ᵥ (clip a x-y) := by
  unfold clip
  split
  · simp
  · rename_i h
    have hp := ha.trans (lt_of_not_ge h)
    let k := a/size x
    have hk : k * L2 x = size x*a := by
      rw [← size_sq,sq,← mul_assoc]
      unfold k
      rw [div_mul_cancel₀ _ hp.ne',mul_comm]
    have ht : 0 ≤ x ⬝ᵥ (k • x - y) := by
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      exact sub_nonneg.mpr ((GapCone.dot_size x y).trans
        ((mul_le_mul_of_nonneg_left hy hp.le).trans_eq hk.symm))
    change 0 ≤ (x-k • x) ⬝ᵥ (k • x-y)
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,← one_sub_mul]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr (le_of_not_ge h))) ht

theorem firm_clip (ha : 0 < a) : Firm (clip (J := J) a) := by
  intro x y
  have h := normal ha x (clip a y) (inside ha y)
  have g := normal ha y (clip a x) (inside ha x)
  rw [← neg_sub (clip a x) (clip a y),dotProduct_neg] at g
  unfold L2
  rw [sub_dotProduct] at h g ⊢
  rw [sub_dotProduct]
  linarith only [h,g]

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Fintype (K i)]

def each (a : ι → ℝ) (x : (Σ i,K i) → ℝ) : (Σ i,K i) → ℝ :=
  fun j => clip (a j.1) (fun k => x ⟨j.1,k⟩) j.2

theorem firm_each {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Firm (each (K := K) a) := by
  intro x y
  unfold L2 dotProduct
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro i _
  exact firm_clip (ha i) (fun k : K i => x ⟨i,k⟩) (fun k : K i => y ⟨i,k⟩)

theorem centered_blocks {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {R : Matrix (Σ i,K i) J ℝ} (h : Nonexpanding R) (d : (Σ i,K i) → ℝ) (b : J → ℝ) :
    Centered (responseMap m r R (each a) d b) m r :=
  centered_map h (firm_each ha) d b

end DDM.RadialLaw
```

</details>

### Cancellation graph

Summation by parts isolates two boundary sums. A vertical-midpoint test on one side has exactly computable mass and pairing.

<p id="chapter-route-63" align="center"><a href="../../Visualization/routes/chapter-route-63.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-63-mobile.svg"><img src="../../Visualization/routes/chapter-route-63.svg" width="1080" alt="Cancellation by summation by parts"></picture></a></p><p><strong>Fig. A21.</strong> Cancellation by summation by parts.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    by_parts --> increment_step
    one_column --> cell_value
    one_column --> by_parts
    twice --> one_column
    pairing --> twice
    pairing --> sum_inc
    pairing --> probe_ends
    probe_mass --> sum_inc
    probe_mass --> probe_cell
    realized --> total_pos
    realized --> probe_ends
    realized --> pairing
    realized --> probe_mass
```</pre></details>

<details>
<summary>Lean 4 · Cancellation</summary>

```lean4 Cancellation
module
public import TraceBlend

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.AxialWave DDM.CrossedTrace
namespace DDM.Cancellation

def row (U : Grid) (i j : ℕ) := U.vertex i j - 2*U.vert i j

def side (U : Grid) (n i : ℕ) := ∑ j ∈ range n, delta n j * row U i j

def bulk (U : Grid) (l n : ℕ) :=
  ∑ i ∈ range l, ∑ j ∈ range n, U.vertex (i+1) j

theorem cell_value (u : Patch) :
    120*CrossedCell.inner u representer = u.c-u.a+2*u.h-2*u.f := by
  simp only [CrossedCell.inner,lower,upper,pair,representer]
  ring

theorem increment_step (n j : ℕ) : delta n (j+1)+2 = delta n j := by
  unfold delta amp
  push_cast
  ring

theorem by_parts {n : ℕ} {f : ℕ → ℝ} (h0 : f 0 = 0) (hn : f n = 0) :
    (∑ j ∈ range n, delta n j * (f (j+1)-f j)) = 2*∑ j ∈ range n, f j := by
  let z (k : ℕ) := (delta n k+2)*f k
  have hz (j : ℕ) : delta n j * (f (j+1)-f j) = (z (j+1)-z j)+2*f j := by
    unfold z
    rw [increment_step]
    ring
  simp_rw [hz]
  rw [sum_add_distrib,sum_range_sub,← mul_sum]
  simp [z,hn,h0]

theorem one_column {n : ℕ} {U : Grid} (hu : clamped n U) (i : ℕ) :
    120*(∑ j ∈ range n, cross (cell U i j) (cell (trial n) i j)) =
      2*(∑ j ∈ range n, U.vertex (i+1) j)+(side U n (i+1)-side U n i) := by
  rw [cancel,mul_sum,← by_parts (hu (i+1)).1 (hu (i+1)).2.1,
    side,side,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm,cell_value]
  unfold row cell
  ring

theorem twice {n : ℕ} {U : Grid} (hu : clamped n U) (l : ℕ) :
    120*mixed l n U (trial n) = 2*bulk U l n + (side U n l-side U n 0) := by
  rw [mixed,mul_sum]
  simp_rw [one_column hu]
  rw [sum_add_distrib,sum_range_sub,← mul_sum]
  rfl

def totalDelta (n : ℕ) := factor n/3

theorem sum_inc (n : ℕ) : (∑ j ∈ range n, (delta n j)^2) = totalDelta n := by
  rw [sum_delta,increment,totalDelta,factor]
  ring

theorem total_pos {n : ℕ} (hn : 2 ≤ n) : 0 < totalDelta n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold totalDelta factor
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)

def probe (n : ℕ) : Grid where
  vertex := fun _ _ => 0
  horiz := fun _ _ => 0
  vert := fun i j => if i=0 then delta n j else 0
  center := fun _ _ => 0

theorem probe_ends (n : ℕ) : clamped n (probe n) := by
  intro i
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem pairing {l : ℕ} (hl : 0 < l) (n : ℕ) :
    mixed l n (probe n) (trial n) = totalDelta n/60 := by
  have h := twice (probe_ends n) l
  have hleft : side (probe n) n 0 = -2*totalDelta n := by
    rw [side,← sum_inc,mul_sum]
    apply sum_congr rfl
    intro j _
    simp [row,probe]
    ring
  rw [hleft] at h
  simp [bulk,side,row,probe,Nat.ne_of_gt hl] at h
  unfold probe
  linarith only [h]

theorem probe_cell (n i j : ℕ) :
    mass (cell (probe n) i j) = if i=0 then (4/45)*(delta n j)^2 else 0 := by
  by_cases h : i=0
  · subst i
    simp [probe,cell,mass,CrossedCell.inner,pair,lower,upper]
    ring
  · simp [probe,cell,mass,CrossedCell.inner,pair,lower,upper,h]

theorem probe_mass {l : ℕ} (hl : 0 < l) (n : ℕ) :
    leftMass l n (probe n) = (4/45)*totalDelta n := by
  rw [leftMass,sum_comm]
  simp_rw [probe_cell]
  simp [hl,← mul_sum,sum_inc]

theorem realized {l n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) :
    ∃ U : Grid, clamped n U ∧ 0 < leftMass l n U ∧
      (mixed l n U (trial n))^2 = totalDelta n/320 * leftMass l n U := by
  refine ⟨probe n,probe_ends n,?_,?_⟩
  · rw [probe_mass hl]
    exact mul_pos (by norm_num) (total_pos hn)
  · rw [pairing hl,probe_mass hl]
    ring

end DDM.Cancellation
```

</details>

### SideEstimate graph

A dual upper estimate and the boundary probe give matching powers for the axial witness on clamped squares.

<p id="chapter-route-64" align="center"><a href="../../Visualization/routes/chapter-route-64.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-64-mobile.svg"><img src="../../Visualization/routes/chapter-route-64.svg" width="1080" alt="A boundary probe and its dual estimate"></picture></a></p><p><strong>Fig. A22.</strong> A boundary probe and its dual estimate.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    local_bounds --> triangle_bound
    core --> local_bounds
    core --> sum_square
    surface --> local_bounds
    surface --> core
    surface --> border
    sandwich --> surface
    sandwich --> size_wave
    sandwich --> powers
```</pre></details>

<details>
<summary>Lean 4 · SideEstimate</summary>

```lean4 SideEstimate
module
public import Cancellation

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.AxialWave DDM.CrossedTrace DDM.Cancellation
namespace DDM.SideEstimate

theorem triangle_bound (u : Tri) :
    2*(u.a^2+u.b^2+u.c^2)+8*(u.ab^2+u.bc^2+u.ca^2) ≤ 180*normSq u := by
  rw [← sub_nonneg]
  have h : 180*normSq u - (2*(u.a^2+u.b^2+u.c^2)+8*(u.ab^2+u.bc^2+u.ca^2)) =
      (u.a-u.b)^2+(u.b-u.c)^2+(u.c-u.a)^2+
      2*((u.a-2*u.bc)^2+(u.b-2*u.ca)^2+(u.c-2*u.ab)^2)+16*(u.ab+u.bc+u.ca)^2 := by
    unfold normSq pair
    ring
  rw [h]
  positivity

theorem local_bounds (u : Patch) :
    u.b^2 ≤ 180*mass u ∧ (u.a-2*u.h)^2 ≤ 360*mass u ∧
    (u.b-2*u.f)^2 ≤ 360*mass u := by
  have hl := triangle_bound (lower u)
  have hr := triangle_bound (upper u)
  have he : mass u = (normSq (lower u)+normSq (upper u))/2 := rfl
  rw [he]
  have h : u.a^2+u.b^2+4*u.h^2+4*u.f^2 ≤
      90*(normSq (lower u)+normSq (upper u)) := by
    have hs : 2*(u.a^2+u.b^2+u.c^2)+8*(u.e^2+u.f^2+u.o^2)+
        (2*(u.c^2+u.d^2+u.a^2)+8*(u.g^2+u.h^2+u.o^2)) ≤
        180*normSq (lower u)+180*normSq (upper u) := add_le_add hl hr
    linarith only [hs,sq_nonneg u.a,sq_nonneg u.c,sq_nonneg u.d,sq_nonneg u.e,
      sq_nonneg u.g,sq_nonneg u.o]
  constructor
  · linarith only [h,sq_nonneg u.a,sq_nonneg u.h,sq_nonneg u.f]
  constructor
  · linarith only [h,sq_nonneg (u.a+2*u.h),sq_nonneg u.b,sq_nonneg u.f]
  · linarith only [h,sq_nonneg (u.b+2*u.f),sq_nonneg u.a,sq_nonneg u.h]

theorem sum_square (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, f i)^2 ≤ (n:ℝ)*∑ i ∈ range n, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) f

theorem core (U : Grid) (l n : ℕ) :
    (bulk U l n)^2 ≤ (l:ℝ)*n*(180*leftMass l n U) := by
  have h (i : ℕ) : (∑ j ∈ range n, U.vertex (i+1) j)^2 ≤
      (n:ℝ)*(180*∑ j ∈ range n, mass (cell U i j)) := by
    apply (sum_square _ _).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    rw [mul_sum]
    exact sum_le_sum fun j _ => (local_bounds (cell U i j)).1
  unfold bulk leftMass
  apply (sum_square _ _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg l)
  have hh := sum_le_sum (s := range l) (fun i _ => h i)
  rw [← mul_sum,← mul_sum] at hh
  exact hh

theorem border {l i : ℕ} (hi : i < l) (n k : ℕ) (U : Grid)
    (hh : ∀ j, row U k j ^ 2 ≤ 360*mass (cell U i j)) :
    (side U n k)^2 ≤ totalDelta n*(360*leftMass l n U) := by
  rw [side,← sum_inc]
  apply (sum_mul_sq_le_sq_mul_sq (range n) (delta n) (row U k)).trans
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_trans (sum_le_sum fun j (_ : j ∈ range n) => hh j)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 360)
  exact single_le_sum (f := fun a => ∑ j ∈ range n, mass (cell U a j))
    (fun _ _ => sum_nonneg fun _ _ => mass_nonneg _) (mem_range.mpr hi)

theorem surface {l n : ℕ} (hl : 0 < l) {U : Grid} (hu : clamped n U) :
    (mixed l n U (trial n))^2 ≤ 3/20*((l:ℝ)*n+totalDelta n)*leftMass l n U := by
  cases l with
  | zero => contradiction
  | succ k =>
    have left := border hl n 0 U fun j => (local_bounds (cell U 0 j)).2.1
    have right := border (Nat.lt_succ_self k) n (k+1) U fun j => (local_bounds (cell U k j)).2.2
    have triangle3 (a b c : ℝ) : (a+(b-c))^2 ≤ 3*(a^2+b^2+c^2) := by
      linarith only [sq_nonneg (a-b),sq_nonneg (b+c),sq_nonneg (a+c)]
    have hh := triangle3 (2*bulk U (k+1) n) (side U n (k+1)) (side U n 0)
    rw [← twice hu] at hh
    linarith only [hh,left,right,core U (k+1) n]

theorem size_wave (n : ℕ) :
    rightMass n n (trial n) = (n:ℝ)*totalDelta n*(6*(n:ℝ)^2+1)/300 := by
  rw [amount,energy,totalDelta]
  ring

theorem powers {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)^2 ≤ 2*totalDelta n ∧ 1 ≤ (n:ℝ)^2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 ≤ (n:ℝ)*(n-2:ℝ)*(2*n+1:ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [totalDelta,factor]
  constructor
  · linarith only [he]
  · nlinarith

theorem sandwich {n : ℕ} (hn : 2 ≤ n) :
    clamped n (trial n) ∧ 0 < rightMass n n (trial n) ∧
    (∀ U, clamped n U → (n:ℝ)^3 * (mixed n n U (trial n))^2 ≤
        45/2 * leftMass n n U * rightMass n n (trial n)) ∧
    (∃ U, clamped n U ∧ 0 < leftMass n n U ∧
        leftMass n n U * rightMass n n (trial n) ≤
        8*(n:ℝ)^3 * (mixed n n U (trial n))^2) := by
  have hp : 0 < n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hp
  have hD := total_pos hn
  refine ⟨ends _,?_,?_,?_⟩
  · rw [size_wave]
    positivity
  · intro U hu
    have h := surface hp hu
    have hl := left_nn n n U
    have ht := mul_le_mul_of_nonneg_right (powers hn).1
      (mul_nonneg (pow_nonneg hn0.le 3) hl)
    rw [size_wave]
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hn0.le 3),ht,
       mul_nonneg (mul_nonneg hn0.le hD.le) hl]
  · obtain ⟨U,hu,hl,hx⟩ := realized hp hn
    refine ⟨U,hu,hl,?_⟩
    rw [size_wave,hx]
    have h := mul_le_mul_of_nonneg_right (powers hn).2
      (mul_nonneg (mul_nonneg hn0.le hD.le) hl.le)
    linarith only [h,mul_pos (mul_pos hn0 hD) hl]

end DDM.SideEstimate
```

</details>

### Envelope graph

A quartic sequence and its two discrete differences obey mesh-independent weighted energy inequalities.

<p id="chapter-route-65" align="center"><a href="../../Visualization/routes/chapter-route-65.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-65-mobile.svg"><img src="../../Visualization/routes/chapter-route-65.svg" width="1080" alt="Bounds for the quartic envelope"></picture></a></p><p><strong>Fig. A23.</strong> Bounds for the quartic envelope.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    sum_energy --> zeroEnds
    sum_energy --> advance
    estimates --> sum_weight
    estimates --> curvature
    estimates --> sum_energy
    estimates --> growth
```</pre></details>

<details>
<summary>Lean 4 · Envelope</summary>

```lean4 Envelope
module
public import SideEstimate

@[expose] public section
noncomputable section
open Finset DDM.SideEstimate
namespace DDM.Envelope

def poly (n x : ℝ) := x*(x+1)*(n-x)*(n-1-x)
def w (n i : ℕ) := poly n i
def step (n i : ℕ) := w n (i+1)-w n i
def back (n i : ℕ) := w n i-poly n (i-1:ℝ)
def curve (n i : ℕ) := back n i-step n i

theorem zeroEnds (n : ℕ) : w n 0 = 0 ∧ w n n = 0 ∧ back n 0 = 0 ∧ back n n = 0 := by
  simp [w,poly,back]

theorem advance (n i : ℕ) : back n (i+1) = step n i := by
  simp [back,step,w]

def product5 (n : ℝ) := n*(n-2)*(n-1)*(n+1)*(n+2)
def sqTotal (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range n, (f j)^2

theorem sum_weight (n : ℕ) : (∑ j ∈ range n, w n j) = product5 n/30 := by
  let F (x : ℝ) := (x-1)*x*(2*x-1)*(3*x^2-3*x-1)/30 +
    (2-2*n:ℝ)*x^2*(x-1)^2/4 + ((n:ℝ)^2-3*n+1)*x*(x-1)*(2*x-1)/6 +
    (n:ℝ)*(n-1:ℝ)*x*(x-1)/2
  have h (j : ℕ) : w n j = F (j+1:ℕ) - F j := by
    dsimp only [F,w,poly]
    push_cast
    ring
  simp_rw [h]
  rw [sum_range_sub (fun j : ℕ => F j)]
  dsimp [F,product5]
  ring

theorem curvature (n : ℕ) : sqTotal n (curve n) = 4*product5 n/5 := by
  let F (x : ℝ) := 144*(x-1)*x*(2*x-1)*(3*x^2-3*x-1)/30 +
    (-288*n+288:ℝ)*x^2*(x-1)^2/4 +
    (144*((n:ℝ)-1)^2+48*((n:ℝ)^2-3*n+2))*x*(x-1)*(2*x-1)/6 -
    48*(n-1:ℝ)*((n:ℝ)^2-3*n+2)*x*(x-1)/2 +
    4*((n:ℝ)^2-3*n+2)^2*x
  have h (j : ℕ) : (curve n j)^2 = F (j+1:ℕ) - F j := by
    dsimp only [F,curve,back,step,w,poly]
    push_cast
    ring
  unfold sqTotal
  simp_rw [h]
  rw [sum_range_sub (fun j : ℕ => F j)]
  dsimp [F,product5]
  ring

theorem sum_energy (n : ℕ) :
    sqTotal n (step n) = ∑ j ∈ range n, w n j * curve n j := by
  let f (j : ℕ) := w n j * back n j
  have ht (j : ℕ) : (step n j)^2 = (f (j+1)-f j)+w n j * curve n j := by
    dsimp only [f,curve]
    rw [advance,step]
    ring
  unfold sqTotal
  simp_rw [ht]
  rw [sum_add_distrib,sum_range_sub]
  simp [f,(zeroEnds n).1,(zeroEnds n).2.1]

theorem growth {n : ℕ} (hn : 3 ≤ n) : 9*(n:ℝ)^5 ≤ 20*product5 n := by
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h : (0:ℝ) ≤ n-3 := by linarith
  let z := (n:ℝ)-3
  have he : 20*product5 n-9*(n:ℝ)^5 =
      11*z^5+165*z^4+890*z^3+2070*z^2+1835*z+213 := by
    unfold product5 z
    ring
  rw [← sub_nonneg,he]
  have hz : 0 ≤ z := h
  positivity

theorem estimates {n : ℕ} (hn : 3 ≤ n) :
    0 < sqTotal n (w n) ∧ (n:ℝ)^4*sqTotal n (curve n) ≤ 1600*sqTotal n (w n) ∧
    (sqTotal n (step n))^2 ≤ sqTotal n (w n)*sqTotal n (curve n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := sum_square n (w n)
  rw [sum_weight] at he
  have hm := growth hn
  have hg : 0 < product5 n := by linarith only [hm,pow_pos hp 5]
  refine ⟨?_,?_,?_⟩
  · exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) he) hp.le
  · rw [curvature]
    apply le_of_mul_le_mul_left _ hp
    unfold sqTotal
    linarith only [he,mul_le_mul_of_nonneg_right hm hg.le]
  · rw [sum_energy]
    exact sum_mul_sq_le_sq_mul_sq (range n) _ _

end DDM.Envelope
```

</details>

### Taper graph

Two explicit flux differences telescope. The remaining pairing depends on second differences and products of first differences.

<p id="chapter-route-66" align="center"><a href="../../Visualization/routes/chapter-route-66.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-66-mobile.svg"><img src="../../Visualization/routes/chapter-route-66.svg" width="1080" alt="Telescoping fluxes"></picture></a></p><p><strong>Fig. A24.</strong> Telescoping fluxes.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    difference --> local_data
    difference --> expansion
    telescoping --> difference
```</pre></details>

<details>
<summary>Lean 4 · Taper</summary>

```lean4 Taper
module
public import Envelope

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.CrossedTrace DDM.Envelope
namespace DDM.Taper

def lift (a b c d : ℝ) : Patch :=
  ⟨a,b,c,d,-(a+b)/4,-(b+c)/4,-(c+d)/4,-(d+a)/4,(a+b+c+d)/4⟩

def waveform (n : ℕ) : Grid where
  vertex := fun i j => w n i * w n j
  horiz := fun i j => -(w n i*w n j+w n (i+1)*w n j)/4
  vert := fun i j => -(w n i*w n j+w n i*w n (j+1))/4
  center := fun i j =>
    (w n i*w n j+w n (i+1)*w n j+w n (i+1)*w n (j+1)+w n i*w n (j+1))/4

theorem compatible (n : ℕ) : clamped n (waveform n) := by
  intro i
  simp [waveform,(zeroEnds n).1,(zeroEnds n).2.1]

theorem local_data (n i j : ℕ) : cell (waveform n) i j =
    lift (w n i*w n j) (w n (i+1)*w n j) (w n (i+1)*w n (j+1)) (w n i*w n (j+1)) := by
  simp only [cell,waveform,lift]
  congr 2 <;> ring

def residual (u : Patch) :=
  3*u.a-7*u.b+15*u.c-7*u.d+4*(u.e+u.f+u.g+u.h+u.o)

theorem expansion (u : Patch) (a b c d : ℝ) :
    720*cross u (lift a b c d) =
      (3*a-9*b+3*c-9*d)*(u.a+u.c)+(-a+13*b-c+d)*u.b+(-a+b-c+13*d)*u.d+
      (-8*a+8*b+4*c-4*d)*u.e+(4*a+8*b-8*c-4*d)*u.f+
      (4*a-4*b-8*c+8*d)*u.g+(-8*a-4*b+4*c+8*d)*u.h+4*(a-b+c-d)*u.o := by
  simp only [cross,tile,evenSide,oddSide,turn,near,away,pair,lift]
  ring

def vertical (n : ℕ) (U : Grid) (i j : ℕ) :=
  12*w n j*(w n i*U.vertex i j-w n (i+1)*U.vertex (i+1) j) +
  6*w n i*back n j*U.vertex (i+1) j +
  6*step n i*w n j*(U.vertex i j-2*U.horiz i j)

def horizontal (n : ℕ) (U : Grid) (i j : ℕ) :=
  6*w n j*back n i*U.vertex i (j+1) +
  6*step n j*w n i*(U.vertex i j-2*U.vert i j)

def remainder (n : ℕ) (U : Grid) (i j : ℕ) :=
  6*w n i*curve n j*(cell U i j).b + 6*curve n i*w n j*(cell U i j).d +
  step n i*step n j*residual (cell U i j)

theorem difference (n : ℕ) (U : Grid) (i j : ℕ) :
    720*cross (cell U i j) (cell (waveform n) i j) =
      (vertical n U i (j+1)-vertical n U i j) +
      (horizontal n U (i+1) j-horizontal n U i j) + remainder n U i j := by
  rw [local_data,expansion]
  simp only [vertical,horizontal,remainder,residual,cell,curve,advance]
  unfold step
  ring

theorem telescoping (n : ℕ) (U : Grid) :
    720*mixed n n U (waveform n) =
      ∑ i ∈ range n, ∑ j ∈ range n, remainder n U i j := by
  have hv (i : ℕ) :
      (∑ j ∈ range n, (vertical n U i (j+1)-vertical n U i j)) = 0 := by
    rw [sum_range_sub]
    obtain ⟨a,b,c,d⟩ := zeroEnds n
    simp [vertical,a,b,c,d]
  have hh : (∑ i ∈ range n, ∑ j ∈ range n,
      (horizontal n U (i+1) j-horizontal n U i j)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [sum_range_sub (fun i => horizontal n U i j)]
    obtain ⟨a,b,c,d⟩ := zeroEnds n
    simp [horizontal,a,b,c,d]
  unfold mixed
  rw [mul_sum]
  have hin (i : ℕ) : 720*(∑ j ∈ range n, cross (cell U i j) (cell (waveform n) i j)) =
      (∑ j ∈ range n, (horizontal n U (i+1) j-horizontal n U i j)) +
      ∑ j ∈ range n, remainder n U i j := by
    rw [mul_sum]
    simp_rw [difference]
    rw [sum_add_distrib,sum_add_distrib,hv,zero_add]
  simp_rw [hin]
  rw [sum_add_distrib,hh,zero_add]

end DDM.Taper
```

</details>

### MixedBound graph

A doubly tapered wave yields an inverse-square upper bound for the inf-sup constant, even with unrestricted tests.

<p id="chapter-route-67" align="center"><a href="../../Visualization/routes/chapter-route-67.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-67-mobile.svg"><img src="../../Visualization/routes/chapter-route-67.svg" width="1080" alt="An upper bound from a tapered wave"></picture></a></p><p><strong>Fig. A25.</strong> An upper bound from a tapered wave. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    residual_bound --> control
    weighted --> product
    test_size --> control
    test_size --> product
    global_bound --> control
    global_bound --> residual_bound
    global_bound --> weighted
    global_bound --> combine
    quadratic_decay --> test_size
    quadratic_decay --> global_bound
```</pre></details>

<details>
<summary>Lean 4 · MixedBound</summary>

```lean4 MixedBound
module
public import Taper

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.CrossedTrace DDM.SideEstimate DDM.Envelope DDM.Taper
namespace DDM.MixedBound

def coefficients (u : Patch) :=
  u.a^2+u.b^2+u.c^2+u.d^2+u.e^2+u.f^2+u.g^2+u.h^2+u.o^2

theorem control (u : Patch) : coefficients u ≤ 180*mass u := by
  have h : 2*(u.a^2+u.b^2+u.c^2)+8*(u.e^2+u.f^2+u.o^2)+
        (2*(u.c^2+u.d^2+u.a^2)+8*(u.g^2+u.h^2+u.o^2)) ≤
        180*normSq (lower u)+180*normSq (upper u) :=
    add_le_add (triangle_bound (lower u)) (triangle_bound (upper u))
  have he : mass u = (normSq (lower u)+normSq (upper u))/2 := rfl
  rw [he,coefficients]
  linarith only [h,sq_nonneg u.a,sq_nonneg u.c,sq_nonneg u.e,sq_nonneg u.f,
      sq_nonneg u.g,sq_nonneg u.h,sq_nonneg u.o]

theorem residual_bound (u : Patch) : (Taper.residual u)^2 ≤ 74160*mass u := by
  let y := Taper.residual u
  have h : 0 ≤ (412*u.a-3*y)^2+(412*u.b+7*y)^2+(412*u.c-15*y)^2+(412*u.d+7*y)^2+
      (412*u.e-4*y)^2+(412*u.f-4*y)^2+(412*u.g-4*y)^2+(412*u.h-4*y)^2+
      (412*u.o-4*y)^2 := by positivity
  have he := control u
  unfold coefficients at he
  unfold y Taper.residual at h
  unfold Taper.residual
  linarith only [he,h]

theorem product (n : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range n, (f i*g j)^2) = sqTotal n f * sqTotal n g := by
  simp_rw [mul_pow]
  unfold sqTotal
  simp_rw [← mul_sum]
  rw [← sum_mul]

def terms (U : Grid) (n : ℕ) (f g : ℕ → ℝ) (z : Patch → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, f i*g j*z (cell U i j)

theorem weighted (U : Grid) (n : ℕ) (f g : ℕ → ℝ) (z : Patch → ℝ)
    {b : ℝ} (h : ∀ u, z u ^ 2 ≤ b*mass u) :
    terms U n f g z ^2 ≤ sqTotal n f * sqTotal n g * (b*leftMass n n U) := by
  have hh := sum_mul_sq_le_sq_mul_sq ((range n) ×ˢ (range n))
    (fun t => f t.1*g t.2) (fun t => z (cell U t.1 t.2))
  simp only [sum_product] at hh
  rw [product] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [leftMass,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    exact sum_le_sum fun j _ => h _
  · unfold sqTotal
    positivity

theorem test_size (n : ℕ) : (sqTotal n (w n))^2 ≤ 180*rightMass n n (waveform n) := by
  rw [sq,← product,rightMass,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  let u := turn (cell (waveform n) i j)
  have h : u.d^2 ≤ coefficients u := by
    rw [coefficients]
    linarith only [sq_nonneg u.a,sq_nonneg u.b,sq_nonneg u.c,sq_nonneg u.e,sq_nonneg u.f,
      sq_nonneg u.g,sq_nonneg u.h,sq_nonneg u.o]
  exact h.trans (control u)

theorem combine (U : Grid) (n : ℕ) :
    720*mixed n n U (waveform n) =
      6*terms U n (w n) (curve n) Patch.b +
      6*terms U n (curve n) (w n) Patch.d +
        terms U n (step n) (step n) Taper.residual := by
  rw [telescoping]
  simp only [terms,remainder,sum_add_distrib,mul_sum]
  congr 1
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

theorem global_bound (U : Grid) {n : ℕ} (hn : 3 ≤ n) :
    (mixed n n U (waveform n))^2 ≤
      sqTotal n (w n)*sqTotal n (curve n)*leftMass n n U := by
  have left := weighted U n (w n) (curve n) Patch.b (fun u => (local_bounds u).1)
  have right := weighted U n (curve n) (w n) Patch.d (b := 180) (fun u => by
    have h := control u
    rw [coefficients] at h
    linarith only [h,sq_nonneg u.a,sq_nonneg u.b,sq_nonneg u.c,sq_nonneg u.e,
      sq_nonneg u.f,sq_nonneg u.g,sq_nonneg u.h,sq_nonneg u.o])
  have h3 := weighted U n (step n) (step n) Taper.residual residual_bound
  rw [← sq] at h3
  have third := h3.trans (mul_le_mul_of_nonneg_right (estimates hn).2.2
    (mul_nonneg (by norm_num) (left_nn _ _ _)))
  have ht (x y z : ℝ) : (6*x+6*y+z)^2 ≤ 3*(36*x^2+36*y^2+z^2) := by
    linarith only [sq_nonneg (6*x-6*y),sq_nonneg (6*y-z),sq_nonneg (6*x-z)]
  have he := ht (terms U n (w n) (curve n) Patch.b)
    (terms U n (curve n) (w n) Patch.d) (terms U n (step n) (step n) Taper.residual)
  rw [← combine] at he
  have hh : 0 ≤ sqTotal n (w n)*sqTotal n (curve n)*leftMass n n U :=
    mul_nonneg (mul_nonneg (estimates hn).1.le (sum_nonneg fun _ _ => sq_nonneg _))
      (left_nn _ _ _)
  linarith only [left,right,third,he,hh]

theorem quadratic_decay {n : ℕ} (hn : 3 ≤ n) :
    ∃ Q : Grid, clamped n Q ∧ 0 < rightMass n n Q ∧
      ∀ U : Grid, (n:ℝ)^4 * (mixed n n U Q)^2 ≤
        288000 * leftMass n n U * rightMass n n Q := by
  have h := estimates hn
  have hv := test_size n
  refine ⟨waveform n,compatible n,?_,?_⟩
  · linarith only [sq_pos_of_pos h.1,hv]
  intro U
  have hl := left_nn n n U
  have h1 := mul_le_mul_of_nonneg_left (global_bound U hn) (by positivity : 0 ≤ (n:ℝ)^4)
  have h2 := mul_le_mul_of_nonneg_right h.2.1 (mul_nonneg h.1.le hl)
  have h3 := mul_le_mul_of_nonneg_right hv hl
  linarith only [h1,h2,h3]

end DDM.MixedBound
```

</details>

### Anchored graph

An exact local sum of squares and a discrete Poincaré bound give the matching lower order for every trial with zero ends.

<p id="chapter-route-68" align="center"><a href="../../Visualization/routes/chapter-route-68.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-68-mobile.svg"><img src="../../Visualization/routes/chapter-route-68.svg" width="1080" alt="The contribution of an anchored column"></picture></a></p><p><strong>Fig. A26.</strong> The contribution of an anchored column.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    local_bound --> local_identity
    column_bound --> local_bound
    column_bound --> vertical
    column_bound --> diff_bound
    assembled --> column_bound
    same_test --> assembled
    lower --> same_test
    optimal_order --> lower
```</pre></details>

<details>
<summary>Lean 4 · Anchored</summary>

```lean4 Anchored
module
public import MixedBound

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.CrossedTrace DDM.TraceBlend
namespace DDM.Anchored

def squares (u : Patch) :=
    (1/60960)*(508*u.a-119*u.b+42*u.c+u.d+240*u.e-236*u.f-236*u.g+240*u.h-320*u.o)^2 +
    (1/15054132960)*(246951*u.b-55454*u.c+20439*u.d+150480*u.e+93836*u.f-150004*u.g-93360*u.h-198608*u.o)^2 +
    (1/219552060665610)*(29635037*u.c-6794109*u.d-11688489*u.e+18582493*u.f+11928013*u.g-18342969*u.h-23542786*u.o)^2 +
    (1/267450876989142960)*(902482008*u.d-761604977*u.e-458895157*u.f+763590603*u.g+460880783*u.h-914825570*u.o)^2 +
    (1/963241253854358990160)*(106732460627*u.e+31950980015*u.f+59305276879*u.g+39025319315*u.h+113592226694*u.o)^2 +
    (2/15568791113414205107252955)*(9724496197911*u.f+1885003109150*u.g+3116498721957*u.h+7888215874387*u.o)^2 +
    (2/82155983884334387616818199465)*(563223583085521*u.g+28359959906265*u.h+362426981839139*u.o)^2 +
    (37604/546626787191764760864487595)*(388212996478*u.h+180753590467*u.o)^2 +
    (2331750412/194106498239)*(u.o)^2

theorem local_identity (u : Patch) :
    240*cross u u + u.a^2 - 3*mass u - (u.d-u.a)^2 = squares u := by
  have h := cross_identity u
  have g : 3*(240*cross u u + u.a^2 - 3*mass u - (u.d-u.a)^2) =
      3*squares u := by
    rw [mul_sub,mul_sub,mul_add,← mul_assoc,show (3:ℝ)*240=720 by norm_num,h]
    simp only [coords,first,squares,mass,CrossedCell.inner,lower,upper,pair]
    ring
  linarith only [g]

theorem local_bound (u : Patch) :
    3*mass u + (u.d-u.a)^2 ≤ 240*cross u u + u.a^2 := by
  have h : 0 ≤ squares u := by unfold squares; positivity
  linarith only [h,local_identity u]

theorem vertical (x : ℕ → ℝ) (hx : x 0 = 0) (n : ℕ) :
    (∑ j ∈ range n, (x j)^2) ≤ (n:ℝ)^2*∑ j ∈ range n, (x (j+1)-x j)^2 := by
  let D := ∑ j ∈ range n, (x (j+1)-x j)^2
  have h (j : ℕ) (hj : j ∈ range n) : (x j)^2 ≤ (n:ℝ)*D := by
    have hs := DDM.SideEstimate.sum_square j (fun i => x (i+1)-x i)
    rw [sum_range_sub,hx,sub_zero] at hs
    have hle := (mem_range.mp hj).le
    apply hs.trans
    apply mul_le_mul _ _ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
    · exact_mod_cast hle
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun _ _ _ => sq_nonneg _)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,← sq]

theorem diff_bound (u : Patch) : (u.d-u.a)^2 ≤ 240*cross u u := by
  have k (x p y q z a b e o : ℝ) : (x+y+(a-b))^2 ≤ first x p y q z a b e o := by
    unfold first
    linarith only [sq_nonneg (x+2*p),sq_nonneg (y+2*q),sq_nonneg (x-y),
      sq_nonneg (x-(a-b)),sq_nonneg (y-(a-b)),sq_nonneg z,sq_nonneg (a+b-4*o),
      sq_nonneg (a-b),sq_nonneg (e+2*o)]
  have hl : (u.a-u.c+(u.b-u.d)+(u.a+u.c-(u.b+u.d)))^2 ≤ coords u first :=
    k _ _ _ _ _ _ _ _ _
  rw [← cross_identity] at hl
  linarith only [hl,sq_nonneg (u.d-u.a)]

theorem column_bound (Q : Grid) {n : ℕ} (hn : 1 ≤ n) (h : clamped n Q) (i : ℕ) :
    (∑ j ∈ range n, mass (cell Q i j)) ≤
      80*(n:ℝ)^2*(∑ j ∈ range n, cross (cell Q i j) (cell Q i j)) := by
  let q := Q.vertex i
  let d (j : ℕ) := (q (j+1)-q j)^2
  let e (j : ℕ) := mass (cell Q i j)
  let z (j : ℕ) := cross (cell Q i j) (cell Q i j)
  have h0 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 0 ≤ (n:ℝ)^2-1 := by nlinarith only [h0]
  have hp := vertical q (h i).1 n
  have key (j : ℕ) (_hj : j ∈ range n) :
      3*e j + d j ≤ 240*z j + (q j)^2 := local_bound (cell Q i j)
  have inc (j : ℕ) (_hj : j ∈ range n) : d j ≤ 240*z j := by
    exact diff_bound (cell Q i j)
  have ha := sum_le_sum key
  have hb := sum_le_sum inc
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at ha
  rw [← mul_sum] at hb
  change (∑ j ∈ range n, (q j)^2) ≤ (n:ℝ)^2*(∑ j ∈ range n, d j) at hp
  change (∑ j ∈ range n, e j) ≤ 80*(n:ℝ)^2*(∑ j ∈ range n, z j)
  linarith only [ha,hp,mul_le_mul_of_nonneg_left hb h1]

theorem assembled (Q : Grid) {n : ℕ} (hn : 1 ≤ n) (h : clamped n Q) (l : ℕ) :
    leftMass l n Q ≤ 80*(n:ℝ)^2*mixed l n Q Q := by
  unfold leftMass mixed
  rw [mul_sum]
  exact sum_le_sum fun i _ => column_bound Q hn h i

theorem same_test (Q : Grid) {n : ℕ} (hn : 1 ≤ n) (h : clamped n Q) (l : ℕ) :
    leftMass l n Q * rightMass l n Q ≤
      (160*(n:ℝ)^2)^2*(mixed l n Q Q)^2 := by
  have ha := assembled Q hn h l
  have hl := left_nn l n Q
  have hs := pow_le_pow_left₀ hl ha 2
  linarith only [hs,mul_le_mul_of_nonneg_left (comparison l n Q) hl]

theorem lower (l : ℕ) {n : ℕ} (hn : 1 ≤ n) : Stable l n (1/(160*(n:ℝ)^2)) := by
  intro Q h hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < leftMass l n Q := by linarith only [hr,comparison l n Q]
  refine ⟨Q,hl,?_⟩
  rw [div_pow,one_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity),mul_comm ((mixed l n Q Q)^2)]
  exact same_test Q hn h l

theorem optimal_order {n : ℕ} (hn : 3 ≤ n) :
    Stable n n (1/(160*(n:ℝ)^2)) ∧
    ∀ b : ℝ, Stable n n b → (n:ℝ)^4*b^2 ≤ 288000 := by
  refine ⟨lower n (by omega),?_⟩
  intro b hb
  obtain ⟨Q,ht,hq,h⟩ := DDM.MixedBound.quadratic_decay hn
  obtain ⟨U,hu,hh⟩ := hb Q ht hq
  have H := (mul_le_mul_of_nonneg_left hh (pow_nonneg (Nat.cast_nonneg n) 4)).trans (h U)
  apply le_of_mul_le_mul_right _ (mul_pos hu hq)
  linarith only [H]

end DDM.Anchored
```

</details>

### BlendRate graph

A mesh-dependent blend retains the sum of the two scales up to constants. Uniform stability forces a positive nodal share on sufficiently fine squares.

<p id="chapter-route-69" align="center"><a href="../../Visualization/routes/chapter-route-69.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-69-mobile.svg"><img src="../../Visualization/routes/chapter-route-69.svg" width="1080" alt="The two terms in the transfer rate"></picture></a></p><p><strong>Fig. A27.</strong> The two terms in the transfer rate.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    global_quadratic --> local_quadratic
    transfer_upper --> global_quadratic
    upper_rate --> transfer_upper
    necessary_share --> upper_rate
```</pre></details>

<details>
<summary>Lean 4 · BlendRate</summary>

```lean4 BlendRate
module
public import Anchored

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.CrossedTrace DDM.TraceBlend
namespace DDM.BlendRate

def aligned (l n : ℕ) (U Q : Grid) :=
  ∑ i ∈ range l, ∑ j ∈ range n, CrossedCell.inner (cell U i j) (cell Q i j)

def shifted (u v : Patch) (s : ℝ) : Patch :=
  ⟨u.a-s*v.a,u.b-s*v.b,u.c-s*v.c,u.d-s*v.d,u.e-s*v.e,
    u.f-s*v.f,u.g-s*v.g,u.h-s*v.h,u.o-s*v.o⟩

theorem local_quadratic (u v : Patch) (s : ℝ) :
    0 ≤ mass u - 2*s*CrossedCell.inner u v + s^2*(4*mass (turn v)) := by
  have h : mass (shifted u v s) =
      mass u - 2*s*CrossedCell.inner u v + s^2*mass v := by
    simp only [mass,CrossedCell.inner,CrossedCell.lower,upper,pair,shifted]
    ring
  have hm : mass v ≤ 4*mass (turn v) := by
    have g : mass (turn (turn v)) = mass v := by
      simp only [mass,CrossedCell.inner,CrossedCell.lower,upper,turn]
      rw [add_comm]
    exact g.ge.trans (direct (turn v))
  exact (mass_nonneg (shifted u v s)).trans (h.le.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg _))))

theorem global_quadratic (l n : ℕ) (U Q : Grid) (s : ℝ) :
    0 ≤ leftMass l n U - 2*s*aligned l n U Q + s^2*(4*rightMass l n Q) := by
  unfold leftMass aligned rightMass
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    local_quadratic (cell U i j) (cell Q i j) s

theorem transfer_upper (l n : ℕ) (U Q : Grid) (hr : 0 < rightMass l n Q) :
    (aligned l n U Q)^2 ≤ 4*leftMass l n U*rightMass l n Q := by
  have h := global_quadratic l n U Q (aligned l n U Q/(4*rightMass l n Q))
  field_simp at h
  linarith only [h]

def Admits (n : ℕ) (t b : ℝ) :=
  ∀ Q, clamped n Q → 0 < rightMass n n Q →
    ∃ U, clamped n U ∧ 0 < leftMass n n U ∧
      b^2*leftMass n n U*rightMass n n Q ≤ (blend t n n U Q)^2

theorem lower_rate {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ 1) :
    Admits n t (t/2 + (1-t)/(160*(n:ℝ)^2)) := by
  intro Q h hr
  have hk : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < leftMass n n Q := by linarith only [hr,comparison n n Q]
  refine ⟨Q,h,hl,?_⟩
  let b := t/2+(1-t)/(160*(n:ℝ)^2)
  have hn0 := sub_nonneg.mpr ht
  have hb : 0 ≤ b := by unfold b; positivity
  have hz : (1-t)*leftMass n n Q/(80*(n:ℝ)^2) ≤ (1-t)*mixed n n Q Q := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Anchored.assembled Q hn h n) hn0).trans_eq (by ring)
  have hs : 2*b*leftMass n n Q ≤ blend t n n Q Q := by
    change _ ≤ (1-t)*mixed n n Q Q + t*leftMass n n Q
    refine le_trans (le_of_eq ?_) (add_le_add hz le_rfl)
    unfold b
    field_simp
    ring
  calc
    _ ≤ b^2*leftMass n n Q*(4*leftMass n n Q) :=
      mul_le_mul_of_nonneg_left (comparison _ _ _) (by positivity)
    _ = (2*b*leftMass n n Q)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hs 2

theorem upper_rate {n : ℕ} (hn : 3 ≤ n) {t b : ℝ} (h : Admits n t b) :
    (n:ℝ)^4*b^2 ≤ 576000*(1-t)^2 + 8*(n:ℝ)^4*t^2 := by
  obtain ⟨Q,hq,hr,hv⟩ := DDM.MixedBound.quadratic_decay hn
  obtain ⟨U,_,hu,hd⟩ := h Q hq hr
  have hsum : (blend t n n U Q)^2 ≤
      2*(1-t)^2*(mixed n n U Q)^2+2*t^2*(aligned n n U Q)^2 := by
    change ((1-t)*mixed n n U Q + t*aligned n n U Q)^2 ≤ _
    linarith only [sq_nonneg ((1-t)*mixed n n U Q - t*aligned n n U Q)]
  apply le_of_mul_le_mul_right _ (mul_pos hu hr)
  have h1 := mul_le_mul_of_nonneg_left (hd.trans hsum) (pow_nonneg (Nat.cast_nonneg n) 4)
  have h2 := mul_le_mul_of_nonneg_left (hv U) (sq_nonneg (1-t))
  have h3 := mul_le_mul_of_nonneg_left (transfer_upper n n U Q hr)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (sq_nonneg t))
  linarith only [h1,h2,h3]

theorem necessary_share {n : ℕ} (hn : 3 ≤ n) {t b : ℝ} (hp : 0 ≤ t) (ht : t ≤ 1)
    (h : Admits n t b) (hsize : 1152000 ≤ (n:ℝ)^4*b^2) : b/4 ≤ t := by
  by_contra! he
  have hlt : 16*t^2 < b^2 := by nlinarith only [hp,he]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw : (1-t)^2 ≤ 1 := by nlinarith only [hp,ht]
  linarith only [upper_rate hn h,hsize,hw,mul_lt_mul_of_pos_left hlt (pow_pos hn' 4)]

end DDM.BlendRate
```

</details>

### Alternating graph

A uniform inf-sup bound holds when no two consecutive cells along a column both reverse the diagonal.

<p id="chapter-route-70" align="center"><a href="../../Visualization/routes/chapter-route-70.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-70-mobile.svg"><img src="../../Visualization/routes/chapter-route-70.svg" width="1080" alt="A mesh with alternating cells"></picture></a></p><p><strong>Fig. A28.</strong> A mesh with alternating cells.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    cell_step --> credit_nn
    cell_step --> corner
    column --> credit_nn
    column --> cell_step
    uniform --> column
    uniform --> comparison
```</pre></details>

<details>
<summary>Lean 4 · Alternating</summary>

```lean4 Alternating
module
public import Anchored

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.CrossedTrace
namespace DDM.Alternating

abbrev Pattern := ℕ → ℕ → Bool

def isolated (F : Pattern) : Prop :=
  ∀ i j, F i j = true → F i (j+1) = false

def source (F : Pattern) (Q : Grid) (i j : ℕ) :=
  if F i j then mass (turn (cell Q i j)) else mass (cell Q i j)

def interaction (F : Pattern) (U Q : Grid) (i j : ℕ) :=
  if F i j then cross (cell U i j) (cell Q i j)
  else CrossedCell.inner (cell U i j) (cell Q i j)

def credit (F : Pattern) (Q : Grid) (i j : ℕ) :=
  if F i j then (Q.vertex i j)^2/3 else 0

theorem credit_nn (F : Pattern) (Q : Grid) (i j : ℕ) : 0 ≤ credit F Q i j := by
  unfold credit
  split <;> positivity

theorem corner (u : Patch) : u.d^2 ≤ 180*mass u := by
  have h := DDM.SideEstimate.triangle_bound (upper u)
  have hm : mass u = (normSq (lower u)+normSq (upper u))/2 := rfl
  have he : 2*(u.c^2+u.d^2+u.a^2)+8*(u.g^2+u.h^2+u.o^2) ≤ 180*normSq (upper u) := h
  linarith only [hm,he,positive (lower u),sq_nonneg u.c,sq_nonneg u.a,
    sq_nonneg u.g,sq_nonneg u.h,sq_nonneg u.o]

theorem cell_step {F : Pattern} (hf : isolated F) (Q : Grid) (i j : ℕ) :
    mass (cell Q i j) + (credit F Q i (j+1)-credit F Q i j) ≤
      80*interaction F Q Q i j := by
  cases hj : F i j with
  | false =>
    have hs : (Q.vertex i (j+1))^2 ≤ 180*mass (cell Q i j) := corner (cell Q i j)
    have hz : credit F Q i (j+1) ≤ 60*mass (cell Q i j) := by
      unfold credit
      split
      · linarith only [hs]
      · exact mul_nonneg (by norm_num) (mass_nonneg _)
    have h : interaction F Q Q i j = mass (cell Q i j) := by simp [interaction,hj,mass]
    rw [h]
    linarith only [hz,credit_nn F Q i j,mass_nonneg (cell Q i j)]
  | true =>
    have ha : 3*mass (cell Q i j)+(Q.vertex i (j+1)-Q.vertex i j)^2 ≤
        240*cross (cell Q i j) (cell Q i j)+(Q.vertex i j)^2 :=
      DDM.Anchored.local_bound _
    simp only [credit,interaction,hj,hf i j hj,ite_true,Bool.false_eq_true,ite_false]
    linarith only [ha,sq_nonneg (Q.vertex i (j+1)-Q.vertex i j)]

theorem column {F : Pattern} (hf : isolated F) {Q : Grid} {n : ℕ} (hq : clamped n Q)
    (i : ℕ) : (∑ j ∈ range n, mass (cell Q i j)) ≤
      80 * ∑ j ∈ range n, interaction F Q Q i j := by
  have h := sum_le_sum (s := range n) fun j _ => cell_step hf Q i j
  have hz : credit F Q i 0 = 0 := by simp [credit,(hq i).1]
  rw [sum_add_distrib,sum_range_sub,hz,sub_zero,← mul_sum] at h
  exact (le_add_of_nonneg_right (credit_nn F Q i n)).trans h

def mixedGrid (F : Pattern) (l n : ℕ) (U Q : Grid) :=
  ∑ i ∈ range l, ∑ j ∈ range n, interaction F U Q i j

def total (F : Pattern) (l n : ℕ) (Q : Grid) :=
  ∑ i ∈ range l, ∑ j ∈ range n, source F Q i j

theorem comparison (F : Pattern) (l n : ℕ) (Q : Grid) :
    total F l n Q ≤ 4*leftMass l n Q := by
  unfold total leftMass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold source
  split
  · exact DDM.TraceBlend.direct _
  · linarith only [mass_nonneg (cell Q i j)]

theorem uniform {F : Pattern} (hf : isolated F) (l n : ℕ)
    (Q : Grid) (hq : clamped n Q) (hp : 0 < total F l n Q) :
    ∃ U, clamped n U ∧ 0 < leftMass l n U ∧
      (1/160:ℝ)^2*leftMass l n U*total F l n Q ≤ (mixedGrid F l n U Q)^2 := by
  have hc := comparison F l n Q
  have hl : 0 < leftMass l n Q := by linarith only [hp,hc]
  have he : leftMass l n Q ≤ 80*mixedGrid F l n Q Q := by
    unfold leftMass mixedGrid
    rw [mul_sum]
    exact sum_le_sum fun i _ => column hf hq i
  refine ⟨Q,hq,hl,?_⟩
  linarith only [pow_le_pow_left₀ hl.le he 2,mul_le_mul_of_nonneg_left hc hl.le]

end DDM.Alternating
```

</details>

## Runnable Python sources

<details>
<summary>mesh.py</summary>

```python mesh.py
"""A three-body antiplane P1 problem with work-conserving transfer."""
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu, spsolve
from scipy.linalg import solve_triangular
from numpy.linalg import norm

if not __debug__:
    raise RuntimeError("Checks require Python assertions")

def samples(n, y):
    # Uniform continuous P1 trace with zero endpoints.
    return np.maximum(0.,1.-np.abs(np.array(y)[:,None]*n-np.arange(1,n)))

def projection(n,m):
    # Master n intervals to m local intervals. Integrate on the union mesh.
    p=sorted(set(Fraction(k,j) for j in (n,m) for k in range(j+1)))
    x,w=[],[]
    for a,b in zip(p,p[1:]):
        for s,t in ((a,1),((a+b)/2,4),(b,1)):
            x.append(float(s))
            w.append(float((b-a)*t/6))
    F,H=samples(m,x),samples(n,x)
    W=np.array(w)[:,None]
    M=F.T@(W*F)
    C=F.T@(W*H)
    P=np.linalg.solve(M,C)
    assert norm(M@P-C)<1e-12
    assert np.linalg.eigvalsh(H.T@(W*H)-P.T@M@P).min()>-1e-12
    if m==n:
        assert norm(P-np.eye(n-1))<1e-11
    return P

def unit_mesh(n):
    # Rows ordered left to right, then bottom to top. The two triangle
    # gradients in each cell carry the square root of the physical area.
    axis=np.arange(n+1)/n
    x,y=np.meshgrid(axis,axis)
    points=np.stack([x.ravel(),y.ravel()],axis=1)
    ids=np.arange((n+1)**2).reshape(n+1,n+1)
    p=ids[:-1,:-1].ravel()
    a,b,c,d=p,p+1,p+n+1,p+n+2
    edges=np.stack([a,b,b,d,c,d,a,c],axis=1).reshape(-1,2)
    rows=sp.coo_matrix((np.tile([-1.,1.],len(edges))/np.sqrt(2),
                        (np.repeat(np.arange(len(edges)),2),edges.ravel())),
                       shape=(len(edges),len(points))).tocsr()
    assert norm(rows@points-np.tile(np.eye(2)/(n*np.sqrt(2)),(2*n*n,1)))<1e-11
    return points,ids,rows

def stress(k):
    # k has one column per load. Material is homogeneous of degree one.
    h=np.maximum(.8*k[0::2]+.6*k[1::2],0.)
    s=k.copy()
    s[0::2]+=1.6*h
    s[1::2]+=1.2*h
    return s

def derivative(k):
    on=(.8*k[0::2]+.6*k[1::2])>0
    c=sp.diags(on.astype(float),format="csr")
    return sp.eye(k.shape[0],format="csr")+sp.kron(c,[[1.28,.96],[.96,.72]],format="csr")

class Piece:
    def __init__(self,n,i,offset):
        self.n=n
        self.i=i
        m=self.m=n+offset
        self.points,self.ids,D=unit_mesh(m)
        self.interior=self.ids[1:-1,1:-1].ravel()
        self.G=G=D[:,self.interior].tocsr()
        self.d=len(self.interior)
        P=projection(n,m)
        E=np.zeros((len(self.points),2*(n-1)))
        if i:
            E[self.ids[1:-1,0],(i-1)*(n-1):i*(n-1)]=P
        if i<2:
            E[self.ids[1:-1,-1],i*(n-1):(i+1)*(n-1)]=P
        self.E=E
        self.T=T=D@sp.csr_matrix(E)
        self.lu=splu((G.T@G).tocsc())
        self.A=A=-self.lu.solve((G.T@T).toarray())
        self.B=B=G@A+T.toarray()
        assert norm(G.T@B)<1e-10
        self.K=B.T@B

    def equilibrium(self,x,tol=2.e-12):
        assert x.ndim==1
        if self.i!=1:
            return self.A@x,self.B@x
        u=self.A@x
        bx=self.T@x
        for _ in range(16):
            k=self.G@u+bx
            p=stress(k)
            g=self.G.T@p
            if norm(g)<=tol*(1+norm(p)):
                return u,p
            u-=spsolve((self.G.T@derivative(k)@self.G).tocsc(),g)
        raise ArithmeticError("local equilibrium failed")

    def corrected(self,x,u):
        # Project the stress of the compatible P1 field onto ker G^T.
        h=stress(self.G@u+self.T@x)
        fix=self.G@self.lu.solve(self.G.T@h)
        p=h-fix
        assert norm(self.G.T@p)<1e-10*(1+norm(h))
        return p,norm(fix)

    def dataset(self,X,tol=3e-11):
        assert self.i==1 and X.ndim==2
        U=self.A@X
        bx=self.T@X
        for _ in range(60):
            h=stress(self.G@U+bx)
            g=self.G.T@h
            if norm(g,axis=0).max()<=tol:
                return U
            U-=.5*self.lu.solve(g)
        raise ArithmeticError("offline solve failed")

    def nodal(self,x,u):
        v=self.E@x
        v[self.interior]=u
        return v.reshape(self.ids.shape)

class Testbed:
    def __init__(self,n):
        self.n=n
        self.parts=[Piece(n,i,off) for i,off in enumerate((1,0,3))]
        self.middle=self.parts[1]
        self.g=2*(n-1)
        self.K=sum(a.K for a in self.parts)
        self.L=np.linalg.cholesky(self.K)
        self.R=solve_triangular(self.L.T,np.eye(self.g),lower=False)
        assert norm(self.R.T@self.K@self.R-np.eye(self.g))<2e-10
        assert norm(sum((a.B@self.R).T@(a.B@self.R) for a in self.parts)-np.eye(self.g))<2e-10

    def load(self,phase=0.):
        # P1 right hand side of two smooth interface tractions via Gauss rules.
        q,w=np.polynomial.legendre.leggauss(6)
        y=((np.arange(self.n)[:,None]+(q+1)/2)/self.n).ravel()
        weights=np.tile(w/(2*self.n),self.n)
        H=samples(self.n,y)
        t=np.pi*y
        a=np.sin(t)+.55*np.sin(2*t)+.32*np.sin(4*t)
        b=-.65*np.sin(t)+.45*np.sin(3*t)
        s,c=np.sin(phase),np.cos(phase)
        return np.concatenate([H.T@(weights*(c*a+s*b)),H.T@(weights*(c*b-s*a))])

    def monolithic(self,f):
        # Assemble all degrees of freedom before imposing equilibrium.
        G=sp.block_diag([a.G for a in self.parts],format="csr")
        T=sp.vstack([a.T for a in self.parts],format="csr")
        D=sp.hstack([T,G],format="csr")
        b=np.r_[f,np.zeros(G.shape[1])]
        Y=np.zeros_like(b)
        lengths=[a.G.shape[0] for a in self.parts]
        j=slice(lengths[0],lengths[0]+lengths[1])
        for _ in range(20):
            k=D@Y
            p=k.copy()
            p[j]=stress(k[j])
            res=D.T@p-b
            if norm(res)<=2e-11*(1+norm(b)):
                break
            M=sp.block_diag([sp.eye(lengths[0]),derivative(k[j]),sp.eye(lengths[2])],
                            format="csr")
            Y-=spsolve((D.T@M@D).tocsc(),res)
        else:
            raise ArithmeticError("global equilibrium failed")
        x=Y[:self.g]
        fields=np.split(Y[self.g:],np.cumsum([a.d for a in self.parts])[:-1])
        for a,u in zip(self.parts,fields):
            assert norm(a.equilibrium(x)[0]-u)<1e-9*(1+norm(u))
        return x,fields

def trace_samples(n,X,width=16):
    y=np.arange(1,width)/width
    P=samples(n,y)
    return np.vstack([P@v for v in np.split(X,2)])

def linear_extension(n,X):
    a,b=np.split(X,2)
    t=np.arange(1,n)[None,:,None]/n
    return ((1-t)*a[:,None,:]+t*b[:,None,:]).reshape((n-1)**2,-1)
```

</details>

<details>
<summary>learn.py</summary>

```python learn.py
"""Reproducible FEM-supervised branch/trunk operator for signed boundary traces."""
import os
os.environ.update(OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1")
from pathlib import Path
import argparse,json,hashlib,time
import torch
from torch import nn
from mesh import Piece,linear_extension,trace_samples,np,norm

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)

def random_traces(n,batch,rng,exponent=2.0,band=7):
    k=np.arange(1,min(band+1,n))
    y=np.arange(1,n)[:,None]/n
    L=np.sin(np.pi*y*k)
    return np.vstack([L@(rng.normal(size=(len(k),batch))/k[:,None]**exponent)
                      for _ in range(2)])

def features(a):
    x,y=a.points[a.interior].T
    F=np.stack([2*x-1,2*y-1]+[g(np.pi*k*v) for v in (x,y)
                 for k in (1,2,3,4,5,6,7) for g in (np.sin,np.cos)],axis=1)
    gate=4*x*(1-x)*np.sin(np.pi*y)
    return tensor(F),tensor(gate[:,None])

def tensor(a):
    return torch.as_tensor(a,dtype=torch.float32).contiguous()

def inputs(n,X):
    S=trace_samples(n,X)
    scale=np.maximum(np.sqrt((S**2).mean(axis=0)),1.e-12)
    return tensor((S/scale).T),scale

class Operator(nn.Module):
    def __init__(self,lift="linear"):
        super().__init__()
        assert lift in ("linear","harmonic")
        self.lift=lift
        self.linear=nn.Linear(30,64,bias=False)
        self.branch=nn.Sequential(nn.Linear(30,96),nn.Tanh(),nn.Linear(96,96),
                                  nn.Tanh(),nn.Linear(96,64))
        self.trunk=nn.Sequential(nn.Linear(30,128),nn.Tanh(),nn.Linear(128,128),
                                 nn.Tanh(),nn.Linear(128,64))
    def forward(self,s,F,q):
        return (self.linear(s)+self.branch(s))@(self.trunk(F)*q).T/8
    def base(self,a,X):
        return a.A@X if self.lift=="harmonic" else linear_extension(a.n,X)
    @torch.no_grad()
    def predict(self,a,X):
        y,c=inputs(a.n,X)
        return self.base(a,X)+self(y,*features(a)).numpy().T*c

def checkpoint(seed,lift="linear"):
    return Path(("trained-" if lift=="linear" else "harmonic-")+str(seed)+".npz")

def load(seed,lift="linear"):
    m=Operator(lift)
    with np.load(checkpoint(seed,lift),allow_pickle=False) as z:
        m.load_state_dict({k:torch.from_numpy(z[k]) for k in z.files})
    return m.eval()

def hash_model(model):
    return hashlib.sha256(b"".join(v.detach().numpy().tobytes()
                           for v in model.state_dict().values())).hexdigest()

def error(m,a,X):
    Y=a.dataset(X)
    k=a.G@Y+a.T@X
    diff=a.G@(m.predict(a,X)-Y)
    e=norm(diff,axis=0)/norm(k,axis=0)
    return dict(median=float(np.median(e)),p95=float(np.quantile(e,.95)),
                mean=float(e.mean()),worst=float(e.max()))

def train(seed,steps=12000,lift="linear"):
    torch.manual_seed(seed)
    rng=np.random.default_rng(seed)
    model=Operator(lift)
    data=[]
    t0=time.perf_counter()
    for n in (8,16):
        a=Piece(n,1,0)
        X=random_traces(n,2048,rng)
        # The labels are converged nonlinear P1 Dirichlet solutions.
        Y=np.hstack([a.dataset(x) for x in np.split(X,16,axis=1)])
        assert norm(Y[:,0]-a.equilibrium(X[:,0])[0])<1e-9
        s,c=inputs(n,X)
        H=(Y-model.base(a,X))/c
        GG=(a.G.T@a.G).toarray()
        scale=tensor((norm(a.G@Y+a.T@X,axis=0)/c)**2)
        data.append((s,features(a),tensor(H.T),tensor(GG),scale))
        print("Prepared",seed,n,Y.shape,round(time.perf_counter()-t0,2),flush=True)
    opt=torch.optim.AdamW(model.parameters(),lr=0.001,weight_decay=1e-5)
    sch=torch.optim.lr_scheduler.CosineAnnealingLR(opt,T_max=steps,eta_min=3e-6)
    history=[]
    for i in range(steps):
        s,coords,target,K,E=data[i%2]
        j=torch.randint(len(s),(128,))
        opt.zero_grad(set_to_none=True)
        d=model(s[j],*coords)-target[j]
        loss=(((d@K)*d).sum(dim=1)/E[j]).mean()
        loss.backward()
        opt.step()
        sch.step()
        if i in (0,1) or (i+1)%1000==0:
            history.append([i+1,float(loss.detach())])
            print(seed,i+1,history[-1][1],round(time.perf_counter()-t0,1),flush=True)
    np.savez(checkpoint(seed,lift),**{k:v.detach().numpy() for k,v in model.state_dict().items()})
    assert hash_model(load(seed,lift))==hash_model(model)
    print("Model",hash_model(model),flush=True)
    return dict(steps=steps,sha256=hash_model(model),history=history)

def evaluate(seed,lift="linear"):
    model=load(seed,lift)
    results={}
    for n in [4,8,12,16,24,32]:
        a=Piece(n,1,0)
        for label,p,b in [("smooth",2.,7),("rough",.65,19)]:
            X=random_traces(n,128,np.random.default_rng(780000+n),p,b)
            e=error(model,a,X)
            results[f"{n}-{label}"]=e
            print("held-out",seed,n,label,round(e["median"],6),round(e["p95"],6),flush=True)
    return results

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--seeds",type=int,nargs="+",default=[617,911,1217])
    args=p.parse_args()
    for seed in args.seeds:
        summary=train(seed)
        summary["heldout"]=evaluate(seed)
        Path(f"training-{seed}.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")
```

</details>

<details>
<summary>coupled.py</summary>

```python coupled.py
"""Closed-loop runs on the trained operator, with a full unreduced FE reference."""
import json
from pathlib import Path
from learn import load,hash_model,random_traces
from mesh import np,norm,stress,Testbed,trace_samples,linear_extension

def indicators(problem,f,x,q):
    a=problem.middle
    v=(problem.K-a.K)@x+a.T.T@q-f
    return v,norm(problem.R.T@v)

def errors(problem,x,z,u,u0):
    a=problem.middle
    e=x-z
    E=norm(problem.L.T@e)**2
    H=E+norm(a.G@(u-u0-a.A@e))**2
    # Reconstruct the full strain differences on all three meshes.
    manual=sum(norm(piece.B@e)**2 for piece in (problem.parts[0],problem.parts[2]))
    manual+=norm(a.G@(u-u0)+a.T@e)**2
    assert abs(H-manual)<1.e-10*(1+H)
    return E**.5,H**.5

def run(problem,model,f,reference,mode,keep=False):
    a=problem.middle
    z,fields=reference
    x=np.zeros_like(z)
    scale=norm(problem.R.T@f)
    eps=1.e-6*scale
    records=[]
    proposals=accepted=exact=0
    delta=1/8
    c=(1+2*delta)/(1-delta)
    assert c<2
    truth_hat=None
    if mode!="fe":
        uhat=model.predict(a,z[:,None])[:,0]
        qhat,ghat=a.corrected(z,uhat)
        truth_hat=[ghat/scale,indicators(problem,f,z,qhat)[1]/scale]
    for j in range(100):
        use=mode!="fe"
        attempted=None
        if use:
            proposals+=1
            u=model.predict(a,x[:,None])[:,0]
            q,gap=a.corrected(x,u)
            v,r=indicators(problem,f,x,q)
            attempted=[gap/scale,r/scale]
            if mode=="guard":
                use=bool(gap<=delta*r)
            elif mode=="raw":
                q=stress(a.G@u+a.T@x)
                v,r=indicators(problem,f,x,q)
            else:
                assert mode=="balanced"
        if use:
            accepted+=1
        else:
            u,q=a.equilibrium(x)
            exact+=1
            gap=0.
            v,r=indicators(problem,f,x,q)
        E,H=errors(problem,x,z,u,fields[1])
        bound=r/(2-(c if use else 1)) if mode in ("fe","guard") else None
        if mode!="raw":
            assert norm(a.G.T@q)<5.e-10*(1+norm(q))
            assert H<=r+gap+1.e-9
        if bound is not None:
            assert H<=bound+1.e-9 and r<=((c if use else 1)+2)*E+1.e-9
        indicator=r if bound is None else bound
        row=dict(j=j,use=use,E=E/scale,H=H/scale,residual=r/scale,gap=gap/scale,
                 bound=bound/scale if bound is not None else None,proposed=attempted)
        records.append(row)
        if indicator<=eps:
            break
        y=x-.5*problem.R@(problem.R.T@v)
        post=norm(problem.L.T@(y-z))
        if bound is not None:
            assert post<=(c if use else 1)*.5*E+1.e-9
        if not np.isfinite(post) or post>1e4*scale or j==99:
            break
        x=y
    stop=indicator<=eps
    if bound is not None:
        assert stop and H<=eps+1.e-9
    result=dict(updates=j,stopped=bool(stop),exact=exact,attempts=proposals,accepted=accepted,
                last=records[-1],trueTraceDefect=truth_hat)
    if keep:
        result.update(history=records,x=x.tolist(),u=u.tolist())
    return result

def blind(problem,model):
    a=problem.middle
    n=problem.n
    assert n%32==0
    # A master mode alternating between the 15 fixed interior sensors.
    x=np.zeros(problem.g)
    vals=np.zeros(n+1)
    vals[1::2]=np.resize([1.,-1.],len(vals[1::2]))
    if n==32:
        x[:n-1]=vals[1:-1]
    else:
        x[:n-1]=np.interp(np.arange(1,n)/n,np.arange(33)/32,
                           np.sin(np.arange(33)*np.pi/2).round())
    X=np.column_stack((x,-x))
    assert not np.any(trace_samples(n,X))
    H=model.predict(a,X)
    lift=linear_extension(n,X)
    Y=np.column_stack([a.equilibrium(v)[0] for v in X.T])
    k=a.G@Y+a.T@X
    diff=a.G@(Y-H)
    Z=a.G@(Y-lift)
    assert norm(a.G@(H-lift)@np.array([1.,-1.]))<1.e-8
    floor=norm(Z[:,0]-Z[:,1])/2
    assert floor<=max(norm(diff[:,j]) for j in range(2))+1.e-9
    return dict(floor=floor,error=norm(diff,axis=0).tolist(),truth=norm(k,axis=0).tolist(),
                relative=(norm(diff,axis=0)/norm(k,axis=0)).tolist())

def case_load(problem,i):
    if i==0:
        return problem.load()
    if i==1:
        return -problem.load()
    if i==2:
        return problem.load(.91)
    x=random_traces(problem.n,1,np.random.default_rng(12391),.65,19)[:,0]
    return problem.K@x

def complete():
    seeds=[617,911,1217]
    models={k:load(k) for k in seeds}
    for seed in seeds:
        info=json.loads(Path(f"training-{seed}.json").read_bytes())
        assert hash_model(models[seed])==info["sha256"]
    data={}
    for n in [4,8,12,16,24,32,48,64]:
        p=Testbed(n)
        k=np.linalg.eigvalsh(p.K)
        item=dict(eig=[k[0],k[-1]],condition=k[-1]/k[0],
                  slow=(k[-1]-k[0])/(k[-1]+k[0]),cases=[])
        if n in (32,64):
            item["blind"]=blind(p,models[617])
        for i in range(4):
            f=case_load(p,i)
            truth=p.monolithic(f)
            case=dict(fe=run(p,None,f,truth,"fe"))
            for seed in seeds:
                keep=n==32 and i==0 and seed==617
                d={mode:run(p,models[seed],f,truth,mode,keep)
                   for mode in ("guard","balanced","raw")}
                case[str(seed)]=d
            if n==32 and i==0:
                x,Y=truth
                item["picture"]=dict(z=x.tolist(),u=Y[1].tolist())
            item["cases"].append(case)
        data[str(n)]=item
        print(n,round(item["condition"],2),[(c["fe"]["updates"],c["617"]["guard"]["updates"],
              c["617"]["guard"]["accepted"],round(c["617"]["balanced"]["last"]["H"],5))
             for c in item["cases"]],flush=True)
        Path("coupling.json").write_text(json.dumps(data,allow_nan=False)+"\n",encoding="utf8")
if __name__=="__main__":
    complete()
```

</details>

<details>
<summary>repair.py</summary>

```python repair.py
"""Inspect and repair learned states using only a fixed reference factorization."""
import json
from pathlib import Path
from coupled import load,case_load,errors,indicators,Testbed,norm,stress,np

def repair(p,f,truth,model,policy,eta=1/8,tolerance=1e-6):
    a=p.middle
    z,fields=truth
    x=np.zeros(p.g)
    scale=norm(p.R.T@f)
    eps=tolerance*scale
    c=(1+2*eta)/(1-eta)
    assert 1<=c<2
    old=x.copy()
    U=np.zeros(a.d)
    oldout=U.copy()
    rows=[]
    for j in range(100):
        if model is not None:
            out=model.predict(a,x[:,None])[:,0]
            if policy=="increment":
                u=U+(out-oldout)
            else:
                assert policy=="learned"
                u=out.copy()
            oldout=out
        elif policy=="harmonic":
            u=a.A@x
        elif policy=="transport":
            u=U+a.A@(x-old)
        elif policy=="reuse":
            u=U.copy()
        else:
            raise ValueError(policy)
        for k in range(100):
            h=stress(a.G@u+a.T@x)
            w=a.lu.solve(a.G.T@h)
            t=a.G@w
            q=h-t
            g=norm(t)
            assert norm(a.G.T@q)<2e-10
            v,r=indicators(p,f,x,q)
            E,H=errors(p,x,z,u,fields[1])
            assert E<=H+1e-10 and H<=r+g+1e-9
            if k==0:
                first=[r/scale,g/scale,H/scale]
            else:
                assert g<=last*.5+2e-10
            stop=r+g<=eps
            if stop or g<=eta*r:
                break
            last=g
            u-=.5*w
        else:
            raise ArithmeticError("local correction limit")
        rows.append(dict(j=j,k=k,start=first,E=E/scale,H=H/scale,r=r/scale,g=g/scale))
        if stop:
            assert H<=eps+1e-10
            break
        assert H<=r/(2-c)+1.e-9
        old,U=x,u
        x=x-.5*p.R@(p.R.T@v)
        assert norm(p.L.T@(x-z))<=c*.5*E+2.e-10
    else:
        raise ArithmeticError("iteration limit")
    return dict(updates=j,checks=sum(1+d["k"] for d in rows),
                corrections=sum(d["k"] for d in rows),direct=sum(d["k"]==0 for d in rows),
                H=H/scale,rows=rows)

def main():
    models={seed:load(seed) for seed in (617,911,1217)}
    results=[]
    for n in (4,8,12,16,24,32,48,64):
        p=Testbed(n)
        for i in range(4):
            f=case_load(p,i)
            truth=p.monolithic(f)
            tests={}
            for policy in ("harmonic","transport","reuse","learned","increment"):
                for seed in (models if policy in ("learned","increment") else (0,)):
                    d=repair(p,f,truth,models.get(seed),policy)
                    if not (i==0 and n==32 and seed in (617,0)):
                        d.pop("rows")
                    tests[policy+"-"+str(seed)]=d
            results.append(dict(n=n,load=i,tests=tests))
            print(n,i,[d["checks"] for d in tests.values()],flush=True)
        Path("repair.json").write_text(json.dumps(results,allow_nan=False)+"\n",encoding="utf8")
if __name__=="__main__":
    main()
```

</details>

<details>
<summary>robust.py</summary>

```python robust.py
"""Predeclared stress test of the acceptance threshold on additional loads."""
from repair import repair,Testbed,load,Path,json,np
from learn import random_traces

def check():
    model=load(617)
    stats=[]
    for n in (8,16,32,64):
        p=Testbed(n)
        for ftype,power in (("slow",2.),("oscillatory",.65)):
            X=random_traces(n,12,np.random.default_rng(990041+n),power,19)
            for j,x in enumerate(X.T):
                f=p.K@x
                ref=p.monolithic(f)
                for eta in (1/32,1/16,1/8,3/16,15/64):
                    for method in ("transport","increment","reuse"):
                        r=repair(p,f,ref,model if method=="increment" else None,
                                 method,eta=eta)
                        rows=r.pop("rows")
                        pairs=zip(rows,rows[1:])
                        factor=max(b["E"]/a["E"] for a,b in pairs)
                        assert factor<=(1+2*eta)/(2-2*eta)+1e-7
                        stats.append(dict(n=n,case=ftype,trial=j,eta=eta,method=method,
                                          factor=factor,**r))
                print(n,ftype,j,len(stats),flush=True)
            Path("robust.json").write_text(json.dumps(stats,allow_nan=False)+"\n",encoding="utf8")
if __name__=="__main__":
    check()
```

</details>

<details>
<summary>iqn.py</summary>

```python iqn.py
"""Safeguard a history correction in the reference energy coordinates."""
from repair import repair,load,case_load,errors,indicators,Testbed,norm,stress,np
from pathlib import Path
import json

def accelerated(p,f,reference,model,policy,strategy,eta=1/8,theta=.95):
    z,fields=reference
    a=p.middle
    x=np.zeros(p.g)
    scale=norm(p.R.T@f)
    old=x.copy()
    U=raw=np.zeros(a.d)
    X,V,records=[],[],[]
    c=(1+2*eta)/(1-eta)
    assert c/2<theta<1
    for j in range(100):
        if policy=="increment":
            out=model.predict(a,x[:,None])[:,0]
            u=U+(out-raw)
            raw=out
        elif policy=="transport":
            u=U+a.A@(x-old)
        else:
            raise ValueError(policy)
        for k in range(100):
            h=stress(a.G@u+a.T@x)
            w=a.lu.solve(a.G.T@h)
            t=a.G@w
            g=norm(t)
            q=h-t
            v0,r=indicators(p,f,x,q)
            v=p.R.T@v0
            stop=r+g<=1e-6*scale
            if stop or g<=eta*r:
                break
            u-=w/2
        else:
            raise ArithmeticError("local correction limit")
        E,H=errors(p,x,z,u,fields[1])
        assert H<=r+g+2e-9 and norm(a.G.T@q)<3e-10
        if stop:
            assert H/scale<1.00001e-6
            break
        e=p.L.T@(x-z)
        assert norm(v-2*e)<=c*E+2e-10
        X.append(p.L.T@x)
        V.append(v)
        X,V=X[-9:],V[-9:]
        s=v/2
        fraction=0.
        if j and strategy!="fixed":
            dx=np.diff(X,axis=0).T
            dv=np.diff(V,axis=0).T
            a0=np.linalg.lstsq(dv,v,rcond=1e-8)[0]
            inc=(dx-.5*dv)@a0
            def test(t):
                y=s+t*inc
                return norm(v-2*y)+c*norm(y)<=theta*r
            if strategy=="free" or test(1.):
                fraction=1.
            elif strategy=="clip":
                lo,hi=0.,1.
                for _ in range(24):
                    mid=.5*(lo+hi)
                    if test(mid):
                        lo=mid
                    else:
                        hi=mid
                fraction=lo
            else:
                assert strategy=="guard"
            s=s+fraction*inc
        score=(norm(v-2*s)+c*norm(s))/r
        contraction=norm(e-s)/E
        assert contraction<=score+2e-7
        if strategy!="free":
            assert score<=theta+1e-10 and contraction<=theta+2e-7
        records.append((k,score,contraction,fraction))
        old,U=x,u
        x=x-p.R@s
    else:
        raise ArithmeticError("outer correction limit")
    a0=np.array(records)
    return dict(checks=int(j+1+k+sum(t[0] for t in records)),updates=j,H=H/scale,
                raw=int(sum(a0[:,3]==1)),partial=int(sum((a0[:,3]>0)&(a0[:,3]<1))),
                changes=int(sum(a0[:,2]>1)),worst=float(max(a0[:,2])),
                outside=int(sum(a0[:,1]>theta+1e-10)))

if __name__=="__main__":
    models={seed:load(seed) for seed in (617,911,1217)}
    results=[]
    baseline=json.load(open("repair.json",encoding="utf8"))
    for n in (4,8,12,16,24,32,48,64):
        p=Testbed(n)
        for i in range(4):
            f=case_load(p,i)
            truth=p.monolithic(f)
            control=next(r["tests"] for r in baseline if r["n"]==n and r["load"]==i)
            for policy in ("increment","transport"):
                for seed in (models if policy=="increment" else (0,)):
                    for strategy in ("fixed","guard","clip","free"):
                        d=accelerated(p,f,truth,models.get(seed),policy,strategy)
                        if strategy=="fixed":
                            assert d["checks"]==control[policy+"-"+str(seed)]["checks"]
                        results.append(dict(n=n,load=i,policy=policy,seed=seed,strategy=strategy,**d))
            print(n,i,len(results),flush=True)
        Path("iqn.json").write_text(json.dumps(results,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>posterior.py</summary>

```python posterior.py
"""A posteriori acceptance using only a repaired candidate and the proposed step."""
from repair import load,case_load,errors,indicators,Testbed,norm,stress,np
from pathlib import Path
import json

def posterior(p,f,truth,model,policy,eta=1/8,theta=.95):
    a=p.middle
    z,fields=truth
    scale=norm(p.R.T@f)
    eps=scale*1.e-6
    c=(1+2*eta)/(1-eta)
    assert c/2<theta<1
    counts=[]
    def evaluate(x,old,U,last):
        if policy=="increment":
            raw=model.predict(a,x[:,None])[:,0]
            u=U+(raw-last)
        else:
            raw=None
            u=U+a.A@(x-old)
        for k in range(100):
            h=stress(a.G@u+a.T@x)
            w=a.lu.solve(a.G.T@h)
            t=a.G@w
            g=norm(t)
            q=h-t
            v0,r=indicators(p,f,x,q)
            stop=r+g<=eps
            if stop or g<=eta*r:
                break
            u-=w/2
        else:
            raise ArithmeticError("local correction limit")
        E,H=errors(p,x,z,u,fields[1])
        assert H<=r+g+2e-9
        counts.append(k+1)
        return x,u,raw,p.R.T@v0,g,stop,E,H
    x=np.zeros(p.g)
    u=np.zeros(a.d)
    state=evaluate(x,x,u,u)
    X,V=[],[]
    rejected=attempts=0
    rates=[]
    for j in range(100):
        x,U,last,v,g,stop,E,H=state
        if stop:
            break
        X.append(p.L.T@x)
        V.append(v)
        X,V=X[-9:],V[-9:]
        candidate=None
        if j>0:
            dx=np.diff(X,axis=0).T
            dv=np.diff(V,axis=0).T
            a0=np.linalg.lstsq(dv,v,rcond=1.e-8)[0]
            s=.5*v+(dx-.5*dv)@a0
            attempts+=1
            trial=evaluate(x-p.R@s,x,U,last)
            if trial[5] or (1+theta)*(norm(trial[3])+trial[4])<=theta*norm(s):
                candidate=trial
            else:
                rejected+=1
        if candidate is None:
            candidate=evaluate(x-p.R@(.5*v),x,U,last)
        if not candidate[5]:
            rates.append(candidate[6]/E)
            assert rates[-1]<=theta+1.e-7
        state=candidate
    else:
        raise ArithmeticError("outer correction limit")
    assert H<=eps+2.e-10
    return dict(checks=sum(counts),updates=j,H=H/scale,attempts=attempts,
                rejected=rejected,worst=max(rates,default=0))

if __name__=="__main__":
    models={seed:load(seed) for seed in (617,911,1217)}
    records=[]
    for n in (4,8,12,16,24,32,48,64):
        p=Testbed(n)
        for i in range(4):
            f=case_load(p,i)
            ref=p.monolithic(f)
            for policy in ("increment","transport"):
                for seed in (models if policy=="increment" else (0,)):
                    d=posterior(p,f,ref,models.get(seed),policy)
                    records.append(dict(n=n,load=i,policy=policy,seed=seed,**d))
        print(n,len(records),flush=True)
        Path("posterior.json").write_text(json.dumps(records,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>ablation.py</summary>

```python ablation.py
"""Follow-up controlled ablation. Same seeds, training pairs and optimizer, changed lift only."""
from pathlib import Path
import json
from learn import train,evaluate,load,hash_model,random_traces,linear_extension,trace_samples
from posterior import posterior
from repair import repair,case_load,Testbed,np,norm

def run():
    seeds=[617,911,1217]
    models={}
    for seed in seeds:
        summary=train(seed,lift="harmonic")
        summary["heldout"]=evaluate(seed,"harmonic")
        Path(f"harmonic-{seed}.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")
        models[seed]=load(seed,"harmonic")
        assert hash_model(models[seed])==summary["sha256"]
    primary=[]
    test=[]
    for n in (4,8,12,16,24,32,48,64):
        p=Testbed(n)
        for i in range(4):
            f=case_load(p,i)
            ref=p.monolithic(f)
            for seed in seeds:
                m=models[seed]
                fixed=repair(p,f,ref,m,"increment")
                fixed.pop("rows")
                post=posterior(p,f,ref,m,"increment")
                primary.append(dict(n=n,load=i,seed=seed,fixed=fixed,post=post))
        # New load samples. Pair the schemes within each load and use the same seeds.
        if n in (8,16,32,64):
            for kind,power in (("smooth",2.),("rough",.65)):
                draws=random_traces(n,12,np.random.default_rng(120401+n),power,19)
                for j,x in enumerate(draws.T):
                    f=p.K@x
                    ref=p.monolithic(f)
                    Z=[]
                    for predictor in ["classical","linear","harmonic"]:
                        for seed in (seeds if predictor!="classical" else [0]):
                            m=None if not seed else models[seed] if predictor=="harmonic" else load(seed)
                            method="increment" if seed else "transport"
                            r=posterior(p,f,ref,m,method)
                            Z.append(dict(prior=predictor,seed=seed,**r))
                    test.append(dict(n=n,trial=j,kind=kind,results=Z))
        print("Ablation",n,len(primary),len(test),flush=True)
        Path("ablation.json").write_text(json.dumps(dict(primary=primary,test=test),
          allow_nan=False)+"\n",encoding="utf8")
    assert len(primary)==len(test)==96

if __name__=="__main__":
    run()
```

</details>

<details>
<summary>tube.py</summary>

```python tube.py
"""Static tube benchmark. Fetch only three data files at a fixed public revision."""
from pathlib import Path
from urllib.request import Request,urlopen
import hashlib, pickletools, json, time
import numpy as np
from numpy.linalg import norm
import scipy.sparse as sp
from scipy.sparse.linalg import cg, LinearOperator
from scipy.spatial import cKDTree
from scipy.special import expit

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
source="Centrum-IntelliPhysics/Time-Marching-Non-overlapping-Neural-operator-FE-Coupling"
rev="c912947b9d9f2d143494ee281e9e367567b8a6fc"
directory="Non_overlapping_cylinder_3D"
path=Path("published",directory)
inner="Mesh_3D_cylinder/Tube_inner.msh"
outer="Mesh_3D_cylinder/Tube_outer.msh"
weights="results/DeepONet_3D_tube_r_2_new_2_edge_scale_500/DeepONet_3D_tube_r_2.pkl"
blobs={inner:"487d1c7e7a28888babe3ec769f6045deffef892c",outer:"297c2d35aa500aeb16703f3f50d18ac46573925a",
       weights:"5593a377eec78125aaf60acca5fcd3cc4581ea55"}

def files():
    for name,digest in blobs.items():
        target=path/name
        if not target.exists():
            url=f"https://raw.githubusercontent.com/{source}/{rev}/{directory}/{name}"
            with urlopen(Request(url,headers={"User-Agent":"Lean-DDM"}),timeout=90) as s:
                b=s.read(12_000_000)
        else:
            b=target.read_bytes()
        assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==digest
        if not target.exists():
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(b)

E,nu=0.0021,.3
mu=E/(2*(1+nu))
lam=E*nu/((1+nu)*(1-2*nu))

def read(f):
    data=Path(f).read_text()
    nodes=iter(data.split("$Nodes\n")[1].split("$EndNodes")[0].splitlines())
    nb,N,a,b=map(int,next(nodes).split())
    assert a==1 and b==N
    X=np.full((N,3),np.nan)
    for _ in range(nb):
        d,t,p,n=map(int,next(nodes).split())
        assert not p
        ids=np.array([int(next(nodes)) for _ in range(n)])
        X[ids-1]=[[float(x) for x in next(nodes).split()] for _ in range(n)]
    assert np.isfinite(X).all()
    blocks=iter(data.split("$Elements\n")[1].split("$EndElements")[0].splitlines())
    tetra,faces=[],[]
    for _ in range(int(next(blocks).split()[0])):
        d,t,k,n=map(int,next(blocks).split())
        assert k in (2,4)
        arr=np.array([[int(x) for x in next(blocks).split()[1:]] for _ in range(n)])-1
        if k==4:
            tetra.append(arr)
        else:
            faces.append(arr)
    return X,np.vstack(tetra),np.vstack(faces)

def arrays(file):
    # Parse only numeric data blocks. Never unpickle executable objects.
    return [np.frombuffer(a,dtype="<f4").astype(np.float64)
            for op,a,_ in pickletools.genops(Path(file).read_bytes())
            if op.name in ("BINBYTES","SHORT_BINBYTES") and len(a)>1]

def layers(it,widths):
    return [(next(it).reshape(a,b),next(it).reshape(b))
            for a,b in zip(widths,widths[1:])]

def normal(X):
    d=X.copy()
    d[:,2]=0
    return d/norm(d,axis=1)[:,None]

class Learned:
    def __init__(self):
        items=arrays(path/weights)
        assert len(items)==47 and all(np.isfinite(a).all() for a in items)
        it=iter(items)
        self.branches=[layers(it,[6,12,24,48,32,24,512]) for _ in range(3)]
        self.trunk=layers(it,[3,128,128,128,128,512])
        self.sensor=next(it).reshape(15741,3)
        assert next(it,None) is None

    def branch(self,X):
        result=[]
        for net in self.branches:
            z=X
            for i,(A,b) in enumerate(net[:3]):
                z=np.tanh(z@A+b)
                if i<2:
                    z=z[:len(z)//8*8].reshape(-1,8,z.shape[1]).mean(axis=1)
            z=z.max(axis=0)
            for A,b in net[3:5]:
                z=z@A+b
                z=z*expit(z)
            result.append(z@net[-1][0]+net[-1][1])
        return np.stack(result,axis=1)

    def basis(self,X):
        y=X-[1.,1.,2.]
        dy=np.broadcast_to(np.eye(3),(len(y),3,3))
        for A,b in self.trunk[:-1]:
            y=np.tanh(y@A+b)
            dy=(dy.reshape(-1,len(A))@A).reshape(len(X),3,-1)*(1-y*y)[:,None,:]
        # Keep the last linear layer fused with the branch output.
        return y,dy

    def outputs(self,basis,B):
        y,dy=basis
        A,b=self.trunk[-1]
        W=A@B/500
        return y@W+b@B/500,dy@W

    def features(self,fe):
        d,r=cKDTree(fe.cloud).query(self.sensor)
        assert d.max()<2e-6 and len(np.unique(r))==len(fe.cloud)==len(self.sensor)
        self.order=r
        self.basis0=self.basis(fe.iface)
        self.n=normal(fe.iface)
        return float(d.max())

    def network(self,fe,x,permutation=None):
        u=np.vstack((x,x[fe.edges].mean(axis=1)))
        branch_input=np.column_stack((self.sensor,500*u[self.order]))
        if permutation is not None:
            branch_input=branch_input[permutation]
        B=self.branch(branch_input)
        disp,J=self.outputs(self.basis0,B)
        eps=.5*(J+J.transpose(0,2,1))
        sig=2*mu*eps+lam*np.trace(eps,axis1=1,axis2=2)[:,None,None]*np.eye(3)
        t=np.einsum("tij,tj->ti",sig,self.n)
        return disp,t,B

    def check_grad(self,X,B):
        _,J=self.outputs(self.basis(X),B)
        h=1e-5
        D=np.stack([(self.outputs(self.basis(X+h*a),B)[0]-
                     self.outputs(self.basis(X-h*a),B)[0])/(2*h) for a in np.eye(3)],axis=1)
        err=norm(J-D)/norm(J)
        assert err<1e-6
        return float(err)

def assemble(X,T):
    nd=3*len(X)
    K=sp.csr_matrix((nd,nd))
    volume=0.
    for start in range(0,len(T),6000):
        tet=T[start:start+6000]
        x=X[tet]
        B=x[:,1:]-x[:,:1]
        vol=np.abs(np.linalg.det(B))/6
        assert np.min(vol)>1e-13
        volume+=vol.sum()
        g=np.linalg.inv(B).transpose(0,2,1)
        g=np.concatenate((-g.sum(axis=1,keepdims=True),g),axis=1)
        assert np.max(abs(x.transpose(0,2,1)@g-np.eye(3)))<1e-9
        dot=g@g.transpose(0,2,1)
        M=mu*dot[:,:,None,:,None]*np.eye(3)[None,None,:,None,:]
        M+=lam*np.einsum("tia,tjb->tiajb",g,g)
        M+=mu*np.einsum("tib,tja->tiajb",g,g)
        D=(3*tet[:,:,None]+np.arange(3)).reshape(-1,12)
        K+=sp.coo_matrix(((M.reshape(-1,12,12)*vol[:,None,None]).ravel(),
                         (D.repeat(12,axis=1).ravel(),np.tile(D,(1,12)).ravel())),
                         shape=(nd,nd)).tocsr()
    assert norm((K-K.T).data)<1e-10
    assert norm(K@np.ones(nd))<1e-10
    return K,volume

def solve(K,b,tol=3e-11,initial=None):
    d=1/K.diagonal()
    assert min(d)>0
    M=LinearOperator(K.shape,matvec=lambda y:d*y)
    val,info=cg(K,b,rtol=tol,atol=0,M=M,maxiter=6000,x0=initial)
    assert info==0 and norm(K@val-b)<2*tol*norm(b)+1e-15
    return val

def rollers(X):
    return (np.abs(X)<1e-8)|((abs(X-4)<1e-8)&np.array([False,False,True]))

class Body:
    def __init__(self,name):
        self.X,T,F=read(path/name)
        X=self.X
        self.K,self.volume=assemble(X,T)
        r=norm(X[:,:2],axis=1)
        shared=abs(r-2)<1e-7
        self.ids=np.flatnonzero(shared)
        self.iface=X[shared]
        self.blocked=rollers(X)
        self.flat=(3*self.ids[:,None]+np.arange(3)).ravel()
        if name==inner:
            self.w=abs(r-1)<1e-7
            self.blocked[self.w]=True
            u=np.zeros_like(X)
            x,y,z=X[self.w].T
            u[self.w]=np.stack([.01*x*x,.01*y*y,.005*(z-4)*z],axis=1)
            u[rollers(X)]=0
            self.load=u.ravel()
        else:
            self.load=np.zeros(X.size)
        faces=F[shared[F].all(axis=1)]
        ids=np.full(len(X),-1)
        ids[shared]=np.arange(shared.sum())
        t=self.tri=ids[faces]
        self.edges=np.unique(np.sort(np.vstack([t[:,[0,1]],t[:,[1,2]],t[:,[2,0]]]),axis=1),axis=0)
        self.cloud=np.vstack((self.iface,self.iface[self.edges].mean(axis=1)))
        x=X[faces]
        area=.5*norm(np.cross(x[:,1]-x[:,0],x[:,2]-x[:,0]),axis=1)
        M=(np.ones((3,3))+np.eye(3))/12
        self.mass=sp.coo_matrix(((area[:,None,None]*M).ravel(),
            (t.repeat(3,axis=1).ravel(),np.tile(t,(1,3)).ravel())),
            shape=(len(self.ids),len(self.ids))).tocsr()
        assert abs(self.mass.sum()-area.sum())<1e-11
        self.free=~self.blocked.ravel()
        self.sub=None
        print(name,len(T),len(X),len(t),self.volume,flush=True)

    def neumann(self,t,initial=None):
        rhs=np.zeros_like(self.X)
        rhs[self.ids]=-self.mass@t
        u=np.zeros_like(self.load)
        if self.sub is None:
            self.sub=self.K[self.free][:,self.free].tocsr()
        u[self.free]=solve(self.sub,rhs.ravel()[self.free],tol=2e-10,
            initial=None if initial is None else initial[self.free])
        return u

    def dirichlet(self,x):
        u=self.load.copy()
        u[self.flat]=x.ravel()
        free=self.free.copy()
        free[self.flat]=False
        u[free]=solve(self.K[free][:,free],-(self.K@u)[free])
        return u

def merged(I,O):
    # Tie the matching first-order interfaces by node coordinates.
    d,q=cKDTree(I.iface).query(O.iface)
    assert len(q)==len(np.unique(q))==len(I.ids) and max(d)<2.e-6
    # Duplicates are allowed only across the two interface surfaces.
    new=np.ones(len(O.X),dtype=bool)
    new[O.ids]=False
    num=np.empty(len(O.X),dtype=int)
    num[O.ids]=I.ids[q]
    num[new]=len(I.X)+np.arange(new.sum())
    ind=(3*num[:,None]+np.arange(3)).ravel()
    total=3*(len(I.X)+int(new.sum()))
    M=sp.csr_matrix((np.ones(len(ind)),(np.arange(len(ind)),ind)),shape=(len(ind),total))
    K=sp.block_diag([I.K,sp.csr_matrix((total-I.X.size,total-I.X.size))],format="csr")+M.T@O.K@M
    b=np.zeros(total)
    b[:I.X.size]=I.load
    free=np.ones(total,dtype=bool)
    free[:I.X.size]=I.free
    free[ind]&=O.free
    b[free]=solve(K[free][:,free],-(K@b)[free])
    u=b[:I.X.size]
    v=b[ind]
    x=v[O.flat].reshape(-1,3)
    assert norm(x-u[I.flat].reshape(-1,3)[q])<1e-10
    assert norm(u-I.dirichlet(x[np.argsort(q)]))/norm(u)<1.e-7
    assert norm(v-O.dirichlet(x))/norm(v)<1.e-7
    mask=O.free[O.flat].reshape(-1,3)
    ti=(I.K@u)[I.flat].reshape(-1,3)[q]*mask
    to=(O.K@v)[O.flat].reshape(-1,3)*mask
    print("P1 assembly",total,int(free.sum()),max(d),norm(ti+to)/norm(ti),norm(x),flush=True)
    assert norm(ti+to)<2.e-7*norm(ti)
    return x,u,v,q,ti,total

def relative(a,b):
    return float(norm(a-b)/norm(b))

def iterate(net,O,z,rate,depth=0,perm=None,nsteps=201):
    x=np.zeros_like(z)
    xs,rs,history=[],[],[]
    y0=None
    for j in range(nsteps):
        d,t,B=net.network(O,x,perm)
        b=O.neumann(t,initial=y0)
        y=b[O.flat].reshape(-1,3)
        y0=b
        r=y-x
        target=O.target(x) if hasattr(O,"target") else x
        ref=O.target(z) if hasattr(O,"target") else z
        rec=[j,float(norm(r)/norm(z)),relative(x,z),float(norm(d-target)/norm(ref))]
        history.append(rec)
        if rec[1]<1.e-7 or rec[2]>5 or j==nsteps-1:
            break
        prop=x+rate*r
        if depth:
            xs.append(x.ravel())
            rs.append(r.ravel())
            xs,rs=xs[-depth-1:],rs[-depth-1:]
            if len(xs)>1:
                DX=np.diff(xs,axis=0).T
                DR=np.diff(rs,axis=0).T
                a=np.linalg.lstsq(DR,r.ravel(),rcond=1.e-8)[0]
                prop-=((DX+rate*DR)@a).reshape(x.shape)
        x=prop
    print("loop",rate,depth,history[-1],flush=True)
    return history,x,d,b,B

def evaluate():
    files()
    net=Learned()
    O=Body(outer)
    I=Body(inner)
    match=net.features(O)
    z,u,v,order,ti,total=merged(I,O)
    d,t,B=net.network(O,z)
    active=O.free[O.flat].reshape(-1,3)
    d0=net.check_grad(O.iface[::53],B)
    f=O.mass@t*active
    assert relative(f,ti)<relative(-f,ti)
    rng=np.random.default_rng(305)
    permutation=rng.permutation(len(net.sensor))
    _,ts,_=net.network(O,z,permutation)
    rec=dict(ndof=total,alignment=match,gradient=d0,traceAtTruth=relative(d,z),
             reactionAtTruth=relative(f,ti),flipped=relative(-f,ti),
             shuffledTraction=relative(ts,t),runs={})
    print("checkpoint",rec,flush=True)
    for rate,depth in [(.2,0),(.1,0),(.075,0),(.1,8)]:
        hist,x,out,b,Z=iterate(net,O,z,rate,depth)
        data=dict(history=hist)
        if hist[-1][1]<1.e-7:
            y=I.dirichlet(x[np.argsort(order)])
            ext=O.dirichlet(x)
            inner_force=(I.K@y)[I.flat].reshape(-1,3)[order]*active
            outer_force=(O.K@ext)[O.flat].reshape(-1,3)*active
            full=np.concatenate([net.outputs(net.basis(pts),Z)[0] for pts in np.array_split(I.X,16)])
            data.update(balance=float(norm(inner_force+outer_force)/norm(ti)),
                innerField=relative(full.ravel(),u),outerField=relative(ext,v),
                innerTrace=relative(out,z),mismatch=relative(out,x))
            if depth==8:
                np.savez("tube_fields.npz",x=x,z=z,iface=O.iface,t=O.tri,Y=I.X,
                         u=u.reshape(-1,3),pred=full,truth=ti,f=f,outer=ext,
                         outerTrue=v,actual=inner_force+outer_force)
        rec["runs"]["%.3f-%d"%(rate,depth)]=data
        Path("tube.json").write_text(json.dumps(rec,allow_nan=False)+"\n",encoding="utf8")
    return rec
if __name__=="__main__":
    evaluate()
```

</details>

<details>
<summary>quadratic.py</summary>

```python quadratic.py
"""P2 vector elasticity on tetrahedra with an additive P1/edge preconditioner."""
import os
for k in ["OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"]:
    os.environ[k]="1"
import numpy as np
from numpy.linalg import norm
from numba import njit
import pyamg
from tube import sp,read,path,inner,outer,rollers,assemble,mu,lam,LinearOperator,cg

pair=np.array([[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]])

@njit
def apply(tet,g,vol,u):
    # H[a] is the displacement gradient at vertex a. The stress is affine.
    result=np.zeros_like(u)
    H=np.empty((4,3,3))
    S=np.empty((4,3,3))
    W=np.empty((3,3))
    for t in range(len(tet)):
        dof=tet[t]
        for i in range(3):
            for j in range(3):
                h=0.
                for a in range(4):
                    h-=u[dof[a],i]*g[t,a,j]
                for a in range(4):
                    H[a,i,j]=h+4*u[dof[a],i]*g[t,a,j]
                for k in range(6):
                    a,b=pair[k]
                    val=4*u[dof[k+4],i]
                    H[a,i,j]+=val*g[t,b,j]
                    H[b,i,j]+=val*g[t,a,j]
        W[:,:]=0.
        for a in range(4):
            tr=H[a,0,0]+H[a,1,1]+H[a,2,2]
            for i in range(3):
                for j in range(3):
                    s=mu*(H[a,i,j]+H[a,j,i])
                    if i==j:
                        s+=lam*tr
                    S[a,i,j]=s
                    W[i,j]+=s
        # Exact moments of degree two. Each gradient is linear in barycentric coordinates.
        for i in range(3):
            for a in range(4):
                v=0.
                for j in range(3):
                    v+=(4*S[a,i,j]-W[i,j])*g[t,a,j]
                result[dof[a],i]+=v*vol[t]/20
            for k in range(6):
                a,b=pair[k]
                v=0.
                for j in range(3):
                    v+=(S[a,i,j]+W[i,j])*g[t,b,j]+(S[b,i,j]+W[i,j])*g[t,a,j]
                result[dof[k+4],i]+=v*vol[t]/5
    return result

@njit
def diagonal(tet,g,vol,number):
    D=np.zeros((number,3))
    for t in range(len(tet)):
        for k in range(6):
            a,b=pair[k]
            for j in range(3):
                x=g[t,a,j]
                y=g[t,b,j]
                w=1.6*vol[t]*(x*x+x*y+y*y)
                for i in range(3):
                    D[tet[t,4+k],i]+=w*(mu+(lam+mu if i==j else 0.))
    return D

def keys(n,e):
    return np.minimum(e[...,0],e[...,1])*n+np.maximum(e[...,0],e[...,1])

def quadrature_test(tet,g,vol,nn):
    # Independent four-point tetrahedral rule on an irregular patch.
    ids=np.linspace(0,len(tet)-1,13).astype(int)
    cells=tet[ids]
    u=np.random.default_rng(42).normal(size=(nn,3))
    r=apply(cells,g[ids],vol[ids],u)
    actual=(u*r).sum()
    expected=0.
    for t in ids:
        for p in np.eye(4):
            L=(1-1/np.sqrt(5))/4+p/np.sqrt(5)
            H=(4*L[:,None]-1)*g[t]
            B=4*np.stack([L[a]*g[t,b]+L[b]*g[t,a] for a,b in pair])
            F=u[tet[t]].T@np.vstack([H,B])
            eps=(F+F.T)*.5
            expected+=vol[t]/4*(lam*np.trace(eps)**2+2*mu*(eps**2).sum())
    assert abs(actual-expected)<1e-11*expected

class Solid:
    def __init__(self,X,t):
        self.n=n=len(X)
        self.K1,volume=assemble(X,t)
        self.edges=edges=np.unique(keys(n,t[:,pair]))
        edge=np.stack([edges//n,edges%n],axis=1)
        self.mid=edge
        self.X=nodes=np.vstack([X,X[edge].mean(axis=1)])
        self.tet=np.column_stack([t,n+np.searchsorted(edges,keys(n,t[:,pair]))])
        M=X[t[:,1:]]-X[t[:,:1]]
        self.vol=np.abs(np.linalg.det(M))/6
        g=np.linalg.inv(M).transpose(0,2,1)
        self.g=np.concatenate([-g.sum(axis=1,keepdims=True),g],axis=1)
        assert abs(volume-self.vol.sum())<1e-9
        self.zero=rollers(nodes)
        self.bore=mask(abs(np.hypot(X[:,0],X[:,1])-1)<1e-7,edge)
        self.contact=mask(abs(np.hypot(X[:,0],X[:,1])-2)<1e-7,edge)
        self.iface=nodes[self.contact]
        self.ids=np.flatnonzero(self.contact)
        self.known=np.zeros_like(nodes)
        x,y,z=nodes[self.bore].T
        self.known[self.bore]=np.stack([.01*x*x,.01*y*y,.005*(z-4)*z],axis=1)
        self.known[self.zero]=0.
        self.fixed=self.zero|self.bore[:,None]
        self.nn=len(nodes)
        P=sp.coo_matrix((np.full(2*len(edge),.5),(np.arange(len(edge)).repeat(2),
                            edge.ravel())),shape=(len(edge),n)).tocsr()
        self.P=P
        self.check()
        print("Mesh",len(t),self.nn,3*self.nn,int((~self.fixed).sum()),len(self.ids),flush=True)

    def action(self,u):
        return apply(self.tet,self.g,self.vol,u)

    def check(self):
        quadrature_test(self.tet,self.g,self.vol,self.nn)
        y=np.random.default_rng(78).normal(size=(self.n,3))
        full=np.vstack([y,self.P@y])
        b=self.action(full)
        c=(self.K1@y.ravel()).reshape(-1,3)
        assert norm(c-b[:self.n]-self.P.T@b[self.n:])<1e-10*norm(c)
        assert norm(self.action(np.ones_like(full)))<1e-10
        self.diag=diagonal(self.tet,self.g,self.vol,self.nn)[self.n:]
        assert self.diag.min()>0

    def configure(self,interface=False):
        self.free=free=~self.fixed.copy()
        if interface:
            free[self.contact]=False
        self.smoothers=[]
        for j in range(3):
            select=np.flatnonzero(free[:self.n,j])
            A=self.K1[3*select+j][:,3*select+j].tocsr()
            smoother=pyamg.ruge_stuben_solver(A,max_coarse=32)
            self.smoothers.append((select,smoother.aspreconditioner(cycle="V")))
        # Constrained edge components require constrained end vertices.
        for j in range(3):
            assert not free[:self.n,j][self.mid[~free[self.n:,j]]].any()
        size=3*self.nn
        shape=(size,size)
        self.A=LinearOperator(shape,dtype=float,matvec=lambda y:
            (self.action(y.reshape(-1,3)*free)*free).ravel())
        self.M=LinearOperator(shape,dtype=float,matvec=self.precondition)

    def precondition(self,r):
        w=r.reshape(-1,3)*self.free
        v=w[:self.n]+self.P.T@w[self.n:]
        q=np.zeros_like(v)
        for j,(idx,M) in enumerate(self.smoothers):
            q[idx,j]=M@v[idx,j]
        return np.vstack([q,self.P@q+w[self.n:]/self.diag]).ravel()

    def solve(self,bc,rhs=None,initial=None,tol=1e-9):
        v=self.known.copy()
        if bc is not None:
            v[self.contact]=bc
        v[self.zero]=0.
        b=-self.action(v)
        if rhs is not None:
            b[self.contact]+=rhs
        b=(b*self.free).ravel()
        first=None if initial is None else (initial*self.free).ravel()
        it=[0]
        def count(x):
            it[0]+=1
        u,flag=cg(self.A,b,M=self.M,x0=first,rtol=tol,atol=1e-18,maxiter=900,callback=count)
        err=norm(self.A@u-b)/max(norm(b),1e-17)
        assert flag==0 and err<tol*2+1e-10,(flag,err,tol)
        return v+u.reshape(-1,3),it[0],float(err)

def mask(v,mid):
    return np.r_[v,v[mid].all(axis=1)]

class Joined(Solid):
    # Independent geometric gradients and trace triangulations.
    # Tie only matching nodal values. Different diagonals can share a midpoint.
    def __init__(self,I,O):
        from scipy.spatial import cKDTree
        d,q=cKDTree(I.iface).query(O.iface)
        assert max(d)<2e-6 and len(q)==len(np.unique(q))==len(I.ids)
        iv,ov=np.arange(I.nn)<I.n,np.arange(O.nn)<O.n
        assert np.all(iv[I.ids[q]]==ov[O.ids])
        new=~O.contact
        self.n=I.n+int((ov&new).sum())
        self.nn=I.nn+int(new.sum())
        a=np.r_[np.arange(I.n),np.arange(self.n,self.n+I.nn-I.n)]
        b=np.empty(O.nn,dtype=int)
        b[ov&new]=np.arange(I.n,self.n)
        b[(~ov)&new]=np.arange(self.n+I.nn-I.n,self.nn)
        b[O.ids]=a[I.ids[q]]
        self.a,self.b=a,b
        self.tet=np.vstack([a[I.tet],b[O.tet]])
        self.g=np.vstack([I.g,O.g])
        self.vol=np.r_[I.vol,O.vol]
        self.mid=np.zeros((self.nn-self.n,2),dtype=int)
        self.mid[b[O.n:]-self.n]=b[O.mid]
        self.mid[a[I.n:]-self.n]=a[I.mid]
        # The average of the selected edge endpoints is used only for preconditioning.
        self.P=sp.coo_matrix((np.full(self.mid.size,.5),
           (np.arange(len(self.mid)).repeat(2),self.mid.ravel())),
           shape=(self.nn-self.n,self.n)).tocsr()
        self.X=np.zeros((self.nn,3))
        self.X[b],self.X[a]=O.X,I.X
        self.known=np.zeros_like(self.X)
        self.known[a]=I.known
        self.fixed=np.zeros_like(self.X,dtype=bool)
        self.fixed[a]=I.fixed
        self.fixed[b]|=O.fixed
        self.zero=np.zeros_like(self.fixed)
        self.zero[a]=I.zero
        self.zero[b]|=O.zero
        self.ids=b[O.ids]
        self.iface=self.X[self.ids]
        self.contact=np.zeros(self.nn,dtype=bool)
        self.contact[self.ids]=True
        self.diag=diagonal(self.tet,self.g,self.vol,self.nn)[self.n:]
        # Restricted P1 stiffness used only by the preconditioner.
        ind=(3*b[:O.n,None]+np.arange(3)).ravel()
        M=sp.csr_matrix((np.ones(len(ind)),(np.arange(len(ind)),ind)),shape=(len(ind),3*self.n))
        p=3*(self.n-I.n)
        self.K1=sp.block_diag([I.K1,sp.csr_matrix((p,p))],format="csr")+M.T@O.K1@M
        print("Joined",self.nn,int((~self.fixed).sum()),max(d),flush=True)

def bodies():
    X,T,_=read(path/inner)
    Y,U,_=read(path/outer)
    return Solid(X,T),Solid(Y,U)

def reference():
    import time
    from tube import files
    files()
    start=time.perf_counter()
    I,O=bodies()
    P=Joined(I,O)
    print("assembly time",time.perf_counter()-start,flush=True)
    assert len(P.ids)==15741
    P.configure()
    t=time.perf_counter()
    solution,steps,rel=P.solve(None,tol=1e-10)
    print("reference",steps,rel,norm(solution),norm(solution[P.ids]),time.perf_counter()-t,flush=True)
    u,v=solution[P.a],solution[P.b]
    force=np.zeros_like(solution)
    force[P.a]=I.action(u)
    force[P.b]+=O.action(v)
    assert norm(force[P.free])<1e-8*norm(force)
    np.savez("ref2.npz",i=u,o=v,x=solution[P.ids],it=steps,relative=rel)

if __name__=="__main__":
    reference()
```

</details>

<details>
<summary>tube2.py</summary>

```python tube2.py
"""P2 nodal-tie comparison, independent of the authors' FE solver."""
from quadratic import Solid,bodies,read,path,outer,inner,keys,sp,np,norm
from tube import Learned,relative,files,iterate
from scipy.spatial import cKDTree
from pathlib import Path
import json
from math import factorial

def surface(body,name):
    X,T,F=read(path/name)
    t=F[body.contact[F].all(axis=1)]
    edge=t[:,[[0,1],[0,2],[1,2]]]
    key=keys(body.n,edge)
    idx=np.searchsorted(body.edges,key)
    assert (body.edges[idx]==key).all()
    v=np.column_stack([t,body.n+idx])
    assert body.contact[v].all()
    ids=np.searchsorted(body.ids,v)
    x=X[t]
    area=.5*norm(np.cross(x[:,1]-x[:,0],x[:,2]-x[:,0]),axis=1)
    # Barycentric monomials integrated on the actual flat contact triangles.
    eye=np.eye(3,dtype=int)
    terms=[[(2,2*a),(-1,a)] for a in eye]+[[(4,eye[i]+eye[j])] for i,j in [(0,1),(0,2),(1,2)]]
    def moment(z):
        return 2*factorial(z[0])*factorial(z[1])*factorial(z[2])/factorial(2+z.sum())
    M=np.array([[sum(a*b*moment(u+v) for a,u in i for b,v in j) for j in terms] for i in terms])
    assert np.linalg.eigvalsh(M).min()>0
    mass=sp.coo_matrix(((area[:,None,None]*M).ravel(),
            (ids.repeat(6,axis=1).ravel(),np.tile(ids,(1,6)).ravel())),
            shape=(len(body.ids),len(body.ids))).tocsr()
    assert abs(mass.sum()-area.sum())<1e-10
    return mass,ids

class Port:
    def __init__(self,O):
        self.O=O
        self.mass,self.faces=surface(O,outer)
        self.iface=self.cloud=O.iface
        self.edges=np.empty((0,2),dtype=int)
        self.flat=O.ids
        self.pcg=[]
    def neumann(self,t,initial=None):
        y,steps,err=self.O.solve(None,-(self.mass@t),initial=initial,tol=3e-10)
        self.pcg.append([steps,err])
        if len(self.pcg)%10==0:
            print("outer Neumann solves",len(self.pcg),steps,err,flush=True)
        return y

def main():
    files()
    net=Learned()
    I,O=bodies()
    ref=np.load("ref2.npz")
    x0=ref["x"]
    d,q=cKDTree(I.iface).query(O.iface)
    assert max(d)<2e-6 and len(q)==len(np.unique(q))==len(I.ids)
    P=Port(O)
    match=net.features(P)
    free=~O.zero[O.ids]
    assert np.array_equal(free,~I.zero[I.ids[q]])
    ti=I.action(ref["i"])[I.ids[q]]*free
    to=O.action(ref["o"])[O.ids]*free
    equilibrium=float(norm(ti+to)/norm(ti))
    assert equilibrium<1.e-6
    d,t,B=net.network(P,x0)
    f=P.mass@t*free
    assert relative(f,ti)<relative(-f,ti)
    report=dict(steps=int(ref["it"]),residual=float(ref["relative"]),trueBalance=equilibrium,
       alignment=match,gradient=net.check_grad(O.iface[::67],B),traceAtTruth=relative(d,x0),
       reactionAtTruth=relative(f,ti),flipped=relative(-f,ti),runs={})
    print("truth",report,flush=True)
    I.configure(True)
    for rate,depth in [(.1,8),(.1,0),(.2,0)]:
        O.configure()
        P.pcg=[]
        hist,x,out,b,Z=iterate(net,P,x0,rate,depth)
        data=dict(history=hist,pcg=P.pcg)
        if hist[-1][1]<1.e-7:
            O.configure(True)
            u,ui,ue=I.solve(x[np.argsort(q)],initial=ref["i"],tol=1.e-10)
            v,vi,ve=O.solve(x,initial=b,tol=1.e-10)
            r=I.action(u)[I.ids[q]]*free+O.action(v)[O.ids]*free
            full=np.concatenate([net.outputs(net.basis(X),Z)[0] for X in np.array_split(I.X,128)])
            e=v-ref["o"]
            diff=full-ref["i"]
            energy=(diff*I.action(diff)).sum()+(e*O.action(e)).sum()
            base=(ref["i"]*I.action(ref["i"])).sum()+(ref["o"]*O.action(ref["o"])).sum()
            data.update(balance=float(norm(r)/norm(ti)),innerField=relative(full,ref["i"]),
                outerField=relative(v,ref["o"]),directOuter=relative(b,ref["o"]),
                innerTrace=relative(out,x0),mismatch=relative(out,x),
                brokenEnergy=float(np.sqrt(energy/base)),auditDirichlet=[ui,ue,vi,ve])
            if depth==8:
                np.savez("fields2.npz",x=x,z=x0,iface=P.iface,t=P.faces,Y=I.X,u=ref["i"],
                         pred=full,truth=ti,f=f,outer=v,outerTrue=ref["o"],actual=r)
        report["runs"]["%.3f-%d"%(rate,depth)]=data
        Path("quad_results.json").write_text(json.dumps(report,allow_nan=False)+"\n",encoding="utf8")
        print("audit",str({k:v for k,v in data.items() if k not in ["history","pcg"]}),flush=True)

if __name__=="__main__":
    main()
```

</details>

<details>
<summary>bridge.py</summary>

```python bridge.py
"""Common refinement of the two tube skins and exact local polynomial integrals."""
from tube2 import surface
from quadratic import bodies,inner,outer,sp,np,norm
from scipy.linalg import eigvalsh
from scipy.sparse.linalg import splu
from pathlib import Path
import json

def basis(x):
    a,b,c=x.T
    return np.column_stack([x*(2*x-1),4*a*b,4*a*c,4*b*c])

def square(k):
    # Counterclockwise vertices from the bottom left, side midpoints and centre.
    c=np.array([[0.,0.],[1.,0.],[1.,1.],[0.,1.]])
    e=(c+np.roll(c,-1,axis=0))*.5
    coords=np.vstack([c,e,[.5,.5]])
    d=4 if k==1 else 9
    M=np.zeros((2*d,2*d))
    t,w=np.polynomial.legendre.leggauss(3)
    t=(t+1)/2
    a,b=np.meshgrid(t,t)
    # Tensor Gauss rule after a triangular change of variables, total degree four.
    q=np.column_stack([(1-a).ravel(),(a*(1-b)).ravel(),(a*b).ravel()])
    weights=(np.outer(w,w)*a/8).ravel()
    def poly(vertices,pts):
        P=np.c_[c[vertices],np.ones(3)]
        L=np.c_[pts,np.ones(len(pts))]@np.linalg.inv(P)
        v=list(vertices)
        if k==2:
            m=(c[vertices][[0,0,1]]+c[vertices][[1,2,2]])*.5
            v+=list(norm(m[:,None,:]-coords[None,:,:],axis=2).argmin(axis=1))
        H=np.zeros((len(pts),d))
        H[:,v]=L if k==1 else basis(L)
        return H
    pieces=[]
    for j in range(4):
        p=q@coords[[j,(j+1)%4,8]]
        h=poly([0,1,2] if j in [0,1] else [2,3,0],p)
        g=poly([1,2,3] if j in [1,2] else [3,0,1],p)
        Z=np.column_stack([h,g])
        M+=Z.T@(weights[:,None]*Z)
        pieces.append((h,g,weights))
    A,C,B=M[:d,:d],M[:d,d:],M[d:,d:]
    assert abs(C.sum()-1)<1e-12 and np.linalg.eigvalsh(A).min()>0
    # Singular values in the two L2 metrics and symmetrized cross pairing.
    sv=np.sqrt(eigvalsh(C.T@np.linalg.solve(A,C),B))
    cross=eigvalsh(C+C.T,A+B)
    return A,C,B,sv,cross,pieces

def grid(body,name):
    M,F=surface(body,name)
    X=body.iface
    theta=np.arctan2(X[:,1],X[:,0])
    ix=np.rint(196*theta/np.pi).astype(int)
    iy=np.rint(158*X[:,2]/4).astype(int)
    K=np.full((99,159),-1,dtype=int)
    K[ix,iy]=np.arange(len(X))
    assert K.min()==0 and K.size==len(X)
    a=K[:-1:2,:-1:2]
    Q=np.stack([a,K[2::2,:-1:2],K[2::2,2::2],K[:-1:2,2::2],
        K[1::2,:-1:2],K[2::2,1::2],K[1::2,2::2],K[:-1:2,1::2],K[1::2,1::2]],axis=2).reshape(-1,9)
    faces=set(map(tuple,np.sort(F[:,:3],axis=1)))
    assert len(faces)==2*len(Q)
    sign=[]
    for j,q in enumerate(Q):
        ok=[]
        for diag in range(2):
            p=np.roll(q[:4],-diag)
            ok.append(tuple(sorted(p[:3])) in faces and tuple(sorted(p[[2,3,0]])) in faces)
        assert sum(ok)==1
        sign.append(ok[0])
    return Q,np.array(sign),M

def orient(I,O):
    i,m,Mi=grid(I,inner)
    o,n,Mo=grid(O,outer)
    assert np.all(m!=n)
    # Rotate each square so that the inner diagonal is a-c.
    for Q in [i,o]:
        Q[n,:4]=np.roll(Q[n,:4],-1,axis=1)
        Q[n,4:8]=np.roll(Q[n,4:8],-1,axis=1)
    assert np.max(abs(I.iface[i]-O.iface[o]))<2.e-7
    return i,o,Mi,Mo

area=4*np.sin(np.pi/196)*4/79

def scatter(Q,W,M,n,p):
    return sp.coo_matrix((np.broadcast_to(area*M,(len(Q),)+M.shape).ravel(),
        (Q.repeat(W.shape[1],axis=1).ravel(),np.tile(W,(1,Q.shape[1])).ravel())),
        shape=(n,p)).tocsr()

def jump(k,u,v):
    _,_,_,_,_,pieces=square(k)
    total,energy=0.,0.
    for h,g,w in pieces:
        a,b=h@u,g@v
        total+=(((a-b)**2)*w[None,:,None]).sum()
        energy+=((b*b)*w[None,:,None]).sum()
    return float(np.sqrt(total/energy)),float(area*energy)

def formula(k,u):
    a,b,c,d=u[:,:4].transpose(1,0,2)
    if k==1:
        return float(area*((a+c-b-d)**2).sum()/24)
    q=u[:,:4]
    w=u[:,4:8]
    z=(q.sum(axis=1,keepdims=True)+2*(q-np.roll(q,2,axis=1))+4*u[:,8:9]-
       4*(w+np.roll(w,1,axis=1)))/8
    z[:,1::2]*=-1
    return float(area*2/45*(2*z*z+z*np.roll(z,1,axis=1)).sum())
class Transfer:
    def __init__(self,I,O):
        self.i,self.o,Mi,Mo=orient(I,O)
        A,C,B,sv,cross,_=square(2)
        i,o=self.i,self.o
        self.A=scatter(i,i,A,len(I.ids),len(I.ids))
        self.B=scatter(o,o,B,len(O.ids),len(O.ids))
        self.C=scatter(i,o,C,len(I.ids),len(O.ids))
        for H,T in [(self.A,Mi),(self.B,Mo)]:
            assert norm((H-T).data)<1.e-5*norm(T.data)
        self.mi=~I.zero[I.ids]
        self.mo=~O.zero[O.ids]
        self.factors=[]
        for j in range(3):
            mask=self.mi[:,j]
            self.factors.append(splu(self.A[mask][:,mask].tocsc()))
        rng=np.random.default_rng(4789)
        x=rng.normal(size=O.iface.shape)
        y=rng.normal(size=I.iface.shape)
        assert abs((self.pull(x)*y).sum()-(x*self.push(y)).sum())<1e-9
    def solve(self,b,trans):
        r=np.zeros_like(b)
        for j,K in enumerate(self.factors):
            m=self.mi[:,j]
            r[m,j]=K.solve(b[m,j],trans=trans)
        return r
    def pull(self,x):
        return self.solve(self.C@(x*self.mo),"N")
    def push(self,y):
        return (self.C.T@self.solve(y,"T"))*self.mo
    def evaluate(self,x):
        y=self.pull(x)
        r=self.A@y-self.C@x
        a,E=jump(2,x[self.o],x[self.o])
        b,L=jump(2,y[self.i],x[self.o])
        assert b<=a+1e-13 and abs(E-L)<1e-12
        assert abs(a*a*E-formula(2,x[self.o]))<1e-17
        assert abs(E-(x*(self.B@x)).sum())<1e-13
        loss=float(((y*(self.A@y)).sum()-E*(1-b*b))/E)
        assert abs(loss)<1.e-10
        return dict(nodal=a,projected=b,weak=float(norm(r*self.mi)/norm(self.C@x)),
                    projectionCheck=loss)

def main():
    I,O=bodies()
    P=Transfer(I,O)
    n,m=P.i.shape
    record={"cells":n}
    for k in (1,2):
        A,C,B,sv,cross,_=square(k)
        rng=np.random.default_rng(18)
        rnd=rng.normal(size=(700,len(A),3))
        a,E=jump(k,rnd,rnd)
        assert abs(a*a*E-formula(k,rnd))<1e-12
        data=np.load("tube_fields.npz" if k==1 else "fields2.npz")
        rec=dict(localSingular=sv.tolist(),localSym=cross.tolist())
        for case in ["z","x"]:
            x=data[case]
            if k==1:
                assert np.max(np.abs(O.iface[:4000]-data["iface"]))<1e-9
                v=x[P.o[:,:4]]
                a,E=jump(1,v,v)
                assert abs(a*a*E-formula(1,v))<1e-17
                rec[case]=dict(nodal=a)
            else:
                rec[case]=P.evaluate(x)
        record[k]=rec
    print(record)
    Path("bridge.json").write_text(json.dumps(record,allow_nan=False)+"\n",encoding="utf8")

if __name__=="__main__":
    main()
```

</details>

<details>
<summary>mortar3.py</summary>

```python mortar3.py
"""Replace point ties by a roller-compatible L2 transfer and its exact transpose."""
from tube2 import *
from quadratic import Joined
from bridge import Transfer,jump
import time

class Linked(Joined):
    def __init__(self,I,O,Q):
        super().__init__(I,O)
        self.I,self.O,self.Q=I,O,Q
    def split(self,y):
        u=y[self.a]
        v=y[self.b]
        u[self.I.ids]=self.Q.pull(v[self.O.ids])
        return u,v
    def action(self,y):
        u,v=self.split(y)
        fi=self.I.action(u)
        fo=self.O.action(v)
        fo[self.O.ids]+=self.Q.push(fi[self.I.ids])
        fi[self.I.ids]=0.
        w=np.zeros_like(y)
        w[self.a]=fi
        w[self.b]+=fo
        return w

class MortarNet(Learned):
    def network(self,P,x,permutation=None):
        return super().network(P,P.T.pull(x),permutation)

class Interface:
    def __init__(self,I,O,T):
        self.T,self.O=T,O
        self.cloud=self.iface=I.iface
        self.edges=np.empty((0,2),int)
        self.flat=O.ids
        self.mass=T.A
        self.target=T.pull
    def neumann(self,t,initial=None):
        return self.O.solve(None,-self.T.push(self.mass@t),initial=initial,tol=3.e-10)[0]

class Blended(Transfer):
    def __init__(self,I,O,tau):
        self.tau=tau
        dist,self.q=cKDTree(I.iface).query(O.iface)
        self.r=np.argsort(self.q)
        super().__init__(I,O)
        assert dist.max()<1e-7 and np.array_equal(self.mi[self.q],self.mo)
        rng=np.random.default_rng(1437)
        u=rng.normal(size=I.iface.shape)
        x=rng.normal(size=O.iface.shape)
        assert abs((self.pull(x)*u).sum()-(x*self.push(u)).sum())<1.e-9
    def pull(self,x):
        return (1-self.tau)*super().pull(x)+self.tau*(x*self.mo)[self.r]
    def push(self,y):
        return (1-self.tau)*super().push(y)+self.tau*(y*self.mi)[self.q]
    def evaluate(self,x):
        y=self.pull(x)
        a,_=jump(2,x[self.o],x[self.o])
        b,_=jump(2,y[self.i],x[self.o])
        rate=float(np.sqrt((y*(self.A@y)).sum()/(x*(self.B@x)).sum()))
        assert rate>=self.tau/2-1e-11
        assert b<=a+1.e-10
        return dict(nodal=a,used=b,retained=rate)

def main(tau):
    files()
    label="mortar" if tau==0 else "blend"
    I,O=bodies()
    T=Transfer(I,O) if tau==0 else Blended(I,O,tau)
    J=Linked(I,O,T)
    J.configure()
    point=np.load("ref2.npz")
    guess=np.zeros_like(J.X)
    guess[J.a]=point["i"]
    guess[J.b]=point["o"]
    gen=np.random.default_rng(61)
    a,b=[gen.normal(size=J.X.shape)*J.free for _ in range(2)]
    assert abs((a*J.action(b)).sum()-(b*J.action(a)).sum())<1.e-10
    start=time.perf_counter()
    y,k,err=J.solve(None,initial=guess,tol=1.e-10)
    u,v=J.split(y)
    z=v[O.ids]
    assert np.array_equal(z,y[J.ids])
    fi=T.push(I.action(u)[I.ids])
    fo=O.action(v)[O.ids]*T.mo
    reference=float(norm(fi+fo)/norm(fi))
    assert reference<1.e-6
    print("reference",k,err,reference,relative(z,point["x"]),time.perf_counter()-start,flush=True)
    np.savez(label+"_ref.npz",i=u,o=v,x=z)
    net=MortarNet()
    P=Interface(I,O,T)
    align=net.features(P)
    d,t,B=net.network(P,z)
    rec=dict(share=tau,steps=k,reference=err,trueBalance=reference,alignment=align,
        relativeTraceToTie=relative(z,point["x"]),jump=T.evaluate(z),
        traceAtTruth=relative(d,T.pull(z)),reactionAtTruth=relative(T.push(T.A@t),fi))
    O.configure()
    hist,x,out,b,Z=iterate(net,P,z,.1,8,nsteps=80)
    rec.update(history=hist)
    if hist[-1][1]<1.e-7:
        I.configure(True)
        O.configure(True)
        ui,_,_=I.solve(T.pull(x),initial=u,tol=1.e-10)
        vo,_,_=O.solve(x,initial=b,tol=1.e-10)
        r=T.push(I.action(ui)[I.ids])+O.action(vo)[O.ids]*T.mo
        field=np.concatenate([net.outputs(net.basis(X),Z)[0] for X in np.array_split(I.X,128)])
        rec.update(balance=float(norm(r)/norm(fi)),innerField=relative(field,u),
                   outerField=relative(vo,v),mismatch=relative(out,T.pull(x)),
                   outerToTie=relative(x,np.load("fields2.npz")["x"]),finalJump=T.evaluate(x))
    print({k:v for k,v in rec.items() if k!="history"},flush=True)
    Path(label+"_results.json").write_text(json.dumps(rec,allow_nan=False)+"\n",encoding="utf8")

if __name__=="__main__":
    for tau in (0.,.125):
        main(tau)
```

</details>

<details>
<summary>order.py</summary>

```python order.py
"""Independent point-input checks and a paired FE witness for missing data."""
import json
from pathlib import Path
import numpy as np
from numpy.linalg import norm
from types import SimpleNamespace
from tube import files,Learned,relative,normal,mu,lam,rollers

def torch_check(net,P,x,d,t,dtype):
    import torch
    from torch.nn.functional import avg_pool1d,conv1d,silu
    torch.set_num_threads(1)
    def value(v):
        return torch.as_tensor(v,dtype=getattr(torch,dtype))
    X=value(np.column_stack([net.sensor,500*x[net.order]])).T[None]
    feat=[]
    for layers in net.branches:
        y=X
        for k,(A,b) in enumerate(layers[:3]):
            y=torch.tanh(conv1d(y,value(A).T[:,:,None],value(b)))
            if k<2:
                y=avg_pool1d(y,8,8)
        assert y.shape[-1]==245
        z=y.amax(dim=2)[0]
        for k,(A,b) in enumerate(layers[3:]):
            z=z@value(A)+value(b)
            if k<2:
                z=silu(z)
        feat.append(z)
    # Compare the full last layer and spatial autograd with the fused NumPy contraction.
    sample=np.arange(0,len(x),59)
    X=value(P.iface[sample]).requires_grad_()
    y=X-value([1,1,2])
    for k,(A,b) in enumerate(net.trunk):
        y=y@value(A)+value(b)
        if k<4:
            y=torch.tanh(y)
    u=y@torch.stack(feat,dim=1)/500
    D=torch.stack([torch.autograd.grad(u[:,j].sum(),X,retain_graph=True)[0]
                     for j in range(3)],dim=2)
    S=mu*(D+D.transpose(1,2))+lam*D.diagonal(dim1=1,dim2=2).sum(1)[:,None,None]*torch.eye(3,dtype=D.dtype)
    h=torch.einsum("pij,pj->pi",S,value(normal(P.iface[sample])))
    return [relative(u.detach().numpy(),d[sample]),relative(h.detach().numpy(),t[sample])]

def test():
    files()
    net=Learned()
    q=np.load("fields2.npz")
    x=q["z"]
    P=SimpleNamespace(iface=q["iface"],cloud=q["iface"],edges=np.empty((0,2),int))
    net.features(P)
    d,t,Z=net.network(P,x)
    rec={k:torch_check(net,P,x,d,t,k) for k in ["float64","float32"]}
    assert max(rec["float64"])<1e-10 and max(rec["float32"])<.002
    rng=np.random.default_rng(727)
    n=len(x)
    r=64*(n//64)
    def group(m):
        return np.r_[rng.permutation(np.arange(r).reshape(-1,m)).ravel(),np.arange(r,n)]
    perms={"within8":np.r_[rng.permuted(np.arange(r).reshape(-1,8),axis=1).ravel(),np.arange(r,n)],
           "block64":group(64),"block8":group(8),"retained":group(1),"full":rng.permutation(n)}
    rec["permutations"]={}
    for name,p in perms.items():
        assert np.array_equal(np.sort(p),np.arange(n))
        a,b,c=net.network(P,x,p)
        rec["permutations"][name]=[relative(a,d),relative(b,t),relative(c,Z)]
        if name in {"within8","block64"}:
            assert max(rec["permutations"][name])<1e-10
    tail=net.order[r:]
    a=np.zeros_like(x)
    a[tail]=rng.normal(size=(len(tail),3))
    a[rollers(P.iface)]=0
    a*=.01*norm(x)/norm(a)
    for s in [-1,1]:
        u,v,w=net.network(P,x+s*a)
        assert all(np.array_equal(l,g) for l,g in zip((u,v,w),(d,t,Z)))
    rec.update(omitted=len(tail),free=int(np.count_nonzero(a)),perturb=float(norm(a)/norm(x)))
    print(rec)
    np.savez("omission.npz",a=a,tail=tail)
    Path("order.json").write_text(json.dumps(rec,allow_nan=False)+"\n",encoding="utf8")

if __name__=="__main__":
    test()
```

</details>

<details>
<summary>omission.py</summary>

```python omission.py
"""One extra homogeneous P2 solve suffices by linearity."""
from quadratic import *
from tube import files
from scipy.spatial import cKDTree
from pathlib import Path
import json

files()
X,T,_=read(path/inner)
I=Solid(X,T)
data=np.load("fields2.npz")
a=np.load("omission.npz")["a"]
x=data["z"]
d,q=cKDTree(I.iface).query(data["iface"])
assert d.max()<2.e-6 and len(np.unique(q))==len(x)
I.known[:]=0.
I.configure(True)
u,steps,err=I.solve(a[np.argsort(q)],tol=1e-10)
f=I.action(u)[I.ids[q]]*(~I.zero[I.ids[q]])
trial=data["truth"]
assert abs((a*f).sum()-(u*I.action(u)).sum())<1.e-9*norm(a)*norm(f)
rec=dict(pcg=steps,residual=err,relativeReaction=float(norm(f)/norm(trial)),
         relativeInnerField=float(norm(u)/norm(data["u"])),
         work=float((a*f).sum()),response=float(norm(f)),reference=float(norm(trial)))
assert rec["work"]>0
print(rec)
Path("omission.json").write_text(json.dumps(rec,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>restart.py</summary>

```python restart.py
"""Use neural and coarse FE fields only as starting vectors for the tied P2 solve."""
from quadratic import *
from tube import Learned,files,relative
from tube2 import Port
from pathlib import Path
import json

def main():
    files()
    I,O=bodies()
    J=Joined(I,O)
    J.configure()
    point=np.load("ref2.npz")
    D=np.load("fields2.npz")
    truth=np.zeros_like(J.X)
    truth[J.a]=point["i"]
    truth[J.b]=point["o"]
    denom=(truth*J.action(truth)).sum()
    assert denom>0
    P=Port(O)
    model=Learned()
    model.features(P)
    x=D["x"]
    _,traction,Z=model.network(P,x)
    O.configure()
    ext=P.neumann(traction)
    assert relative(ext[O.ids],x)<2.e-7
    # Use only the last NO prediction, the network-driven exterior and imposed data.
    # In particular, neither Dirichlet postchecks nor the P2 reference initialize CG.
    net=np.zeros_like(J.X)
    net[J.a]=D["pred"]
    net[J.b]=ext
    net[J.ids]=x
    check=model.outputs(model.basis(I.X[::53]),Z)[0]
    assert relative(check,D["pred"][::53])<1e-10
    low=np.load("tube_fields.npz")
    assert np.max(abs(low["Y"]-I.X[:I.n]))<1e-9
    assert np.max(abs(low["iface"]-O.iface[:len(low["iface"])]))<1e-9
    coarse=np.zeros_like(J.X)
    for solid,block,y in [(I,J.a,low["u"]),(O,J.b,low["outerTrue"].reshape(-1,3))]:
        coarse[block[:solid.n]]=y
        coarse[block[solid.n:]]=solid.P@y
    # The two P1 diagonal averages can differ. Use the exterior interpolation at shared nodes.
    def stats(y):
        h=y-truth
        err=float(np.sqrt(max(0.,(h*J.action(h)).sum()/denom)))
        return dict(trace=relative(y[J.ids],point["x"]),energy=err)
    rec={}
    for mode,Y in [("zero",np.zeros_like(truth)),("network",net),("coarse",coarse)]:
        y=J.known+J.free*Y
        u,steps,res=J.solve(None,initial=y,tol=1.e-10)
        a,b=J.a,J.b
        R=np.zeros_like(J.X)
        R[a]=I.action(u[a])
        R[b]+=O.action(u[b])
        bnorm=norm(I.action(point["i"])[I.ids]*(~I.zero[I.ids]))
        joint=norm(R[J.ids]*(~O.zero[O.ids]))/bnorm
        rec[mode]=dict(steps=steps,residual=res,initial=stats(y),final=stats(u),balance=float(joint))
        assert rec[mode]["final"]["energy"]<1.e-6 and joint<1.e-6
        print(mode,rec[mode],flush=True)
    Path("restart.json").write_text(json.dumps(rec,allow_nan=False)+"\n",encoding="utf8")

if __name__=="__main__":
    main()
```

</details>

<details>
<summary>symbolic.py</summary>

```python symbolic.py
"""Independent rational P2 calculation using affine barycentric coordinates."""
from pathlib import Path
import json,math
import sympy as s

x,y=s.symbols("x y")
def functional(f):
    p=s.Poly(f,x,y)
    return sum(t*s.Rational(2*math.factorial(i)*math.factorial(j),math.factorial(i+j+2))
               for (i,j),t in p.terms())

def phi(l):
    a,b,c=l
    return [i*(2*i-1) for i in l]+[4*a*b,4*b*c,4*c*a]

def mass(A,B):
    return s.Matrix(len(A),len(B),lambda i,j:functional(A[i]*B[j]))
L=[1-x-y,x,y]
M=mass(phi(L),phi(L))
assert M*180==s.Matrix([[6,-1,-1,0,-4,0],[-1,6,-1,0,0,-4],[-1,-1,6,-4,0,0],
      [0,0,-4,32,16,16],[-4,0,0,16,32,16],[0,-4,0,16,16,32]])

def cell_basis(V,X):
    A=s.Matrix([P[i] for i in V]).row_join(s.ones(3,1))
    coeff=[*phi(list(s.Matrix([[X[0],X[1],1]])*A.inv()))]
    B=[s.S.Zero]*9
    for i,r in enumerate(V):
        B[r]=coeff[i]
        b,c=P[r],P[V[(i+1)%3]]
        mid=tuple((s.Integer(k)+j)/2 for k,j in zip(b,c))
        B[P.index(mid)]=coeff[3+i]
    return B

H=s.Rational(1,2)
P=[(0,0),(1,0),(1,1),(0,1),(H,0),(1,H),(H,1),(0,H),(H,H)]
A,B,C=(s.zeros(9) for _ in range(3))
for j in range(4):
    X=s.Matrix([L])*s.Matrix([P[j],P[(j+1)%4],P[8]])
    U=cell_basis([0,1,2] if j<2 else [2,3,0],X)
    V=cell_basis([1,2,3] if j in (1,2) else [3,0,1],X)
    A+=mass(U,U)/4
    B+=mass(V,V)/4
    C+=mass(U,V)/4
assert A.is_positive_definite and B.is_positive_definite
assert ((C+C.T)/2).is_positive_semidefinite and (4*A-B).is_positive_definite
assert (B.inv()*C.T*A.inv()*C).eigenvals()=={1:6,s.Rational(1,16):1,s.Rational(3,8):2}
assert (C+C.T).rank()==8 and C.det()!=0
u,v=s.symbols("u v")
w=s.Matrix([u,u,v,v,-u/2,-(u+v)/4,-v/2,-(u+v)/4,(u+v)/2])
D=s.simplify((C*w-s.Matrix([-u,u,-v,v,0,0,0,0,0])/60)/(v-u))
R=A.inv()*D
assert 32*R==s.Matrix([-12,0,12,0,7,-11,-7,11,0])
assert (D.T*R)[0]==s.Rational(17,960)
assert s.expand((w.T*B*w)[0])==u**2/12+u*v/30+v**2/12
N,j=s.symbols("N j",integer=True,positive=True)
a=lambda j:j*(N-j)
trial=s.summation((w.T*B*w)[0].subs({u:a(j),v:a(j+1)}),(j,0,N-1))
inc=s.summation((a(j+1)-a(j))**2,(j,0,N-1))
assert s.factor(inc*(D.T*R)[0]/trial)==s.Rational(85,16)/(6*N**2+1)
payload={}
for name,m in [("left",A),("right",B),("cross",C)]:
    assert all(z.is_Integer for z in 720*m)
    payload[name]=[[int(z) for z in row] for row in (720*m).tolist()]
Path("rational.json").write_text(json.dumps(payload)+"\n",encoding="utf8")
print("Exact integrals, cross signature, Riesz vector, ratio and mass comparisons checked.")
```

</details>

<details>
<summary>waves.py</summary>

```python waves.py
"""Audit opposite diagonals on refined rectangular grids and the actual tube node layout."""
from pathlib import Path
import json
import numpy as np
from numpy.linalg import norm
import scipy.sparse as sp
from scipy.sparse.linalg import splu

abc=json.loads(Path("rational.json").read_bytes())
A,B,C=[np.asarray(abc[k],float)/720 for k in ("left","right","cross")]
shares=(0.,1/32,1/8,1/2,1.)

def grid(l,n):
    g=np.arange((2*l+1)*(2*n+1)).reshape(2*l+1,2*n+1)
    q=np.stack([g[:-1:2,:-1:2],g[2::2,:-1:2],g[2::2,2::2],g[:-1:2,2::2],
        g[1::2,:-1:2],g[2::2,1::2],g[1::2,2::2],g[:-1:2,1::2],g[1::2,1::2]],axis=2)
    t=q.reshape(-1,9)
    def scatter(M):
        return sp.coo_matrix((np.broadcast_to(M,(len(t),9,9)).ravel(),
          (t.repeat(9,axis=1).ravel(),np.tile(t,(1,9)).ravel())),shape=(g.size,g.size)).tocsr()
    return g,scatter(A),scatter(B),scatter(C)

def wave(g):
    x,y=np.indices(g.shape)
    n=(g.shape[1]-1)//2
    a=lambda j:j*(n-j)
    v=(a(y//2)+a((y+1)//2))/2*np.where((x+y)%2==0,1.,-.5)
    assert np.all(v[:,[0,-1]]==0)
    return v.ravel()

def measure(g,H,J,F,mask,q,calc_loss=True):
    assert np.max(abs(q[~mask]),initial=0)<1e-12
    adj=splu(H[mask][:,mask].tocsc())
    z=np.zeros_like(q)
    z[mask]=adj.solve((F@q)[mask])
    assert norm((H@z-F@q)[mask])<1.e-10*norm(J@q)
    den=q@(J@q)
    assert den>0
    p=[]
    for t in shares:
        y=z+t*(q-z)
        rate=np.sqrt(y@(H@y)/den)
        assert rate>=t/2-1e-12
        diff=(q-z)@(H@(q-z))/den
        if calc_loss:
            loss=(den+y@(H@y)-2*y@(F@q))/den
            assert abs(loss-(1-z@(H@z)/den+t*t*diff))<1.e-11
        p.append(float(rate))
    return p

def sequence():
    rows=[]
    for n in (2,4,8,12,16,24,32,48,64,79):
        l=max(round(n*49/79),1)
        g,H,J,F=grid(l,n)
        q=wave(g)
        den=q@(J@q)
        assert abs(den-l*n*(n-1)*(n+1)*(6*n*n+1)/900)<1.e-10*den
        interior=np.ones(g.shape,bool)
        interior[:,[0,-1]]=False
        free=measure(g,H,J,F,np.ones(g.size,bool),q)
        fixed=measure(g,H,J,F,interior.ravel(),q)
        upper=np.sqrt(85/(16*(6*n*n+1)))
        assert fixed[0]<=free[0]+1e-10 and free[0]<=upper<1/n
        rows.append(dict(l=l,n=n,upper=upper,allTests=free,clamped=fixed))
        print(l,n,round(upper,7),round(free[0],7),round(fixed[0],7),flush=True)
    return rows

def tube():
    g,H,J,F=grid(49,79)
    d=np.load("fields2.npz")
    x,y,z=d["iface"].T
    ix=np.rint(196*np.arctan2(y,x)/np.pi).astype(int)
    iy=np.rint(158*z/4).astype(int)
    order=np.argsort(g[ix,iy])
    assert np.array_equal(np.sort(g[ix,iy]),np.arange(g.size))
    X=d["iface"][order]
    mask=~((np.abs(X)<1e-8)|((abs(X-4)<1e-8)&np.array([False,False,True])))
    i,j=np.indices(g.shape)
    oscillatory=np.where((i+j)%2==0,1.,-.5).ravel()
    modes=[]
    for k in range(3):
        v=oscillatory*(X[:,k]/2 if k<2 else np.sin(np.pi*X[:,k]/4))
        v[~mask[:,k]]=0
        modes.append(measure(g,H,J,F,mask[:,k],v))
    jumps={}
    for name in ["z","x"]:
        V=d[name][order]
        den=np.sum(V*(J@V))
        Y=np.zeros_like(V)
        for k in range(3):
            m=mask[:,k]
            Y[m,k]=splu(H[m][:,m].tocsc()).solve((F@V[:,k])[m])
        p=np.load("fields2.npz")[name][order]
        assert np.max(abs(p[~mask]))<1e-12
        loss=(den-np.sum(Y*(H@Y)))/den
        defect=np.sum((V-Y)*(H@(V-Y)))/den
        assert loss>0
        jumps[name]=[float(np.sqrt(loss+t*t*defect)) for t in shares]
    return dict(modes=modes,jumps=jumps)

if __name__=="__main__":
    data=dict(shares=shares,rows=sequence(),tube=tube())
    print(data["tube"])
    Path("waves.json").write_text(json.dumps(data,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>section.py</summary>

```python section.py
"""Locate a true z=2 cut in the two original tetrahedral meshes and evaluate P2 shapes."""
from tube import np,norm,cKDTree,inner,outer,read,path,files

def cut(name,P,y,z):
    x,c,_=read(path/name)
    n=len(x)
    pairs=np.array([[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]])
    g=c[:,pairs]
    edges=np.minimum(g[:,:,0],g[:,:,1])*n+np.maximum(g[:,:,0],g[:,:,1])
    _,e=np.unique(edges.ravel(),return_inverse=True)
    ids=np.column_stack([c,n+e.reshape(-1,6)])
    assert ids.max()+1==len(y)==len(z)
    K=x[c]
    keep=(K[:,:,2].min(1)<=2)&(K[:,:,2].max(1)>=2)
    K,ids=K[keep],ids[keep]
    tree=cKDTree(K.mean(axis=1))
    D=np.linalg.inv(K[:,1:]-K[:,:1])
    loc=np.full(len(P),-1)
    weights=np.zeros((len(P),10))
    for k in [8,48,200]:
        remaining=np.flatnonzero(loc<0)
        if not len(remaining):
            break
        for idx in np.array_split(remaining,(len(remaining)+511)//512):
            d,t=tree.query(P[idx],k=k)
            V=np.einsum("pki,pkij->pkj",P[idx,None,:]-K[t,0,:],D[t])
            ll=np.concatenate([1-V.sum(axis=2,keepdims=True),V],axis=2)
            a=np.argmax(ll.min(2),axis=1)
            L=ll[np.arange(len(idx)),a]
            both=L.min(1)>=-1e-8
            it=idx[both]
            loc[it]=t[np.arange(len(idx)),a][both]
            b=L[both]
            weights[it]=np.column_stack([b*(2*b-1),4*np.prod(b[:,pairs],axis=2)])
    assert np.all(loc>=0),int(sum(loc<0))
    assert abs(weights.sum(axis=1)-1).max()<1.e-10
    K0=K[loc]
    flat=np.concatenate([K0,K0[:,pairs].mean(2)],axis=1)
    assert abs(np.einsum("ij,ijk->ik",weights,flat)-P).max()<1.e-9
    def apply(u):
        return np.einsum("ij,ijk->ik",weights,u[ids[loc]])
    return apply(y),apply(z)

def main():
    files()
    d=np.load("fields2.npz")
    nr=85
    theta=np.linspace(0,np.pi/2,181)
    result={}
    # Keep a small positive offset from all faceted walls. No cross-interface smoothing.
    for k,(lo,hi,name,truth,out) in enumerate([(1.003,1.997,inner,"u","pred"),
            (2.003,3.985,outer,"outerTrue","outer")]):
        radius=np.linspace(lo,hi,nr)
        r,t=np.meshgrid(radius,theta)
        x,y=r*np.cos(t),r*np.sin(t)
        p=np.column_stack([x.ravel(),y.ravel(),np.full(x.size,2.)])
        a,b=cut(name,p,d[truth],d[out])
        F=np.stack([norm(a,axis=1),norm(b,axis=1),norm(b-a,axis=1)],axis=1)
        print(name,len(p),F.max(axis=0))
        result[str(k)]=np.stack([x,y,*[v.reshape(x.shape) for v in F.T]])
    np.savez("section.npz",**result)
if __name__=="__main__":
    main()
```

</details>

<details>
<summary>style.py</summary>

```python style.py
"""Shared publication settings. All curves and fields are read from generated results."""
from pathlib import Path
import json,re
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.lines import Line2D
from matplotlib.ticker import NullLocator,LogFormatterMathtext
from matplotlib.colors import LinearSegmentedColormap,BoundaryNorm
ink,teal,rust,blue,gray,gold="#17344b","#007365","#b4411d","#315c9b","#607488","#c98927"
mpl.rcParams.update({"font.family":"serif","font.serif":["Times New Roman","Liberation Serif","DejaVu Serif"],
    "mathtext.fontset":"stix","font.size":9,"axes.titlesize":9.4,"axes.linewidth":.65,
    "xtick.labelsize":8.25,"ytick.labelsize":8.25,"svg.hashsalt":"ddm-refinement-42",
    "svg.fonttype":"path","text.color":ink,"axes.edgecolor":ink,"axes.labelcolor":ink,
    "xtick.color":ink,"ytick.color":ink,"legend.frameon":False,"axes.unicode_minus":True})
def load(name):
    return json.loads(Path(name+".json").read_bytes())

def finish(fig,name):
    # Keep axes and headings black. Explicitly tagged data labels follow their series.
    for pane in fig.axes:
        pane.tick_params(axis="both", which="both", colors="black")
        for spine in pane.spines.values():
            spine.set_edgecolor("black")
    for text in fig.findobj(mpl.text.Text):
        if (text.get_gid() or "").startswith("data-label-"):
            continue
        if mpl.colors.to_hex(text.get_color()) != "#ffffff":
            text.set_color("black")
    fig.savefig(name+".svg",metadata={"Date":None})
    f=Path(name+".svg")
    # Round vector coordinates to 0.001 pt for a compact inline GitHub figure.
    def frac(m):
        return re.sub(r"(-?\d+\.\d{4,})",lambda a:format(float(a[0]),".3f").rstrip("0").rstrip("."),m[0])
    t=re.sub(r'\bd="[^"]+"',frac,f.read_text(encoding="utf8"))
    f.write_bytes(t.encode())
    fig.savefig(name+".png",dpi=600)
    fig.savefig(name+"-check.png",dpi=154)
    plt.close(fig)
    print(name,f.stat().st_size,flush=True)

def ax(fig,box,label,title,log=False,y=1.09):
    a=fig.add_axes(box)
    a.set_axisbelow(True)
    a.grid(axis="y",lw=.46,color="#c2d0d9",alpha=.7)
    a.spines[["top","right"]].set_visible(False)
    a.tick_params(width=.65,length=2.6,pad=2.5)
    a.text(.5,y,r"$\mathbf{("+label+r")}$  "+title,transform=a.transAxes,
           fontsize=9.7,ha="center",va="bottom")
    if log:
        a.set_yscale("log")
        a.yaxis.set_major_formatter(LogFormatterMathtext())
        a.yaxis.set_minor_locator(NullLocator())
    return a

def key(fig,handles,y,n,cent=.5,sz=8.5,space=1.7):
    fig.legend(handles=handles,ncol=n,loc="center",bbox_to_anchor=(cent,y),
        fontsize=sz,handlelength=2.5,columnspacing=space,borderaxespad=0,handletextpad=.55)
def scale(fig,box,cmap,levels,ticks,caption):
    bar=fig.add_axes(box)
    sm=mpl.cm.ScalarMappable(norm=BoundaryNorm(levels,cmap.N),cmap=cmap)
    cb=fig.colorbar(sm,cax=bar,orientation="horizontal",ticks=ticks)
    cb.outline.set_linewidth(.45)
    cb.ax.tick_params(labelsize=8,width=.6,length=2.2,pad=1.7)
    cb.ax.minorticks_off()
    cb.set_label(caption,size=8.8,labelpad=2.2)
```

</details>

<details>
<summary>strip_plot.py</summary>

```python strip_plot.py
from style import *
from mesh import Testbed
from matplotlib.tri import Triangulation

def triangulation(a):
    ids=a.ids
    x=ids[:-1,:-1].ravel()
    y,z,w=x+1,x+a.m+1,x+a.m+2
    tri=np.vstack([np.stack([x,y,w],axis=1),np.stack([x,w,z],axis=1)])
    return Triangulation(a.points[:,0]+a.i,a.points[:,1],tri)

def fields():
    sol=load("coupling")["32"]
    p=Testbed(32)
    data=sol["cases"][0]["617"]
    z,u=p.monolithic(p.load())
    assert np.allclose(z,sol["picture"]["z"],atol=1.e-10)
    fig=plt.figure(figsize=(7.55,5.85))
    cmap=LinearSegmentedColormap.from_list("signed",["#154276","#3386ad","#a1d5df",
          "#fbfbf7","#f7c893","#d66c37","#852135"]).resampled(20)
    cuts=np.linspace(-.16,.16,21)
    names=["Uncondensed finite elements","Residual-only hybrid","Guarded hybrid with fallback"]
    for j,case in enumerate(["truth","balanced","guard"]):
        a=ax(fig,[.058,.762-j*.274,.421,.167],"abc"[j],names[j],y=1.10)
        a.grid(False)
        a.set_aspect("equal")
        a.spines[["top","right"]].set_visible(True)
        a.set(xticks=[0,1,2,3],yticks=[0,.5,1],xlim=(0,3),ylim=(0,1))
        a.tick_params(axis="x",labelbottom=j==2)
        a.set_ylabel("$y$",rotation=0,labelpad=5)
        if j==2:
            a.set_xlabel("$x$",labelpad=-.5)
        x=z if j==0 else np.array(data[case]["x"])
        for k,w in enumerate(p.parts):
            U=u[k] if j==0 else np.array(data[case]["u"]) if k==1 else w.A@x
            val=w.nodal(x,U)
            assert np.max(abs(val))<cuts[-1]
            a.tricontourf(triangulation(w),val.ravel(),levels=cuts,cmap=cmap)
        for cut in [1,2]:
            a.axvline(cut,color=ink,ls="--",lw=.65)
    scale(fig,[.077,.095,.379,.015],cmap,cuts,[-.16,-.08,0,.08,.16],r"Antiplane displacement")
    a=ax(fig,[.601,.67,.358,.25],"d","Equilibrated force residual",True)
    b=ax(fig,[.601,.268,.358,.25],"e","Full strain error",True)
    handles=[]
    for k,c,m,label in [("balanced",rust,"s","Residual only"),("guard",teal,"o","Guarded")]:
        j0=0 if k=="balanced" else 1
        hist=data[k]["history"]
        for g,v in [(a,"residual"),(b,"H")]:
            h,=g.plot([t["j"] for t in hist],[t[v] for t in hist],marker=m,ms=3.5,
                     markevery=(j0,2),color=c,mfc="white",mew=.9,lw=1.3,label=label)
        handles.append(h)
    for g in [a,b]:
        g.set(ylim=(1.e-7,2.2),xlim=(-.4,20.6),xticks=np.arange(0,21,4),
              yticks=[1,1e-2,1e-4,1e-6])
        g.axhline(1e-6,color=gray,lw=.8,ls=":",zorder=0)
        g.set_xlabel("Interface updates",labelpad=1.4)
    b.text(14,.088,"0.0395",ha="center",color=rust,size=8.4,gid="data-label-strain")
    a.set_ylabel(r"Relative residual",labelpad=2)
    b.set_ylabel(r"Relative strain error",labelpad=2)
    key(fig,handles,.117,2,.779,8.6,1.05)
    finish(fig,"strips")

def cost():
    fig=plt.figure(figsize=(7.55,3.18))
    a=ax(fig,[.084,.247,.326,.606],"a","Unseen traces at each mesh size",True,y=1.081)
    n=np.array([4,8,12,16,24,32])
    handles=[]
    for typ,c,m,label in [("smooth",teal,"o","Smooth"),("rough",rust,"s","Oscillatory")]:
        scores=np.array([[load("training-"+str(seed))["heldout"][str(k)+"-"+typ]["median"]
                          for k in n] for seed in [617,911,1217]])
        a.fill_between(n,scores.min(0),scores.max(0),color=c,alpha=.2,lw=0)
        h,=a.plot(n,np.median(scores,axis=0),lw=1.25,c=c,marker=m,ms=4,mfc="white",label=label)
        handles.append(h)
    a.set(xticks=n,ylim=(.013,4.2),xlabel="Middle strip intervals")
    a.set_yticks([.02,.05,.1,.25,.5,1,2],["2%","5%","10%","25%","50%","100%","200%"])
    a.set_ylabel("Median relative strain error",labelpad=3)
    a.axhline(1,ls=":",lw=.86,color=gray)
    key(fig,handles,.044,2,.25,8.3,1.4)
    b=ax(fig,[.637,.247,.331,.606],"b","All 96 learned starts",y=1.081)
    b.grid(False)
    d=load("iqn")
    methods=["fixed","guard","clip","post","free"]
    rows=[[i for i in (load("posterior") if m=="post" else d)
           if i["policy"]=="increment" and (m=="post" or i["strategy"]==m)] for m in methods]
    assert all(len(row)==96 for row in rows)
    checks=np.array([sum(i["checks"] for i in t) for t in rows])
    steps=np.array([sum(i["updates"] for i in t) for t in rows])
    w=np.arange(len(rows))
    b.barh(w+.17,checks,color="#83b4ba",height=.31)
    b.barh(w-.17,steps,color=blue,height=.29)
    for j,(t,v) in enumerate(zip(steps,checks)):
        b.text(t+90,j-.17,f"{t:,}",ha="left",va="center",size=7.7,color=blue,
               gid=f"data-label-updates-{j}")
        b.text(v+90,j+.17,f"{v:,}",ha="left",va="center",size=8.2)
    b.set_yticks(w,["Fixed step","Prior test","Clipped","Recheck","Free IQN"])
    b.tick_params(axis="y",length=0,pad=4)
    b.set(xlim=(0,6480),xticks=[0,2000,4000,6000],xlabel="Cumulative count")
    b.invert_yaxis()
    key(fig,[Line2D([],[],lw=5,c=c,label=t) for c,t in [(blue,"Updates"),("#83b4ba","Checks")]],
        .044,2,.80,8.3,1.4)
    finish(fig,"effort")
if __name__=="__main__":
    fields()
    cost()
```

</details>

<details>
<summary>wave_plot.py</summary>

```python wave_plot.py
from style import *

def mode_figure():
    d=load("waves")
    fig=plt.figure(figsize=(7.55,5.7))
    for j,title in enumerate(["Inner trace, diagonal $ac$","Outer trace, diagonal $bd$"]):
        a=ax(fig,[.093+.501*j,.616,.324,.31],"ab"[j],title,y=1.05)
        a.set_axis_off()
        a.set(xlim=(-.24,1.24),ylim=(-.19,1.13))
        a.set_aspect("equal")
        # The local wave with equal adjacent row amplitudes.
        # Exact contour bands for 1-6d(1-d), d the distance in diagonal coordinates.
        palette=LinearSegmentedColormap.from_list("wave",[(0,"#cb5b2c"),(1/3,"#fffaf3"),(1,"#157e8c")])
        breaks=np.linspace(-.5,1,22)
        offsets=(1-np.sqrt(1-(1-breaks)*2/3))/2
        offsets=np.unique(np.r_[offsets,1-offsets])
        for lo,hi in zip(offsets[:-1],offsets[1:]):
            m=(lo+hi)/2
            color=palette((1.5-6*m*(1-m))/1.5)
            for flip in [False,True]:
                X,Y=np.array([lo,1,1,hi]),np.array([0,1-lo,1-hi,0])
                if flip:
                    X,Y=Y,X
                a.fill(X,1-Y if j else Y,facecolor=color,edgecolor=color,lw=.16)
        a.plot([0,1],[j,1-j],lw=.8,color=ink)
        a.scatter([0,1,1,0,.5],[0,0,1,1,.5],s=31,color=teal,edgecolors="white",lw=.8,zorder=5)
        a.scatter([.5,1,.5,0],[0,.5,1,.5],s=32,marker="s",color=rust,edgecolors="white",lw=.8,zorder=5)
        for X,Y,k in [(-.1,0,"a"),(1.1,0,"b"),(1.1,1,"c"),(-.1,1,"d")]:
            a.text(X,Y,"$"+k+"$",ha="center",va="center",size=9.4)
    markers=[Line2D([],[],marker=m,ls="None",color=c,ms=6,label=t) for m,c,t in
             [("o",teal,"Corner and centre nodes  $+1$"),("s",rust,"Side midpoints  $-1/2$")]]
    key(fig,markers,.593,2,space=2.6)
    a=ax(fig,[.098,.152,.355,.304],"c","An axial wave under refinement",True)
    b=ax(fig,[.597,.152,.357,.304],"d","Adding a nodal component",True)
    rows=d["rows"]
    n=[j["n"] for j in rows]
    a.set_xscale("log",base=2)
    a.plot(n,[j["upper"] for j in rows],ls="--",lw=1.1,color=gray)
    a.text(39,.043,r"Lean upper bound",rotation=-20,ha="center",size=8.2,color=gray)
    handles=[]
    for k,c,m,lab in [("allTests",blue,"o","Unrestricted tests"),("clamped",rust,"s","Zero end traces")]:
        p,=a.plot(n,[j[k][0] for j in rows],lw=1.35,c=c,marker=m,ms=3.5,mec=c,mfc="white",label=lab)
        handles.append(p)
    a.set(xlabel="Axial cells",ylabel="Projection norm ratio",ylim=(7e-4,1.1))
    a.set_xticks([2,4,8,16,32,64],["2","4","8","16","32","64"])
    a.set_yticks([1e-3,1e-2,1e-1,1])
    key(fig,handles,.035,2,.277,8.2,1.15)
    handles=[]
    for k,c,m,lab in [(0,rust,"s","Projection"),(2,teal,"o","1/8 nodal share")]:
        p,=b.plot(n,[j["clamped"][k] for j in rows],lw=1.4,c=c,marker=m,ms=3.6,mec=c,mfc="white",label=lab)
        handles.append(p)
    b.axhline(1/16,lw=.95,c=gray,ls="--")
    b.text(39,.035,r"Lower bound for $t=1/8$",ha="center",color=gray,size=8.2)
    b.set(xlabel="Axial cells",ylabel="Transfer norm ratio",ylim=(7e-4,1.1))
    b.set_yticks([1e-3,1e-2,1e-1,1])
    b.set(xticks=[2,16,32,48,64,79])
    key(fig,handles,.035,2,.771,8.2,1.0)
    finish(fig,"crossed")
if __name__=="__main__":
    mode_figure()
```

</details>

<details>
<summary>tube_plot.py</summary>

```python tube_plot.py
from style import *

def tube_figure():
    data=np.load("section.npz")
    fig=plt.figure(figsize=(7.55,5.55))
    levels=np.linspace(0,24,17)
    err=np.linspace(0,.18,13)
    C=mpl.colormaps["viridis"].resampled(len(levels)-1)
    D=mpl.colormaps["magma_r"].resampled(len(err)-1)
    for j,title in enumerate(["Tied FE reference","FE–DeepONet","Pointwise error"]):
        a=ax(fig,[.065+.327*j,.628,.242,.302],"abc"[j],title,y=1.045)
        a.set_aspect("equal")
        a.grid(False)
        a.set(xlim=(0,4.08),ylim=(0,4.08),xticks=[0,1,2,3,4],yticks=[0,1,2,3,4])
        a.set_xlabel("$x$",labelpad=-1)
        a.set_ylabel("$y$",labelpad=1)
        for k in ["0","1"]:
            x,y,U,V,E=data[k]
            z=[U,V,E][j]*1.e3
            breaks=levels if j<2 else err
            assert z.max()<breaks[-1]
            a.contourf(x,y,z,levels=breaks,cmap=C if j<2 else D,antialiased=False)
        t=np.linspace(0,np.pi/2,160)
        for radius in [1,2,4]:
            a.plot(radius*np.cos(t),radius*np.sin(t),lw=.65,ls="--" if radius==2 else "-",
                   color="white" if radius==2 else ink)
        a.text(.40,.22,r"$z=2$",ha="center",fontsize=7.3,color=gray)
    scale(fig,[.111,.537,.475,.016],C,levels,[0,6,12,18,24],r"Displacement magnitude")
    scale(fig,[.726,.537,.22,.016],D,err,[0,.06,.12,.18],r"Difference magnitude")
    ref=load("quad_results")["runs"]
    a=ax(fig,[.097,.166,.355,.214],"d","Fixed-point residual",True,y=1.088)
    b=ax(fig,[.598,.166,.355,.214],"e","Interface displacement error",True,y=1.088)
    handles=[]
    for name,col,sty,lab in [("0.100-0",blue,"-","Relaxation"),("0.100-8",rust,"--","IQN–ILS, depth 8")]:
        h=np.array(ref[name]["history"])
        for i,g in enumerate([a,b]):
            p,=g.plot(h[:,0],h[:,1+i],lw=1.4,ls=sty,color=col,label=lab)
            g.plot(*h[-1,[0,1+i]],marker="o",ms=3.9,mec=col,mfc="white",mew=1)
        handles.append(p)
    for g in [a,b]:
        g.set(xlim=(-2,123),xticks=np.arange(0,121,20))
        g.set_xlabel("Interface updates",labelpad=1.7)
    a.set(ylim=(2e-8,8),yticks=[1e-7,1e-5,1e-3,1e-1,1e1])
    a.set_ylabel(r"Relative residual",labelpad=1.7)
    a.axhline(1.e-7,color=gray,lw=.75,ls=":",zorder=0)
    b.set(ylim=(.009,1.65),yticks=[.01,.03,.1,.3,1])
    b.set_yticklabels(["1%","3%","10%","30%","100%"])
    b.set_ylabel(r"Relative trace error",labelpad=1.7)
    b.text(76,.034,"2.09% at both exits",ha="center",size=8.3,color=ink)
    key(fig,handles,.037,2)
    finish(fig,"tube")
if __name__=="__main__":
    tube_figure()
```

</details>

<details>
<summary>materials.py</summary>

```python materials.py
"""All three subdomains nonlinear, or a separate nonsymmetric linear test."""
from pathlib import Path
import json
import scipy.sparse as sp
from scipy.sparse.linalg import spsolve
from learn import load
from coupled import Testbed,case_load,np,norm

def law(a,k,kind,tangent=False):
    d=k.reshape(-1,2)
    if kind=="skew":
        J=np.array([[2.,-1.],[1.,2.]])
        if a.i==1:
            J=J.T
        return (d@J.T).ravel(),sp.kron(sp.eye(len(d)),J,format="csr") if tangent else None
    assert kind=="radial"
    # Euclidean saturation acts on the unweighted strain. k carries sqrt(area).
    bound=[.07,.18,.29][a.i]/(a.m*np.sqrt(2))
    size=norm(d,axis=1)
    r=bound/np.maximum(bound,size)
    p=((1+2*r[:,None])*d).ravel()
    if not tangent:
        return p,None
    unit=d/np.maximum(bound,size)[:,None]
    outer=unit[:,:,None]*unit[:,None,:]
    I=np.broadcast_to(np.eye(2),(len(d),2,2))
    D=I+2*r[:,None,None]*(I-(size>bound)[:,None,None]*outer)
    assert np.linalg.eigvalsh(D).min()>.999999
    return p,sp.bsr_matrix((D,np.arange(len(d)),np.arange(len(d)+1)),shape=(len(k),len(k))).tocsr()

def reference(p,f,kind):
    a=p.parts
    G=sp.block_diag([w.G for w in a],format="csr")
    D=sp.hstack([sp.vstack([w.T for w in a]),G],format="csr")
    cuts=np.cumsum([w.G.shape[0] for w in a])[:-1]
    rhs=np.r_[f,np.zeros(G.shape[1])]
    def residual(y,jac=False):
        pairs=[law(w,k,kind,jac) for w,k in zip(a,np.split(D@y,cuts))]
        r=D.T@np.concatenate([b for b,_ in pairs])-rhs
        K=D.T@sp.block_diag([M for _,M in pairs],format="csr")@D if jac else None
        return r,K
    y=np.zeros_like(rhs)
    for j in range(40):
        r,K=residual(y,True)
        if norm(r)<=1.e-11*(1+norm(f)):
            break
        step=spsolve(K,r)
        t=1.
        while norm(residual(y-t*step)[0])>(1.-1.e-4*t)*norm(r):
            t*=.5
            assert t>1.e-8
        y=y-t*step
    else:
        raise ArithmeticError("monolithic Newton")
    terms=np.split(D@y,cuts)
    if kind=="radial":
        active=[float(np.mean(norm(k.reshape(-1,2),axis=1)>b/(w.m*np.sqrt(2))))
               for w,k,b in zip(a,terms,[.07,.18,.29])]
    else:
        active=None
    return y[:p.g],terms,j,active

def run(p,f,kind,ref,net,acceleration):
    z,fields=ref[:2]
    scale=norm(p.R.T@f)
    c=10/7
    theta=.95
    counts=[]
    ratios=[]
    def evaluate(x,old,U,last):
        u=[a0+w.A@(x-old) for a0,w in zip(U,p.parts)]
        raw=None
        if net:
            raw=net.predict(p.middle,x[:,None])[:,0]
            u[1]=U[1]+(raw-last)
        for k in range(100):
            K=[w.G@ui+w.T@x for w,ui in zip(p.parts,u)]
            S=[law(w,h,kind)[0] for w,h in zip(p.parts,K)]
            W=[w.lu.solve(w.G.T@s) for w,s in zip(p.parts,S)]
            G=[w.G@a for w,a in zip(p.parts,W)]
            P=[s-g for s,g in zip(S,G)]
            assert max(norm(w.G.T@q) for w,q in zip(p.parts,P))<1e-9
            g=norm(np.concatenate(G))
            v=p.R.T@(sum(w.T.T@q for w,q in zip(p.parts,P))-f)
            r=norm(v)
            if k:
                assert g<=previous/2+1.e-10
            stop=r+g<=1.e-6*scale
            if stop or g<=r/8:
                break
            previous=g
            u=[ui-.5*a for ui,a in zip(u,W)]
        else:
            raise ArithmeticError("local cap")
        E=norm(p.L.T@(x-z))
        H=norm(np.concatenate([a-b for a,b in zip(K,fields)]))
        assert E<=H+2.e-9 and H<=r+g+2.e-9
        if not stop:
            assert norm(v-2*p.L.T@(x-z))<=c*E+2.e-9
        counts.append(k+1)
        return x,u,raw,v,g,stop,E,H
    x=np.zeros_like(z)
    U=[np.zeros(w.d) for w in p.parts]
    rec=evaluate(x,x,U,U[1])
    X,V=[],[]
    dropped=0
    for j in range(100):
        x,U,last,v,g,stop,E,H=rec
        if stop:
            break
        cand=None
        X.append(p.L.T@x)
        V.append(v)
        X,V=X[-9:],V[-9:]
        if j and acceleration:
            dx=np.diff(X,axis=0).T
            dv=np.diff(V,axis=0).T
            s=.5*v+(dx-.5*dv)@np.linalg.lstsq(dv,v,rcond=1e-8)[0]
            t=evaluate(x-p.R@s,x,U,last)
            if t[5] or (1+theta)*(norm(t[3])+t[4])<=theta*norm(s):
                cand=t
            else:
                dropped+=1
        if cand is None:
            cand=evaluate(x-p.R@(.5*v),x,U,last)
            assert cand[6]<=c*E/2+2.e-9
        if not cand[5]:
            ratios.append(float(cand[6]/E))
            assert ratios[-1]<=theta+2.e-6
        rec=cand
    else:
        raise ArithmeticError("outer cap")
    assert H/scale<1.00001e-6
    return dict(H=H/scale,checks=sum(counts),updates=j,rejected=dropped,factor=max(ratios,default=0))

if __name__=="__main__":
    model=load(617,"harmonic")
    records=[]
    for n in (4,8,12,16,24,32,48,64):
        p=Testbed(n)
        for kind in ("radial","skew"):
            for i in (0,2,3):
                f=case_load(p,i)
                ref=reference(p,f,kind)
                for learned in (False,True):
                    for accelerated in (False,True):
                        d=run(p,f,kind,ref,model if learned else None,accelerated)
                        records.append(dict(n=n,kind=kind,load=i,learned=learned,iqn=accelerated,
                             newton=ref[2],saturated=ref[3],**d))
        print("material",n,len(records),flush=True)
        Path("materials.json").write_text(json.dumps(records,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>sharp.py</summary>

```python sharp.py
"""Compare the clamped witness with the weakest numerically resolved mode."""
from waves import *
from scipy.linalg import svdvals,solve_triangular

def projection(q,H,J,F,solve):
    f=F@q
    y=solve(f)
    return float(np.sqrt((y@(H@y))/(q@(J@q))))

def test(n):
    g,H,J,F=grid(n,n)
    clamp=np.ones_like(g,bool)
    clamp[:,[0,-1]]=False
    mask=clamp.ravel()
    H,J,F=[K[mask][:,mask].tocsc() for K in [H,J,F]]
    solve=splu(H).solve
    v=wave(g)[mask]
    side=np.zeros_like(g,dtype=float)
    side[0,1::2]=n-1-2*np.arange(n)
    y=side.ravel()[mask]
    D=n*(n*n-1)/3
    assert abs(y@(F@v)-D/60)<1e-12*D
    assert abs(y@(H@y)-4*D/45)<1e-12*D
    rho=projection(v,H,J,F,solve)
    d=np.arange(n+1)*(n-np.arange(n+1))
    envelope=np.interp(np.arange(2*n+1)/2,np.arange(n+1),d)
    both=projection(v*np.repeat(envelope,len(g))[mask],H,J,F,solve)
    smooth=projection(v*np.repeat(envelope**2,len(g))[mask],H,J,F,solve)
    low=np.sqrt(D/(320*(v@(J@v))))
    high=np.sqrt((3/20)*(n*n+D)/(v@(J@v)))
    assert 1/np.sqrt(8*n**3)<=low<=rho<=high<=np.sqrt(22.5/n**3)
    double=None
    if n>=3:
        i=np.arange(n+1,dtype=float)
        x=i*(i+1)*(n-i)*(n-1-i)
        dx=np.diff(x)
        curv=np.r_[0,dx[:-1]]-dx
        F5=n*(n-2)*(n-1)*(n+1)*(n+2)
        assert abs(x.sum()-F5/30)<1.e-10*F5
        assert abs(curv@curv-4*F5/5)<1.e-10*F5
        assert abs(dx@dx-x[:-1]@curv)<1.e-10*F5
        s=np.interp(np.arange(2*n+1)/2,np.arange(n+1),x)
        i,j=np.indices(g.shape)
        Q=np.outer(s,s)*np.where((i+j)%2==0,1.,-.5)
        q=Q.ravel()[mask]
        double=projection(q,H,J,F,solve)
        assert double**2*n**4<288000
        # Assemble the twice telescoped right hand side independently.
        rhs=np.zeros_like(g,dtype=float)
        P=np.outer(dx,dx)
        rhs[:-1:2,:-1:2]+=3*P
        rhs[2::2,:-1:2]+=6*np.outer(x[:-1],curv)-7*P
        rhs[2::2,2::2]+=15*P
        rhs[:-1:2,2::2]+=6*np.outer(curv,x[:-1])-7*P
        for a0,b0 in [(1,0),(2,1),(1,2),(0,1),(1,1)]:
            rhs[a0:a0+2*n:2,b0:b0+2*n:2]+=4*P
        diff=rhs.ravel()[mask]-720*(F@q)
        assert norm(diff)<1e-9*norm(rhs)
    sigma=None
    if n<=20:
        a,b=np.linalg.cholesky(H.toarray()),np.linalg.cholesky(J.toarray())
        M=solve_triangular(a,F.toarray(),lower=True)
        N=solve_triangular(b,M.T,lower=True).T
        s=svdvals(N)
        sigma=float(s[-1])
        assert s[0]<1+1e-10 and sigma<=min(rho,both,double or 1.)+1e-10
    return dict(n=n,low=float(low),high=float(high),wave=rho,tapered=both,
                double=double,scaledWave=rho*n**1.5,smooth=smooth,scaledSmooth=smooth*n**2,sigma=sigma)

if __name__=="__main__":
    rows=[test(n) for n in (2,3,4,6,8,10,12,16,20,24,32,48,64)]
    for r in rows:
        print(r["n"],*[round(r[k],7) for k in ("wave","tapered","scaledWave","scaledSmooth")],r["sigma"],r["double"] and round(r["double"]*r["n"]**2,7))
    Path("sharp.json").write_text(json.dumps(rows,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>factor.py</summary>

```python factor.py
"""Regenerate the coefficients of the local coercivity certificate."""
import json,sympy as s
x=json.load(open("rational.json"))
A,B,C=[s.Matrix(x[k])/720 for k in ['left','right','cross']]
D=(C+C.T)/2
T=s.eye(9)
J=(T[:,3]-T[:,0])
K=T[:,0]
M=240*D+K*K.T-3*A-J*J.T
L,R=M.LDLdecomposition()
assert L*R*L.T==M and all(d>0 for d in R.diagonal())
def expr(q):
    z="".join(("+" if a>0 else "-")+("" if abs(a)==1 else str(abs(a))+"*")+"u."+b for a,b in zip(q,"abcdefgho") if a)
    return z.lstrip("+")
for i in range(9):
    t=s.ilcm(*[a.q for a in L[:,i]])
    print(f"    ({R[i,i]/(t*t)})*({expr(t*L[:,i])})^2"+(" +" if i<8 else ""))
```

</details>

<details>
<summary>spectrum.py</summary>

```python spectrum.py
"""Estimate the least mass-normalized pairing by symmetric dilation and shift-invert."""
from waves import grid
from pathlib import Path
import numpy as np
import json
from numpy.linalg import norm
from scipy.sparse import block_diag,bmat
from scipy.sparse.linalg import eigsh,LinearOperator,splu

def smallest(A,B,F):
    m=A.shape[0]
    D=block_diag([A,B],format="csc")
    K=bmat([[None,F],[F.T,None]],format="csc")
    fact=splu(F.tocsc())
    def invert(x):
        return np.r_[fact.solve(x[m:],"T"),fact.solve(x[:m])]
    inv=LinearOperator(K.shape,matvec=invert,dtype=float)
    z=np.random.default_rng(25194).normal(size=2*m)
    val,vec=eigsh(K,k=2,M=D,sigma=0.,which="LM",OPinv=inv,tol=1.e-10,v0=z)
    b=min(abs(val))
    assert val[0]<0<val[1] and abs(val.sum())<1.e-7*b
    r=norm(K@vec-(D@vec)*val)/norm(K@vec)
    assert r<1.e-7
    return float(b),float(r)

def sweep():
    dense={x["n"]:x["sigma"] for x in json.loads(Path("sharp.json").read_bytes())}
    entries=[]
    for n in [4,6,8,12,16,20,24,32,48,64,96]:
        g,A,B,C=grid(n,n)
        mask=np.ones_like(g,bool)
        mask[:,[0,-1]]=False
        mask=mask.ravel()
        A,B,C=[Z[mask][:,mask].tocsc() for Z in [A,B,C]]
        for law,t in [("none",0.),("quadratic",1/n**2),("linear",1/n),("fixed",1/8)]:
            b,r=smallest(A,B,(1-t)*C+t*A)
            if not t and dense.get(n):
                assert abs(b-dense[n])<1.e-10
            assert t/2+(1-t)/(160*n*n)<=b
            assert n**4*b*b<=576000*(1-t)**2+8*n**4*t*t
            entries.append(dict(n=n,law=law,t=t,beta=b,residual=r))
            print(n,law,round(b,9),round(n*n*b,6),round(b/(t+(1-t)/n**2),6),flush=True)
    Path("spectrum.json").write_text(json.dumps(entries,allow_nan=False)+"\n",encoding="utf8")

if __name__=="__main__":
    sweep()
```

</details>

<details>
<summary>spec_plot.py</summary>

```python spec_plot.py
"""Physical transmission and collapse with the proved two-scale normalization."""
from style import *
data=load("spectrum")
fig=plt.figure(figsize=(7.4,3.24),facecolor="white")
a=ax(fig,[.104,.282,.347,.53],"a","Weakest transmitted mode",True)
b=ax(fig,[.599,.282,.36,.53],"b","After scaling by both contributions")
handles=[]
for law,c,m,label in [("none",rust,"s",r"$t=0$"),("quadratic",gold,"D",r"$t=1/N^2$"),
                       ("linear",blue,"^",r"$t=1/N$"),("fixed",teal,"o",r"$t=1/8$")]:
    rows=[r for r in data if r["law"]==law]
    n=np.array([r["n"] for r in rows])
    t=np.array([r["t"] for r in rows])
    x=np.array([r["beta"] for r in rows])
    for plot,y in [(a,x),(b,x/(t+(1-t)/n**2))]:
        line,=plot.plot(n,y,marker=m,ms=4.2,mec=c,mfc="white",color=c,lw=1.25,label=label)
    handles.append(line)
for g in [a,b]:
    g.set_xscale("log",base=2)
    g.set(xlabel="Cells per direction",xlim=(3.5,109))
    g.set_xticks([4,8,16,32,64,96],["4","8","16","32","64","96"])
a.set(ylabel=r"Minimum norm ratio",ylim=(4e-5,.6))
a.set_yticks([1e-4,1e-3,1e-2,1e-1])
b.set(ylabel=r"Scaled norm ratio",ylim=(.51,1.055),yticks=[.55,.65,.75,.85,.95,1.05])
key(fig,handles,.06,4,sz=9.3,space=2.15)
finish(fig,"rates")
```

</details>

<details>
<summary>check40.py</summary>

```python check40.py
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path.cwd()
main = (root/"docs/Proofs.md").read_text(encoding="utf8")
chapter = (root/"Supplements/Equilibration/README.md").read_text(encoding="utf8")
extra = (root/"Supplements/Acceleration/README.md").read_text(encoding="utf8")
addition = (root/"Supplements/Inexact/README.md").read_text(encoding="utf8")
current = (root/"Supplements/Defects/README.md").read_text(encoding="utf8")
new = (root/"Supplements/Reactions/README.md").read_text(encoding="utf8")
part = (root/"Supplements/Interfaces/README.md").read_text(encoding="utf8")
more = (root/"Supplements/Refinement/README.md").read_text(encoding="utf8")
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-refinement-replay-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
graph = {}
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter if module=="Equilibration" else extra if module in ("Directions","Outputs","Patches") else addition if module in ("InexactPatch","GuardedSchwarz","KrylovCheck") else current if module in ("DefectChain","SharedLine","LoadBudget","ConjugateCertificate") else new if module in ("WeakReaction","ReactionGuard","FieldStop","TrialGuard","FaceObstruction") else part if module in ("MortarWork","SecantLaw","NonlinearPorts","TraceAssembly","CoupledGuard","MortarBounds","FreeTrace","PatchLoss") else more,re.S|re.M)
    assert len(parts)==1
    src = parts[0].encode()
    assert hashlib.sha256(src).hexdigest()==sha
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b",src)
    Path(module+".lean").write_bytes(src)
    run("lean","-DautoImplicit=false","-DwarningAsError=true","-o",module+".olean",module+".lean")
    run("leanchecker","-v",module)
    job = template.replace("import DDM\n","import "+module+"\n")
    job = job.replace("mod == `DDM || mod.getRoot == `DDM","mod == `"+module)
    job = job.replace("Verification/kernel.json",module+".json")
    job = job.replace("in DDM modules","in "+module)
    names = [ns+"."+n for n in re.findall(r"^(?:theorem|def|structure|abbrev) ([\w.]+)",parts[0],re.M)]
    job += "".join("#print axioms "+n+"\n" for n in names)
    Path("Inspect"+module+".lean").write_bytes(job.encode())
    run("lean","Inspect"+module+".lean")
    data = json.loads(Path(module+".json").read_bytes())
    rec = {n["id"]:n for n in data}
    assert set(names) <= rec.keys()
    assert not graph.keys() & rec.keys()
    graph.update(rec)
    edges = sorted((n["id"],a) for n in data for a in set(n["typeRefs"]+n["bodyRefs"])
                   if a in rec or a.startswith(("DDM.","FEMNO.")))
    arrows = "".join(f"{u} -> {v}\n" for u,v in edges).encode()
    Path(module+".edges.txt").write_bytes(arrows)
    got = (sum(rec[n]["kind"]=="theorem" for n in names),len(names),len(data),len(edges))
    print(module,got,sha,flush=True)
    assert counts==got and hashlib.sha256(arrows).hexdigest()==edge_sha
    marked = diagram.split("```mermaid\n",1)[1].split("\n```",1)[0]
    assert " --> " in marked
    for line in marked.splitlines():
        chain = line.strip().split(" --> ")
        for a,b in zip(chain,chain[1:]):
            assert ns+"."+b in rec[ns+"."+a]["bodyRefs"],(module,a,b)
    print("All displayed proof dependencies checked")

audit("Substructures","DDM.Substructure",main.split("### Checking the assembled Schur proofs\n",1)[1],
      "5c02254e5bd7ae537c8e83309cf3a5a39befdd109d644bb8ffb5c6aff8a03fcb",(74,115,210,1065),
      "309ff2049a836ff0512c3d0367318fd13eb046a9c18106ac61039bb8e152b790")
audit("Equilibration","DDM.Equilibration",chapter.split("## Proof dependencies\n",1)[1],
      "019b27fdb4f49aa9d89fb718897fee6f1aaeb977d8816ef71f10bd8658ecd713",(82,102,118,407),
      "0b11c7e2678047ab357bb701582d992efa86db2c7d5df064f8814ae450730661")
audit("Directions","DDM.Directions",extra.split("### Directions graph\n",1)[1],
      "42532145a0b05765424fe748b4f2d7dff7bba26d90ccbdd37bf3aee868086d8d",(40,53,79,507),
      "b020b1ee94e90c7d6b8609b7208045769a0326d817ed516e58db30ad7e6731f9")
audit("Outputs","DDM.Output",extra.split("### Outputs graph\n",1)[1],
      "4974b70fe90baf3e32e8d04606de49e4f5d78f26b4535f63b66c918f034e6063",(18,22,26,111),
      "c4ec9810130ff84701288cb0abf99dce36135eca417825780e639155ef7ea914")
audit("Patches","DDM.Patches",extra.split("### Patches graph\n",1)[1],
      "0df03b7823f08b6eccf951f99c3b45c0a09d464b6e9f92f32bb4d04ac8a36fb6",(16,20,25,108),
      "145bb0c8601d5070d28c2854430000dd4df2da45a2f36781ea167f5007600caf")
audit("InexactPatch","DDM.InexactPatch",addition.split("### Inexact graph\n",1)[1],
      "d522009933e7c70d0206babdb860cbed2b41364ddd9ff1e6580c9477724321bd",(32,37,46,203),
      "86903a3b678c79e901d814ddee8a5c3dfb43ad65cb0a5b737b4befe978ab603b")
audit("GuardedSchwarz","DDM.GuardedSchwarz",addition.split("### Guarded graph\n",1)[1],
      "c51855bc5038165547c267a4c7ab25eacb2f048e64448b9bb7fa2dbdd6e585bd",(15,20,23,113),
      "eff2983a1639656a697590e0f66a3d4819b7f447a10b90f164df19283514bae8")
audit("KrylovCheck","DDM.KrylovCheck",addition.split("### Krylov graph\n",1)[1],
      "d49bf446a62d5ad8cb98fb786975471ac8c2cc1e1a468a18dfa59d9766bb6fd6",(18,26,38,164),
      "71249e7e642641808abd1f0b144103725b37dab8c59dc12b7466f7ed89c667a9")
audit("DefectChain","DDM.DefectChain",current.split("### DefectChain graph\n",1)[1],
      "1b74674ee6fa5d2ea0f27cdddb1db44e6921a91c89ea52a6d335b4ff98e99069",(19,31,51,214),
      "6a887299063b05c0e771bf0b7a6200ca14adf88a83535eacc40d3951660c22e7")
audit("SharedLine","DDM.SharedLine",current.split("### SharedLine graph\n",1)[1],
      "34d0e933c5820b5456f0e936da156250c48d2fe45c6748de3f535763ee7d14ba",(24,36,44,235),
      "c12d94fc91c4eb24042cf1be3e5292186f85ef8bfc8e02b61466ef5694baffe9")
audit("LoadBudget","DDM.LoadBudget",current.split("### LoadBudget graph\n",1)[1],
      "2c42a5d334e25f33f997679bc67dcd5af3b9f27d278cf8243daf8899e362a8c7",(11,16,22,114),
      "a16ef1187cf9287cf2006e60ddee7d93d4addc6fbae9b6f769fff849bdc9e003")
audit("ConjugateCertificate","DDM.ConjugateCertificate",current.split("### ConjugateCertificate graph\n",1)[1],
      "d5c144d8ee67c21b37a0a63db8ac10e4978ada0c035479115cedb3bf6e3af5ec",(13,18,27,131),
      "cbe446b13c63889b253adfab375b130ceca50c76c122f5b4a54c3907f65c06e4")
audit("WeakReaction","DDM.WeakReaction",new.split("### WeakReaction graph\n",1)[1],
      "305aa5ce05f293befbd3dfa53771c8848070e4222e411e7dca1ec4c267ff8270",(17,24,33,125),
      "04832373186149c20e79eed1924538c325a7f828bc32f1be298aa8489ea6aff1")
audit("ReactionGuard","DDM.ReactionGuard",new.split("### ReactionGuard graph\n",1)[1],
      "47090c956cf22032960b0b09c88fa8804903c8bdbe83ffaedabb2793a50ab6bb",(9,17,25,122),
      "a61ca1cedcf55d5c6fac97c2b03179ceb4e4e18a091fc9edfb496ae406e5128a")
audit("FieldStop","DDM.FieldStop",new.split("### FieldStop graph\n",1)[1],
      "a548083d2c16290bebce8a4fc6e3e748abb0fdebfb17144a3d30b0c3a8a54c4b",(2,3,9,39),
      "5ef1f1217a38e60517d60d3799ac7a8e4fb320e16ee6e9474bc60ffa8dcd55d0")
audit("TrialGuard","DDM.TrialGuard",new.split("### TrialGuard graph\n",1)[1],
      "e47e15cf57fada12794df63dab136f047bdb00f67f42aac57099cd33746cecf0",(4,5,6,35),
      "f7bcfe4d64c69700ee2bfadbd5e27c158d11379a1fb98ab753fba4b6c904ad1f")
audit("FaceObstruction","DDM.FaceObstruction",new.split("### FaceObstruction graph\n",1)[1],
      "2e795974c65f236ab126e2ae070129b11a02c835aa61467405a180a199eaa002",(9,12,13,40),
      "70f50be7bd2fcb77729cebe52896ac87d9cee35673452e7f8549036f0bdb112a")
audit("MortarWork","DDM.MortarWork",part.split("### MortarWork graph\n",1)[1],
      "17d68a93d004c914a2738a2a1d700cf1839d59bd14015d5f32e691c1bdafb6d6",(11,14,19,40),
      "85348aa879e4a8ab1d57cea012f094589ebc3545d9fa8b3232bd19ccad8dbc41")
audit("SecantLaw","DDM.SecantLaw",part.split("### SecantLaw graph\n",1)[1],
      "3915b6cd18d64f8d2b8dda1638f843ae010f207520de4fa0c5132e534c46cbaa",(10,15,17,26),
      "d16c81e87438747d3b500b0602e7520fc18c2e420c8d7b9c80591fafe3519030")
audit("NonlinearPorts","DDM.NonlinearPorts",part.split("### NonlinearPorts graph\n",1)[1],
      "38608124760f508f8542d8bdb0b7f3ca68308623c27d2ed6247b2d5ed0a2f5c7",(7,9,11,32),
      "0ac1dd9dad636ee85a64e2adc0b2d9a691c8ccb6c169727d12c396e726175e76")
audit("TraceAssembly","DDM.TraceAssembly",part.split("### TraceAssembly graph\n",1)[1],
      "7f40ce93a5c28729ddbbe3db47795f1256fbd9662ebb8e1f7bd4d0b0362558bc",(19,31,60,292),
      "637d85bcb9c91b50333d9894df08ea1a0bd67d43078808f24711f3b0bd5e664c")
audit("CoupledGuard","DDM.CoupledGuard",part.split("### CoupledGuard graph\n",1)[1],
      "fdfdfdddb315ccfdfd83d6045327bfe91646e09d32fac46944da3fadc7915b5f",(15,26,43,273),
      "74acf07a1361b765712dae7b76d29ef92307adff92b9755878e0eb0b1efa202b")
audit("MortarBounds","DDM.MortarBounds",part.split("### MortarBounds graph\n",1)[1],
      "cb245d6af2fb63721a84096bee31816564c5e65ea915cb9cdb10388d9f6c6eb4",(13,16,21,125),
      "719fc72c29008a292e81f284352edcd122ccb98d19aba05581839f84da40f49e")
audit("FreeTrace","DDM.FreeTrace",part.split("### FreeTrace graph\n",1)[1],
      "ff12f8ec8ba3cca6328778d8afa4a8600e68d66aae34652de17044deaf357a94",(12,15,19,164),
      "ae065689e86b02558416ae37b9f8a7c337a9a6646778446b971adfe0f4a972c4")
audit("PatchLoss","DDM.PatchLoss",part.split("### PatchLoss graph\n",1)[1],
      "f46e78ca1b67af6c2f98cd35eadc3ed204f29d751e7fe90623e09597fe6a225e",(6,13,37,142),
      "f9ea59f7d637e6bc87187c1c7543cd518e96126256601f4f8b3beb18c917b3ae")
audit("StressBall","DDM.StressBall",more.split("### StressBall graph\n",1)[1],
      "a2801d4885128dd85ccaef6b8f43d0af401b018401c50d8951c8dbbd21ff0124",(12, 14, 15, 40),
      "d2492cf2faaa254400e67ed4fd6f3fb36e0c9d8d5b6037949602e31215da7707")
audit("Directional","DDM.Directional",more.split("### Directional graph\n",1)[1],
      "f0b0dc4cc4a24a1f10f71f6747b6ba28449325b7e32a02e6c18d600467e3dd4a",(8, 11, 14, 40),
      "b36f00cd4c56a7bf8df89b3fd3ec01069f1fcae15fb5e8734a7d385c5ca5e77b")
audit("EnergyTrace","DDM.EnergyTrace",more.split("### EnergyTrace graph\n",1)[1],
      "752dca3621e9b41133fb17d05e46ea5ed19c344c0d28f5b906aeff5cacc4c877",(10, 15, 16, 70),
      "b168e906ce1bcb260511cf24b6bf5d3ce4e74ec3c558492e2fd40efb7d379ee3")
audit("GapCone","DDM.GapCone",more.split("### GapCone graph\n",1)[1],
      "3b95d107c0c3ae4dba87fe7810d1b9d1a135e40352766df2cb19a7d1f74c8c88",(9, 9, 10, 48),
      "eb615154cf4e94e037354bbcf91689e7f4667908337b0643fc96e1e1ba9c1982")
audit("NeuralTrace","DDM.NeuralTrace",more.split("### NeuralTrace graph\n",1)[1],
      "fc365788d2d9eaa1311d4490e55126418d5b1f5ecb93be3fe8094eae735fdbdd",(8, 11, 14, 142),
      "f77c5bf977c3808eb50b8da5400bc755415457476dc0a6e42fe8da890bafa7cc")
audit("HarmonicBasis","DDM.HarmonicBasis",more.split("### HarmonicBasis graph\n",1)[1],
      "edf0e02b3af1cf297a0df25d649c8c810dd098a8cee4f379dac2aa27ca20717f",(7, 9, 13, 54),
      "83badf59e81fc9531636ad3654e9f9f5be2a6345d0df71fbc88fefbd966185e8")
audit("UniformGrid","DDM.UniformGrid",more.split("### UniformGrid graph\n",1)[1],
      "3ec98f3b69ae6efe1a01b4c8644fd23b75b943b87a89e6a302689252d27c5d81",(5, 6, 6, 53),
      "2d5e2dc4edf4b9e64db2a7d924442ac6689c7b3cd1d32b83f6b32a7ff49ccdfb")
audit("LocalRepair","DDM.LocalRepair",more.split("### LocalRepair graph\n",1)[1],
      "dddcd7649a01334432b225bd01775c69f1908e7eb074dd5ee5da9b6acea6a686",(5, 7, 9, 53),
      "7cd97d6d009e72151586c27e6ac2ea25a528af265aec4e59e9f0cb7fee9b5344")
audit("FiniteExit","DDM.FiniteExit",more.split("### FiniteExit graph\n",1)[1],
      "63d8458c45b0f765a3b06234a6c0dcb2df459ca3832bcc5c3522e2556c7f7867",(7, 10, 10, 66),
      "d0a1a6a907a49b0b0b597e3cc5f2a1c70d1f0302d3ead94636a371a28416579a")
audit("HybridSolve","DDM.HybridSolve",more.split("### HybridSolve graph\n",1)[1],
      "c54f4297d63806ea2219b2480962070e0e47581314b0b39504d8ee60538b6e91",(3, 5, 5, 39),
      "0e2d376b32425ea1a4469dadaa7355f07438840523644791f5d056fdc5d55d54")
audit("RawMesh","DDM.RawMesh",more.split("### RawMesh graph\n",1)[1],
      "827e22bf7e61213c69139cb0b7bdcd9d1ee78c3b72a698f4b75011e755dfd3e2",(5, 6, 7, 37),
      "793b080bdedb023928345bf4d1670ccf15f94f025d2b356fa020942de2769b49")
audit("Inversion","DDM.Inversion",more.split("### Inversion graph\n",1)[1],
      "67b82c298e6520e58cb1ef9f1c2697e369c57d1f1e04d338b78fd1108b4546bb",(6, 7, 8, 31),
      "37530306cd290549f3b8bbb0e3c9ca0d4879c5afe4f77b6be3f360e977efcc2c")
audit("SafeStep","DDM.SafeStep",more.split("### SafeStep graph\n",1)[1],
      "b485635fe4c70c853d8dcb07a104c0a17eb58e02e08b239bd7c9f70c27cb9787",(5, 7, 8, 49),
      "669248d3103841b0810a64b6b6988abf47a60239eb67507ba2a58a7c57fb08a5")
audit("Sampling","DDM.Sampling",more.split("### Sampling graph\n",1)[1],
      "aea3a0deac5f70071478694cc3a202fa0d0e655ef53436da023d7699bc91c720",(6, 8, 13, 20),
      "3bff0458ec8161876b1fa5689f9a7ce26b943728e3f479a6c7744eef95214664")
audit("CrossedCell","DDM.CrossedCell",more.split("### CrossedCell graph\n",1)[1],
      "39a6320fc0893c569fdf9f4c053cb7a5ebef61878f4f909f9f46b70d84d2b119",(7, 24, 92, 405),
      "06dbe41ede4e2e1d99e60d7257f30da1af06348a85a02640e1a7261cf22d228d")
audit("AxialWave","DDM.AxialWave",more.split("### AxialWave graph\n",1)[1],
      "4736aeb0a1bcbaf8d03c321065c328b2da0dd51555a253e7c2961976f6b3ef42",(7, 16, 41, 112),
      "2873bbd42ee82e90b06d1374df866abbef560f1576d0f4725257dcd157c8a779")
audit("CrossedTrace","DDM.CrossedTrace",more.split("### CrossedTrace graph\n",1)[1],
      "fb4a1f947e62af8078f2dfeb08d08acd47413fcd9b57cc2a916c8b5e82c8191f",(12, 21, 49, 234),
      "5023b9aef57bb01b6c8143b99f36e15ff133c79851a30666c35802127e01d8ac")
audit("TraceBlend","DDM.TraceBlend",more.split("### TraceBlend graph\n",1)[1],
      "7df9ace3e85df6133f327d7c0ce88b7195d287ef34985aab21feee83e9793066",(9, 13, 39, 237),
      "c6feb4c88edf0d8706bdcecd5dcda64545a20608ac48bc86cc49fa899255bfe5")
audit("TrialAudit","DDM.TrialAudit",more.split("### TrialAudit graph\n",1)[1],
      "157eefc1b18e854d531d64498c6b1ad30177c5e82b7f6caf97d49e79ebfadcef",(4, 6, 8, 67),
      "03f472dea3973735a2134cb0d4a4834ed89fcf96dfbd63eb0ae66ac8103940ae")
audit("RadialLaw","DDM.RadialLaw",more.split("### RadialLaw graph\n",1)[1],
      "eb02e8d5537e67e179c4d03bb4af6b0a806fa505b1f272d38da36b93adbbca77",(5, 7, 7, 25),
      "f682807eb8bb4a108a040a461f40e8148c5d293cfd81553be9bbd54b19fde61d")
audit("Cancellation","DDM.Cancellation",more.split("### Cancellation graph\n",1)[1],
      "124b303a18e45ace2e8c8b1d3abe60880788704bb86f5a4623d75fbe2d38ed15",(12, 17, 27, 195),
      "5a8fa4ca39d73e1488cd0c74704a3240ec0dbe5f28ea033d44cc8c24d8a22ef9")
audit("SideEstimate","DDM.SideEstimate",more.split("### SideEstimate graph\n",1)[1],
      "fa7a8c82a8027175730b441805675ff101179f681354d57a9d9f518fd7f0576c",(9, 9, 10, 106),
      "7a93ad6f72d270a8dbdddf711bf73657e58a54f5e65e3ae608ab50b629ce3df7")
audit("Envelope","DDM.Envelope",more.split("### Envelope graph\n",1)[1],
      "70b1a97fedb09be14bbc049093b4af0bd5de34c94394f89d4b3250a23134c113",(7, 14, 20, 50),
      "f1aa26021ea299e5e0fd3b91b653c14cf70c770659837133e737e6601ed66f31")
audit("Taper","DDM.Taper",more.split("### Taper graph\n",1)[1],
      "058a5e36e46e4943ee34a5ab612c40c087f0a50723e34a5d56db685f6b0aea7c",(5, 11, 25, 195),
      "2d1b8c4135791ec86c9e998660ae04fb43d10823371b14563159055916a934d3")
audit("MixedBound","DDM.MixedBound",more.split("### MixedBound graph\n",1)[1],
      "322a8a27b03423405e232caa52a21cbd6df6181c44adf87ebcbf06c2637efd05",(8, 10, 13, 155),
      "f890481c44b32614d4ba19aabe5195caa3884fd717f7847b6c2e16b2c61f9e28")
audit("Anchored","DDM.Anchored",more.split("### Anchored graph\n",1)[1],
      "40cbaef14982b91eba1ed20a83b42831ce8e8241ce522d4c2eb2356aa50bfad7",(9, 10, 65, 338),
      "f76017ac03f136381aec05e47b820cdd4cacca5f67dcb37e11dfb1bbbf64efaf")
audit("BlendRate","DDM.BlendRate",more.split("### BlendRate graph\n",1)[1],
      "fe2a53b47e2bead8402b82a96bd1564c455bffd59c9eed955470642c19dd1b1b",(6, 9, 13, 92),
      "0b7574a96d8beabed198c6ae817079192835a2306ace43e0019b821adc08625a")
audit("Alternating","DDM.Alternating",more.split("### Alternating graph\n",1)[1],
      "e067f05dbb57bf45b65381a30342c95c8c417c002663100fa942cec27df414a3",(6, 13, 16, 106),
      "55a8342b83ef0309df0d6da719ddd21a21356c12c5820151891eb435cc0a5f76")
edges = sorted((n,a) for n,r in graph.items() for a in set(r["typeRefs"]+r["bodyRefs"])
               if a in graph or a.startswith(("DDM.","FEMNO.")))
for u,v in [("TrialAudit.accepted","NeuralTrace.certificate"),
            ("TrialAudit.prior","SafeStep.certified_step"),
            ("RadialLaw.centered_blocks","Directional.centered_map"),
            ("SideEstimate.sandwich","Cancellation.realized"),
            ("Taper.difference","Envelope.advance"),
            ("MixedBound.combine","Taper.telescoping"),
            ("MixedBound.quadratic_decay","Envelope.estimates"),
            ("HybridSolve.certified","FiniteExit.finite_outer"),
            ("HybridSolve.local_output","FiniteExit.finite_local"),
            ("FiniteExit.local_rate","LocalRepair.contraction"),
            ("LocalRepair.contraction","Equilibration.repair_min"),
            ("RawMesh.assemble_model","HarmonicBasis.reference_exists"),
            ("SafeStep.certified_step","Inversion.ptolemy"),
            ("CrossedTrace.cancel","CrossedCell.split"),
            ("Directions.solve_from_guess","Equilibration.rebalance"),
            ("Output.goal_circle","Equilibration.center_sphere"),
            ("Patches.patch_decision","Output.accept"),
            ("InexactPatch.output_decision","Output.reject"),
            ("GuardedSchwarz.safe_trial","InexactPatch.energy_bound"),
            ("KrylovCheck.signed_endpoints","InexactPatch.output_bound"),
            ("DefectChain.signed","InexactPatch.scalar_bound"),
            ("SharedLine.line_interval","DefectChain.nesting"),
            ("LoadBudget.robust_step","GuardedSchwarz.certified_step"),
            ("ConjugateCertificate.exact_pair","SharedLine.cross_excess"),
            ("ReactionGuard.reliable","WeakReaction.field_identity"),
            ("ReactionGuard.reliable","WeakReaction.split_error"),
            ("ReactionGuard.guarded_step","WeakReaction.defect_bound"),
            ("ReactionGuard.guarded_step","MatrixEnergy.matched_step"),
            ("ReactionGuard.equilibrate_unique","Equilibration.repair_unique"),
            ("FieldStop.closed_loop","ReactionGuard.guarded_step"),
            ("TrialGuard.arbitrary_history","FieldStop.geometric_stop"),
            ("TrialGuard.accelerated_step","ReactionGuard.reliable"),
            ("TraceAssembly.layered_work","MortarWork.staged_work"),
            ("TraceAssembly.local_exists","NonlinearPorts.solve_interior"),
            ("NonlinearPorts.solve_interior","SecantLaw.law_solve"),
            ("CoupledGuard.certified_history","FieldStop.geometric_stop"),
            ("CoupledGuard.gap_estimates","NonlinearPorts.gap_bounds"),
            ("MortarBounds.selective_stop","CoupledGuard.certified_history"),
            ("MortarBounds.mass_split","MortarWork.excess"),
            ("FreeTrace.inexact_step","CoupledGuard.gap_estimates"),
            ("FreeTrace.solve","SecantLaw.law_solve"),
            ("FreeTrace.stopping","FieldStop.geometric_stop"),
            ("PatchLoss.failure","FreeTrace.nonunique")]:
    assert "DDM."+v in graph["DDM."+u]["bodyRefs"],(u,v)
report = {"declarations":list(graph.values()),"edges":edges,
          "external":sorted(set(b for a,b in edges if b not in graph))}
Path("dependency_graph.json").write_text(json.dumps(report,ensure_ascii=False),encoding="utf8")
print(len(graph),"declarations,",len(edges),"project edges,",len(report["external"]),"external targets")
print("Replay complete.")
```

</details>

<details>
<summary>proofmap.py</summary>

```python proofmap.py
"""Join checked declarations and export prerequisite -> user edges to JSON and GraphML."""
from collections import deque
from pathlib import Path
from xml.etree import ElementTree as ET
import json, sys
from graphlib import TopologicalSorter

root=Path.cwd()
out=Path(sys.argv[1])
core=json.loads((root/"Verification/kernel.json").read_bytes())
supp=json.loads((out/"dependency_graph.json").read_bytes())
records=core+supp["declarations"]
index={d["id"]:d for d in records}
assert len(records)==len(index)
assert set(supp["external"])<={r["id"] for r in core}
assert {a for r in records for a in r["axioms"]}<={"propext","Quot.sound","Classical.choice"}
edges=[]
users={n:[] for n in index}
uses={n:[] for n in index}
for dest,d in sorted(index.items()):
    ty,body=map(set,(d["typeRefs"],d["bodyRefs"]))
    for src in sorted((ty|body)&index.keys()):
        edges.append(dict(source=src,target=dest,in_type=src in ty,in_body=src in body))
        if src!=dest and src in body:
            uses[dest].append(src)
            users[src].append(dest)
cross={(a,b) for a,b in supp["edges"] if b in supp["external"]}
added={r["id"] for r in supp["declarations"]}
assert {(s["target"],s["source"]) for s in edges if s["target"] in added}==set(map(tuple,supp["edges"]))
dep={n:set() for n in index}
typed,recursion=[],[]
for e in edges:
    a,b=e["source"],e["target"]
    if a!=b:
        dep[b].add(a)
    for k,kind in [("in_type","formal_type"),("in_body","formal_proof")]:
        if e[k]:
            (typed if a!=b else recursion).append(dict(source=a,target=b,kind=kind,direct=True))
order=list(TopologicalSorter({n:sorted(dep[n]) for n in sorted(dep)}).static_order())
assert len(order)==len(index)
snapshot={"direction":"prerequisite_to_user","nodes":records,"edges":typed,
          "recursion":recursion,"topological_order":order}
(out/"combined.json").write_text(json.dumps(snapshot,ensure_ascii=False),encoding="utf8")
print("nodes",len(index),"pairs",sum(len(v) for v in dep.values()),
      "body",sum(e["kind"]=="formal_proof" for e in typed),
      "type",sum(e["kind"]=="formal_type" for e in typed),
      "self",len(recursion),"cross",len(cross))

doc=ET.Element("graphml",xmlns="http://graphml.graphdrawing.org/xmlns")
for key in ["name","module","kind","statement","in_type","in_body"]:
    is_edge=key.startswith("in_")
    ET.SubElement(doc,"key",{"id":key,"for":"edge" if is_edge else "node",
                            "attr.name":key,"attr.type":"boolean" if is_edge else "string"})
graph=ET.SubElement(doc,"graph",edgedefault="directed")
ids={key:"n"+str(i) for i,key in enumerate(sorted(index))}
for n,node_id in ids.items():
    obj=ET.SubElement(graph,"node",id=node_id)
    d=index[n]
    for key,value in zip(["name","module","kind","statement"],[n,d["module"],d["kind"],d["type"]]):
        ET.SubElement(obj,"data",key=key).text=value
for e in edges:
    obj=ET.SubElement(graph,"edge",source=ids[e["source"]],target=ids[e["target"]])
    for key in ("in_type","in_body"):
        ET.SubElement(obj,"data",key=key).text=str(e[key]).lower()
ET.ElementTree(doc).write(out/"combined.graphml",encoding="utf-8",xml_declaration=True)
ET.parse(out/"combined.graphml")

def route(origin,end):
    todo=deque([[origin]])
    seen={origin}
    while todo:
        p=todo.popleft()
        if p[-1]==end:
            return p
        for nxt in uses[p[-1]]:
            if nxt not in seen:
                seen.add(nxt)
                todo.append(p+[nxt])
    raise ValueError("No proof-body path between the supplied declarations")
for a,b in [("DDM.Alternating.uniform","DDM.Anchored.local_identity"),
            ("DDM.BlendRate.necessary_share","DDM.Taper.expansion"),
            ("DDM.BlendRate.lower_rate","DDM.Anchored.vertical"),
            ("DDM.Anchored.optimal_order","DDM.MixedBound.quadratic_decay"),
            ("DDM.Anchored.optimal_order","DDM.Anchored.local_identity"),
            ("DDM.TrialAudit.terminates","DDM.Inversion.ptolemy"),
            ("DDM.MixedBound.quadratic_decay","DDM.Taper.expansion"),
            ("DDM.SideEstimate.sandwich","DDM.CrossedCell.split"),
            ("DDM.RadialLaw.centered_blocks","DDM.RadialLaw.normal"),
            ("DDM.HybridSolve.certified","DDM.Equilibration.repair_min"),
            ("DDM.SafeStep.history","DDM.Inversion.ptolemy"),
            ("DDM.CrossedTrace.no_uniform","DDM.CrossedCell.split"),
            ("DDM.TraceBlend.uniform","DDM.TraceBlend.cross_identity"),
            ("DDM.PatchLoss.failure","DDM.FreeTrace.hidden"),
            ("DDM.FreeTrace.solve_all","DDM.SecantLaw.law_solve"),
            ("DDM.FreeTrace.stopping","DDM.NonlinearPorts.gap_bounds"),
            ("DDM.MortarBounds.mortar_cover","DDM.MortarWork.mass_equation"),
            ("DDM.MortarBounds.selective_stop","DDM.FieldStop.geometric_stop"),
            ("DDM.CoupledGuard.first_stop","DDM.NonlinearPorts.gap_bounds"),
            ("DDM.TraceAssembly.full_solve","DDM.SecantLaw.law_solve"),
            ("DDM.TraceAssembly.layered_work","DDM.MortarWork.staged_work"),
            ("DDM.TrialGuard.arbitrary_history","DDM.MatrixEnergy.matched_step"),
            ("DDM.TrialGuard.arbitrary_history","DDM.Substructure.scatter"),
            ("DDM.FaceObstruction.cannot_converge","DDM.Equilibration.q_cauchy")]:
    print(" -> ".join(route(a,b)))
if len(sys.argv)>2:
    name=sys.argv[2]
    if len(sys.argv)>3:
        print(" -> ".join(route(name,sys.argv[3])))
    elif name in index:
        print(index[name]["type"])
        print("Proof prerequisites",uses[name])
        print("Direct proof users",users[name])
    else:
        print(*sorted(n for n in index if name.casefold() in n.casefold()),sep="\n")
```

</details>

<details>
<summary>motifs.py</summary>

```python motifs.py
"""Cross every cell, every other row, or a checkerboard of cells on the same P2 nodes."""
from waves import A,B,C,grid,sp,np,json,Path
from scipy.linalg import cholesky,solve_triangular,svdvals

def smallest(H,J,V):
    L=cholesky(H.toarray(),lower=True)
    R=cholesky(J.toarray(),lower=True)
    Z=solve_triangular(L,V.toarray(),lower=True)
    M=solve_triangular(R,Z.T,lower=True).T
    y=svdvals(M)
    assert y[0]<=1+1.e-10 and y[-1]>0
    return float(y[-1])

def evaluate(n):
    g,H,J,F=grid(n,n)
    i,j=np.indices((n,n))
    ids=2*i*(2*n+1)+2*j
    q=ids.reshape(-1,1)+np.array([0,4*n+2,4*n+4,2,2*n+1,4*n+3,2*n+3,1,2*n+2])
    keep=np.ones_like(g,bool)
    keep[:,[0,-1]]=False
    keep=keep.ravel()
    def restricted(K):
        return K[keep][:,keep].tocsc()
    def mixed(flip,matrix):
        v=np.where(flip.reshape(-1,1,1),matrix,A)
        return sp.coo_matrix((v.ravel(),(q.repeat(9,axis=1).ravel(),np.tile(q,(1,9)).ravel())),
            shape=H.shape).tocsr()
    ans=[]
    for key,flip in [("cross",np.ones_like(i,bool)),("row",j%2==0),
                     ("checker",(i+j)%2==0),("half",i<n//2)]:
        Q=mixed(flip,B)
        V=mixed(flip,C)
        if key=="cross":
            assert abs(Q-J).sum()<1.e-10 and abs(V-F).sum()<1.e-10
        b=smallest(restricted(H),restricted(Q),restricted(V))
        if key in ("row","checker"):
            assert not (flip[:,1:]&flip[:,:-1]).any() and b>=1/160
        if key!="cross":
            assert flip.sum()*2==n*n
        print(n,key,round(b,8),flush=True)
        ans.append(dict(n=n,pattern=key,beta=b))
    return ans

if __name__=="__main__":
    rows=[entry for n in [4,8,12,16,20] for entry in evaluate(n)]
    Path("motifs.json").write_text(json.dumps(rows,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>motif_plot.py</summary>

```python motif_plot.py
"""Identical nodes and equal reversed fractions can have different transfer properties."""
from style import *
from matplotlib.patches import Rectangle

raw=load("motifs")
fig=plt.figure(figsize=(7.4,4.28),facecolor="white")
curve=ax(fig,[.12,.19,.825,.339],"e","Minimum norm ratio with zero horizontal end traces",True,y=1.074)
guide=[]
n=8
for p,(tag,label,c,m) in enumerate([("cross","All cells",rust,"s"),("half","Left half",gold,"D"),
                                   ("row","Alternate rows",blue,"^"),("checker","Checkerboard",teal,"o")]):
    a=fig.add_axes([.037+.245*p,.655,.191,.272])
    a.set_aspect("equal")
    a.axis("off")
    a.text(.5,1.059,r"$\mathbf{("+chr(97+p)+r")}$  "+label,transform=a.transAxes,
           ha="center",va="bottom",fontsize=9.1)
    for i in range(n):
        for j in range(n):
            f={"cross":True,"half":i<n//2,"row":j%2==0,"checker":(i+j)%2==0}[tag]
            if f:
                a.add_patch(Rectangle((i,j),1,1,ec="none",facecolor=c,alpha=.17))
            a.plot([i,i+1],[j+int(f),j+int(not f)],c=c if f else gray,lw=.79 if f else .5)
    for x in range(n+1):
        a.plot([0,n],[x,x],c=ink,lw=.35)
        a.plot([x,x],[0,n],c=ink,lw=.35)
    a.set(xlim=(-.1,n+.1),ylim=(-.1,n+.1))
    rows=[r for r in raw if r["pattern"]==tag]
    k,=curve.plot([r["n"] for r in rows],[r["beta"] for r in rows],
                  lw=1.3,c=c,marker=m,mec=c,mfc="white",ms=4.6,label=label)
    guide.append(k)
curve.set(ylim=(.00085,.83),xticks=[4,8,12,16,20],xlabel="Cells per direction",ylabel=r"Minimum ratio")
curve.set_yticks([1.e-3,.01,.1])
key(fig,guide,.038,4,sz=8.75,space=1.85)
finish(fig,"patterns")
```

</details>
