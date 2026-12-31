# Local changes in quadratic trace transfer

[Lean-DDM](../../README.md) · [Earlier cell estimates](../Refinement/README.md#opposite-diagonals-on-matching-nodes) · [Numerical checks](#numerical-checks) · [Replay](#replay-and-dependencies) · [Lean sources](#formal-inventory)

A bound on the length of runs of modified cells controls trace transfer across a family of meshes. For a fixed layout, Schur reduction gives an exact test for loss of a mode.

| Question | Result | Lean entry point |
| --- | --- | --- |
| How small can the transmitted norm be under refinement? | At least $1/(160K^2)$ of the input norm when runs have length at most $K\ge1$ | [RunStability.uniform](#runstability-graph) |
| Can we improve the power of $K$ for every such layout? | No. The fully reversed square gives an upper obstruction of the same order. | [RunOrder.optimal_order](#runorder-graph) |
| Which degrees of freedom have to remain in the spectral problem? | The free nodes touched by changed cells suffice. | [DiagonalPatch.spectrum](#diagonalpatch-graph) |
| Does the computed threshold characterize the original cell inequalities? | Yes, for a covered free-node map with changes confined to the retained nodes. | [DiagonalPatch.sharp](#diagonalpatch-graph) |
| Is the least squared gain attained, including at zero? | Yes, in positive dimension. It is the smallest real root of the Gram determinant. | [LeastMode.smallest_root](#leastmode-graph) |

## Dependence on the run length

Consider $l$ columns and $n$ rows of equal square cells. On the target, each square has the rising diagonal. The source either keeps it or uses the other diagonal. Continuous piecewise quadratics have the same nine nodal positions per cell in both orientations. Clamp the trace at the two horizontal ends, including the edge midpoints. The two vertical sides remain free. Common cell area factors cancel in the norm ratio.

Let $M(U)$ and $T(Q)$ be the summed target and source squared masses. Let $Z(U,Q)$ sum the mixed products of the two interpolants. By a guarantee $b\ge0$ we mean that for each admissible $Q$ with $T(Q)>0$ there exists a clamped $U$ with $M(U)>0$ satisfying

```math
b^2 M(U) T(Q) \le Z(U,Q)^2.
```

The largest such $b$ is the minimum gain $\beta$ of the mass projection on a nonempty space. The [duality proof](#eliminating-the-unchanged-nodes) explains the equivalence. The run proof works directly with the cell sums and takes $U=Q$ as nodal data. On a flipped cell those data generate two different functions.

### The run estimate

Count consecutive reversed cells from row $j$ upward until the first matching cell or the top boundary. Write this count as $r_j$. The formal predicate [Bounded](#runlength-graph) requires such a stop within $K$ steps at every starting point. A matching row has $r_j=0$, and a reversed row has $r_j=r_{j+1}+1$. This includes runs ending at the top. An arbitrary collection of changes inside a horizontal band of height $K$ satisfies the predicate.

Write $a,b$ for the lower and upper left vertex values on a cell and $m,z$ for its target mass and same-coefficient interaction. The [earlier estimates](../Refinement/README.md#anchored-graph) give, on a reversal,

```math
\begin{gathered} 3m+(b-a)^2\le 240z+a^2,\\[7pt] (b-a)^2\le240z. \end{gathered}
```

On a match, $z=m$ and $b^2\le180m$. The difficulty is that the term $a^2$ on one reversal may come from another reversal. Set

```math
\begin{gathered} w(r)=\frac{Kr}{K-r+1},\\[7pt] P_j=w(r_j)a^2,\\[7pt] 0\le w(r)\le K^2. \end{gathered}
```

If the current row is reversed, set $r=r_{j+1}$ and $s=K-r>0$. Completing a square gives

```math
\begin{gathered} \frac{b^2}{s+1}\le\frac{a^2}{s}+(b-a)^2,\\[7pt]
w(r+1)-1=\frac{r(K+1)}{K-r}. \end{gathered}
```

Multiply the first inequality by $rK$. Since $rK\le K^2$, this bounds $w(r)b^2-(w(r+1)-1)a^2$ by $K^2(b-a)^2$. Combining with the cell estimates yields

```math
\begin{gathered} 3m+P_{j+1}-P_j\\[7pt] \le240z+(K^2-1)(b-a)^2\\[7pt] \le240K^2z. \end{gathered}
```

A matching row satisfies the same final inequality because $P_j=0$ and $3+180K^2\le240K^2$. The boundary terms vanish at the bottom by clamping and at the top by the zero remaining count. Sum vertically and then over columns to obtain $M(Q)\le80K^2 Z(Q,Q)$. The earlier mass comparison $T(Q)\le4M(Q)$ finishes the proof.

```math
\boxed{\displaystyle \beta\ge \frac{1}{160K^2}}
```

At $K=1$ this recovers the isolated reversal bound. Keeping $K$ fixed allows an increasing total number of changed cells. A single vertical strip spanning the entire height can have $K=n$, regardless of its width. The estimate alone then gives no positive lower bound independent of $n$.

### The worst case over layouts

[RunOrder.Guarantee](#runorder-graph) quantifies over all rectangular sizes and all patterns satisfying the cap. A fully reversed $K$ by $K$ square lies in this class. The previously checked [quadratic decay example](../Refinement/README.md#mixedbound-graph) applies even when the target test is unrestricted. Consequently every common guarantee $b$ satisfies

```math
K^4 b^2\le288000,\qquad K\ge3.
```

Together these results fix the power $K^{-2}$ for the worst case. They leave the sharp constant and the behavior of an individual geometry open.

## Eliminating the unchanged nodes

Use a common list of free nodes. Write $A$ for the target mass, $B$ for the source mass, and $C$ for the mixed matrix with target tests on the left. In the algebraic proof $A,B$ are real symmetric positive definite. The mixed matrix may be nonsymmetric or singular. Define $G=C^\top A^{-1}C$. For nonzero source vectors and nonempty spaces,

```math
\begin{gathered}\beta^2=\inf_{x\ne0}\frac{x^\top G x}{x^\top B x},
\\[0.95em]
s\le\beta^2\ \Longleftrightarrow\enspace
\forall x\ne0,\ \exists y\ne0,\\[0.95em]
s(y^\top A y)(x^\top Bx)\le(y^\top Cx)^2.\end{gathered}
```

Indeed, the projection $u=A^{-1}Cx$ satisfies $y^\top Cx=y^\top Au$. Mass Cauchy–Schwarz proves necessity of $sB\preceq G$. Taking $y=u$ proves sufficiency whenever $u\ne0$. Otherwise the matrix bound forces $s\le0$ and any nonzero test works. This case matters for a lost mode.

### One common correction

Order the exterior indices $X$ before the retained indices $Y$. On every row **and** column touching $X$, require both $B$ and $C$ to equal $A$. In block notation, for $T=A,B,C$,

```math
\begin{aligned} T&=\begin{pmatrix}D&E\\E^\top&T_{YY}\end{pmatrix},\\[7pt]
S_T&=T_{YY}-E^\top D^{-1}E,\\[7pt]
P&=\begin{pmatrix}I&-D^{-1}E\\0&I\end{pmatrix}. \end{aligned}
```

The same shear gives $P^\top T P=\mathrm{diag}(D,S_T)$ for all three forms. The leading block is positive definite. Both reduced masses are positive definite by the Schur complement theorem. In the transformed coordinates the Gram matrix becomes $\mathrm{diag}(D,S_C^\top S_A^{-1}S_C)$. The matrix inequality therefore splits into two independent bounds. Test each component separately for necessity, then add the inequalities for sufficiency.

For mass factors $A=LL^\top$, $B=RR^\top$, $S_A=ll^\top$, $S_B=rr^\top$, put $W=L^{-1}CR^{-\top}$ and $W_p=l^{-1}S_Cr^{-\top}$. With both blocks nonempty,

```math
\boxed{\sigma_{\min}(W)=\min\{1,\sigma_{\min}(W_p)\}}.
```

An empty exterior removes the minimum with one. An empty patch leaves only unit gain. We assign no smallest singular value to an empty full space. One exterior factorization suffices because $S_T=S_A+(T_{YY}-A_{YY})$. The solve against $E$ has multiple right-hand sides. Dropping exterior rows and columns without the Schur correction would change the problem.

### Every squared singular value

[MassFactor.exists_factor](#massfactor-graph) constructs an abstract real square factor for any positive definite mass. Cholesky is one possible implementation. Normalize the determinant of $tB-G$ by $\det B$ and use congruence invariance. Splitting the determinant gives, for every real $t$,

```math
\begin{gathered} \det(tI-W^\top W)\\[7pt] =(t-1)^{|X|}\det(tI-W_p^\top W_p). \end{gathered}
```

The formal statement is the equality of these real-valued expressions at all $t$. Its polynomial interpretation adds one unit singular value per exterior degree of freedom. The patch itself may also have unit modes. [LeastMode](#leastmode-graph) obtains an extremal vector using the earlier theorem on $I+W^\top W$. Subtract the identity contribution and use the positive semidefinite zero-energy criterion to recover the eigenvector equation. This proves attainment and the least-root characterization independently of numerical singular value routines.

### From cell formulas to a matrix

[TraceTables](#tracetables-graph) gives three explicit rational tables scaled by $1/720$. The order is the four corners starting at bottom left and proceeding counterclockwise, four corresponding edge midpoints, then the center. Lean expands all three bilinear forms against arbitrary coefficient vectors. A sum of squares separates the six triangle coefficients. Two triangles then establish strict positivity of each self-mass on all nine local values.

[CellTransfer](#celltransfer-graph) uses a nine-entry map per cell. Each entry selects a free degree of freedom or returns zero for a fixed node. If every free node occurs, a nonzero vector has a nonzero restriction on some cell. Summing the local energies gives a positive definite global mass. If every changed free node lies in $Y$, each changed contribution vanishes on rows and columns touching $X$ after subtraction. These facts discharge the matrix assumptions in [DiagonalPatch](#diagonalpatch-graph).

The two proofs use different representations. The run estimate uses indexed rectangular grids. The elimination theorem uses finite node maps and supports arbitrary incidence patterns. Lean checks both developments. The translation from the Python grid generator to the node map, continuous basis integration and floating-point linear algebra remain outside the kernel.

## Numerical checks

<p align="center"><a href="locality.svg"><picture><source media="(max-width: 680px)" srcset="locality-mobile.svg"><img src="locality.svg" width="1080" alt="A central four by four patch and two full versus reduced minimum-gain plots"></picture></a></p>

**Fig. 1.** (a) The tinted cells reverse the source diagonal. Dots mark all 81 retained nodes, including those on the patch boundary. Dark horizontal edges are clamped. (b,c) A centered square and a centered vertical strip of width $k$ share the same target. Lines join dense reference values. Hollow symbols show the Schur calculation. The diamond marks the common fully reversed endpoint. The abscissa gives the width $k$ in cells and the ordinate gives the minimum gain $\beta$. The vertical count of consecutive changes is $K$. $k$ is the patch width in cells. [Figure scripts](../../docs/FIGURES.md#supplementary-plots)

| Test | Comparisons | Largest absolute discrepancy |
| --- | ---: | ---: |
| Full and reconstructed sorted singular spectra, $N=12,16,20$ | 96 | $1.10\times10^{-14}$ |
| Minimum gains for the same cases | 96 | $3.06\times10^{-16}$ |
| All binary layouts on two-by-two and three-by-three arrays | 528 | $4.67\times10^{-15}$ for the spectra |

Errors in the table are rounded up. Four placements use every even width from 2 through $N$ on each of the three larger grids. The left strip, middle strip, central square and bottom strip coincide at full width, leaving 87 distinct layouts among the 96 comparisons. The experiment includes all 21 strictly interior square cases in this sweep. The two smaller grids use a separate assembly loop. Every layout also passed the appropriate run bound with tolerance $10^{-12}$.

At $N=20$ and $k=4$, the centered square gives $\beta\approx0.04620$ and the full-height middle strip gives $\beta\approx0.02241$. The square has a certified floor of $1/2560$ while the strip uses $K=20$. At fixed square width four, the extra runs at $N=24,32,40,48$ use only reduced singular value problems. At $N=48$ the reduced matrix has order 81 for 9,215 free nodes and gives $\beta\approx0.04619955342239$. There is no dense reference at this size. Matrix dimension alone does not measure total runtime.

Controls cover a zero singular value, a nonsymmetric mixed block, exterior and patch edge cases, and gains above one for unrestricted algebraic matrices. Changing either an exterior row or an exterior column alone fails the support check.

## Sources and scope

| Source | Role |
| --- | --- |
| [Gallier, 2019, Sections 1–2, Proposition 2.2](https://www.cis.upenn.edu/~jean/schur-comp.pdf#page=4) | Block elimination and positivity of the Schur complement of the leading block. |
| [Zhu and Knyazev, 2012, revised 2013, Theorem 2.1](https://arxiv.org/pdf/1209.0523#page=3) | For orthonormal bases, the singular values of the cross-Gram matrix give cosines of the principal angles. This interpretation needs a common ambient inner product. |
| [Wohlmuth, 2002, pp. 995–1012](https://www.numdam.org/item/10.1051/m2an:2003002.pdf) | Mortar multiplier spaces and stability. The pairing here uses two primal quadratic traces. |
| [Dickopf and Krause, 2014, pp. 288–316](https://www.global-sci.com/nmtma/article/view/14057) | Numerical comparison of transfer operators between non-nested finite element spaces. |
| [Earlier trace estimates](../Refinement/README.md#literature-and-scope) | Cell identities, the fully reversed square and isolated reversals used by the present proofs. |

The run estimate and the localization chain are proved here for the stated discrete model. This is a targeted literature check. Academic priority is unassessed. The next questions are whether a comparable estimate survives shape distortion and how errors in an approximate exterior solve affect a certified reduced threshold. These results alone do not establish convergence of a nonlinear or learned domain decomposition solver.

## Replay and dependencies

The repository pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This chapter adds 111 named theorems in 16 modules. The 148 named declarations expand to 213 kernel records with 959 distinct project reference pairs. Each new module passed `lean -DautoImplicit=false -DwarningAsError=true`, `leanchecker -v`, a `#print axioms` check of named declarations and a transitive axiom audit of every exported record. The allowlist is `propext`, `Quot.sound` and `Classical.choice`.

The recorded replay used the verified core and 53 preceding supplement modules. We extracted and checked the 16 new modules in fresh batches of 8, 4, 3 and 1. Each batch used previously checked dependencies. The combined graph has 2,859 kernel declarations and 11,785 distinct non-self pairs. Among these, 10,811 occur in proofs or definition bodies and 5,252 in types, with overlap. The export separates 17 self references. The script below replays all 69 supplement modules in order. Counts are for this snapshot. The base repository CI and earlier chapter graphs have their own scopes.

### Extract the programs

Run this Python block once from the repository root with Python 3.11 or later. It writes the selected sources into `run-local`. The extraction reads this chapter and the adjacent refinement chapter. Use an ordinary Python interpreter with assertions enabled.

```python
from pathlib import Path
import re
run = Path("run-local")
run.mkdir(exist_ok=True)
for chapter, names in (
    ("Refinement", ["symbolic.py", "waves.py", "style.py"]),
    ("Localization", ["check_local.py", "proof_local.py", "TraceTables.lean",
                      "tables_check.py", "localize.py", "check_runs.py", "patch_plot.py"])):
    doc = Path("Supplements", chapter, "README.md").read_text(encoding="utf8")
    for name in names:
        tag = "lean4 TraceTables" if name.endswith(".lean") else "python "+name
        blocks = re.findall(r"^```"+re.escape(tag)+r"\n(.*?)^```$", doc, re.M|re.S)
        if len(blocks) != 1:
            raise ValueError(tag)
        (run/name).write_bytes(blocks[0].encode("utf8"))
        print(run/name)
```

### Check the proofs

From the root, use the pinned toolchain and the project dependencies. The checker creates a temporary artifacts directory and prints its path.

```sh
lake build DDM.Assembly DDM.SharpDN Mathlib.Analysis.InnerProductSpace.PiL2
lake env python run-local/check_local.py
```

Replace `ARTIFACTS` with that directory, keeping the repository root as your working directory.

```sh
python run-local/proof_local.py "ARTIFACTS"
python run-local/proof_local.py "ARTIFACTS" DDM.RunOrder.optimal_order DDM.RunWeight.young
python run-local/proof_local.py "ARTIFACTS" DDM.DiagonalPatch.sharp DDM.TraceTables.cross_form
```

The replay writes `dependency_graph.json` with result-to-prerequisite edges. The graph program joins these declarations to `Verification/kernel.json`, checks the axiom and edge sets, tests the topological ordering, verifies proof-body paths and writes `combined.json` and `combined.graphml` with edges from prerequisites to users. A single declaration argument prints its statement, direct proof prerequisites and users.

### Reproduce the numbers

The numerical replay used Python 3.13.9, NumPy 2.3.5, SciPy 1.16.3, SymPy 1.14.0 and Matplotlib 3.10.6 with one BLAS thread. From the root, run the following commands in order.

```sh
cd run-local
python symbolic.py
python tables_check.py
python localize.py
python check_runs.py
python patch_plot.py
```

`symbolic.py` generates `rational.json` by polynomial integration. `tables_check.py` compares all 243 entries against the Lean source. `localize.json` records full and reduced comparisons and the four larger reduced solves. `runs.json` records the exhaustive layouts. The plot script outputs a vector figure and a 600 dpi raster. Small roundoff differences can depend on the BLAS implementation.

## Formal inventory

Each arrow in the small diagrams runs from a result to a declaration used in its proof body. These views omit external prerequisites. The full export distinguishes type references, proof references, definition bodies and self references. Node and edge counts include compiler-generated declarations. The last column counts distinct referenced project targets per declaration, including self references.

| Module | Named theorems | Named declarations | Kernel declarations | Reference pairs |
| --- | ---: | ---: | ---: | ---: |
| [TraceRatio](#traceratio-graph) | 7 | 13 | 16 | 51 |
| [TraceChange](#tracechange-graph) | 10 | 11 | 14 | 41 |
| [CommonBlock](#commonblock-graph) | 11 | 14 | 18 | 56 |
| [PatchMinimum](#patchminimum-graph) | 8 | 8 | 8 | 59 |
| [PatchSpectrum](#patchspectrum-graph) | 11 | 16 | 17 | 67 |
| [MassFactor](#massfactor-graph) | 7 | 8 | 14 | 45 |
| [PatchSupport](#patchsupport-graph) | 9 | 11 | 13 | 55 |
| [LeastMode](#leastmode-graph) | 6 | 6 | 8 | 42 |
| [CellTransfer](#celltransfer-graph) | 7 | 11 | 14 | 33 |
| [TraceTables](#tracetables-graph) | 3 | 7 | 28 | 131 |
| [TracePositive](#tracepositive-graph) | 6 | 6 | 6 | 86 |
| [DiagonalPatch](#diagonalpatch-graph) | 7 | 13 | 23 | 134 |
| [RunWeight](#runweight-graph) | 5 | 6 | 7 | 21 |
| [RunLength](#runlength-graph) | 7 | 9 | 15 | 44 |
| [RunStability](#runstability-graph) | 4 | 5 | 6 | 65 |
| [RunOrder](#runorder-graph) | 3 | 4 | 6 | 29 |
| **Total** | 111 | 148 | 213 | 959 |

### TraceRatio graph

The mass projection is the extremizing test. Duality converts the quantified inequality into a matrix bound and identifies its sharp threshold.

<p id="chapter-route-21" align="center"><a href="../../Visualization/routes/chapter-route-21.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-21-mobile.svg"><img src="../../Visualization/routes/chapter-route-21.svg" width="1080" alt="Testing the trace ratio"></picture></a></p><p><strong>Fig. A1.</strong> Testing the trace ratio.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    bottom_iff --> pos
    bottom_iff --> has_input
    gram_nn --> gram_value
    pairing_iff --> pos
    pairing_iff --> gram_value
    exact_threshold --> bottom_iff
    exact_threshold --> gram_nn
    exact_threshold --> pairing_iff
```</pre></details>

<details>
<summary>Lean 4 · TraceRatio</summary>

```lean4 TraceRatio
module
public import MortarWork

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.MortarWork
namespace DDM.TraceRatio

variable {I : Type} [Fintype I]
variable {A B C G : Matrix I I ℝ} {s : ℝ}

def Bound (B G : Matrix I I ℝ) (s : ℝ) :=
  ∀ x : I → ℝ, s * Q B x ≤ Q G x

def values (B G : Matrix I I ℝ) : Set ℝ :=
  {r | ∃ x : I → ℝ, x ≠ 0 ∧ r = Q G x / Q B x}

def bottom (B G : Matrix I I ℝ) : ℝ := sInf (values B G)

theorem pos (h : B.PosDef) {x : I → ℝ} (hx : x ≠ 0) : 0 < Q B x := by
  simpa only [Q,star_trivial] using h.dotProduct_mulVec_pos hx

omit [Fintype I] in
theorem has_input [Nonempty I] : ∃ x : I → ℝ, x ≠ 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨fun _ => 1,fun h => one_ne_zero (congrFun h i)⟩

theorem bottom_iff [Nonempty I] (hb : B.PosDef) (hn : ∀ x, 0 ≤ Q G x) :
    s ≤ bottom B G ↔ Bound B G s := by
  have bdd : BddBelow (values B G) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact div_nonneg (hn x) (pos hb hx).le
  constructor
  · intro h x
    by_cases hx : x = 0
    · simp [hx,Q]
    exact (le_div_iff₀ (pos hb hx)).mp
      (h.trans (csInf_le bdd (show Q G x / Q B x ∈ values B G from ⟨x,hx,rfl⟩)))
  · intro h
    obtain ⟨y,hy⟩ := has_input (I := I)
    refine le_csInf (show (values B G).Nonempty from ⟨_,y,hy,rfl⟩) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ (pos hb hx)).mpr (h x)

def Pairing (A B C : Matrix I I ℝ) (s : ℝ) :=
  ∀ x : I → ℝ, 0 < Q B x →
    ∃ y : I → ℝ, 0 < Q A y ∧ s * Q A y * Q B x ≤ (y ⬝ᵥ (C *ᵥ x))^2

variable [DecidableEq I]

def gram (A C : Matrix I I ℝ) := Cᴴ * project A C
def gain (A B C : Matrix I I ℝ) := Real.sqrt (bottom B (gram A C))

theorem gram_value (ha : A.PosDef) (C : Matrix I I ℝ) (x : I → ℝ) :
    Q (gram A C) x = Q A (project A C *ᵥ x) := by
  rw [Q,gram,← mulVec_mulVec,DDM.Substructure.scatter,Q,mass_equation ha,dotProduct_comm]

theorem gram_nn (ha : A.PosDef) (C : Matrix I I ℝ) (x : I → ℝ) :
    0 ≤ Q (gram A C) x := by
  rw [gram_value ha]
  exact nonneg ha.posSemidef _

theorem pairing_iff (ha : A.PosDef) (hb : B.PosDef) :
    Pairing A B C s ↔ Bound B (gram A C) s := by
  constructor
  · intro h x
    by_cases hx : x = 0
    · simp [hx,Q]
    obtain ⟨y,hy,he⟩ := h x (pos hb hx)
    have hc := DDM.Equilibration.q_cauchy ha.posSemidef y (project A C *ᵥ x)
    rw [mass_equation ha,← gram_value ha] at hc
    apply le_of_mul_le_mul_left _ hy
    rw [← mul_assoc,mul_comm (Q A y) s]
    exact he.trans hc
  · intro h x hx
    have he := h x
    rw [gram_value ha] at he
    let y := project A C *ᵥ x
    have hy : A *ᵥ y = C *ᵥ x := mass_equation ha C x
    by_cases hz : y = 0
    · have hs : s * Q B x ≤ 0 := by simpa only [show project A C *ᵥ x = 0 from hz,
        Q,mulVec_zero,dotProduct_zero] using he
      have hax : 0 < Q A x := pos ha (by intro h0; simp [h0,Q] at hx)
      refine ⟨x,hax,?_⟩
      rw [mul_right_comm]
      exact (mul_nonpos_of_nonpos_of_nonneg hs hax.le).trans (sq_nonneg _)
    have hp := pos ha hz
    refine ⟨y,hp,?_⟩
    rw [← hy,mul_right_comm,sq]
    exact mul_le_mul_of_nonneg_right he hp.le

theorem exact_threshold [Nonempty I] (ha : A.PosDef) (hb : B.PosDef) :
    s ≤ (gain A B C)^2 ↔ Pairing A B C s := by
  have hz : 0 ≤ bottom B (gram A C) :=
    (bottom_iff hb (gram_nn ha C)).mpr fun x => by simpa using gram_nn ha C x
  rw [gain,Real.sq_sqrt hz,bottom_iff hb (gram_nn ha C),pairing_iff ha hb]

end DDM.TraceRatio
```

</details>

### TraceChange graph

Invertible changes on either side preserve the bound. This step permits the same elimination on both spaces and different normalizations afterward.

<p id="chapter-route-22" align="center"><a href="../../Visualization/routes/chapter-route-22.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-22-mobile.svg"><img src="../../Visualization/routes/chapter-route-22.svg" width="1080" alt="Changes of interface coordinates"></picture></a></p><p><strong>Fig. A2.</strong> Changes of interface coordinates. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    bound_iff --> pull_value
    bound_iff --> onto
    transform --> cancel_left
    transform --> pull_pos
    transform --> projection
    gram_change --> transform
    bottom_change --> pull_pos
    bottom_change --> bound_iff
    bottom_change --> gram_change
    gain_change --> bottom_change
```</pre></details>

<details>
<summary>Lean 4 · TraceChange</summary>

```lean4 TraceChange
module
public import TraceRatio

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.MortarWork DDM.TraceRatio
namespace DDM.TraceChange

variable {I : Type} [Fintype I]
variable {A B C G P R : Matrix I I ℝ} {s : ℝ}

def pull (P A : Matrix I I ℝ) := Pᴴ * A * P

theorem pull_value (P A : Matrix I I ℝ) (x : I → ℝ) :
    Q (pull P A) x = Q A (P *ᵥ x) := by
  rw [Q,pull,← mulVec_mulVec,← mulVec_mulVec,DDM.Substructure.scatter,Q]

variable [DecidableEq I]

theorem onto (hp : IsUnit P) (x : I → ℝ) : P *ᵥ (P⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec,P.mul_nonsing_inv (P.isUnit_iff_isUnit_det.mp hp),one_mulVec]

theorem cancel_left (hp : IsUnit P) {X Y : Matrix I I ℝ} (h : P * X = P * Y) : X = Y := by
  have he := congrArg (fun M => P⁻¹ * M) h
  simpa only [← Matrix.mul_assoc,P.nonsing_inv_mul (P.isUnit_iff_isUnit_det.mp hp),
    Matrix.one_mul] using he

theorem pull_pos (hp : IsUnit P) (ha : A.PosDef) : (pull P A).PosDef :=
  ha.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hp)

theorem bound_iff (hp : IsUnit P) :
    Bound (pull P B) (pull P G) s ↔ Bound B G s := by
  simp only [Bound,pull_value]
  refine ⟨fun h x => ?_,fun h x => h _⟩
  simpa only [onto hp] using h (P⁻¹ *ᵥ x)

theorem projection (ha : A.PosDef) (C : Matrix I I ℝ) : A * project A C = C := by
  rw [project,← Matrix.mul_assoc,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha.isUnit),
    Matrix.one_mul]

theorem transform (ha : A.PosDef) (hp : IsUnit P) (C R : Matrix I I ℝ) :
    P * project (pull P A) (Pᴴ * C * R) = project A C * R := by
  apply cancel_left ha.isUnit
  have hh := projection (pull_pos hp ha) (Pᴴ * C * R)
  have ht : IsUnit Pᴴ := by
    rw [isUnit_iff_isUnit_det,det_conjTranspose,star_trivial]
    exact P.isUnit_iff_isUnit_det.mp hp
  apply cancel_left ht
  rw [← Matrix.mul_assoc A (project A C),projection ha]
  unfold pull at *
  simpa only [Matrix.mul_assoc] using hh

theorem gram_change (ha : A.PosDef) (hp : IsUnit P) (C R : Matrix I I ℝ) :
    gram (pull P A) (Pᴴ * C * R) = pull R (gram A C) := by
  unfold gram
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.mul_assoc,transform ha hp]
  simp only [pull,Matrix.mul_assoc]

theorem bottom_change [Nonempty I] (ha : A.PosDef) (hb : B.PosDef) (hp : IsUnit P)
    (hr : IsUnit R) (C : Matrix I I ℝ) :
    bottom (pull R B) (gram (pull P A) (Pᴴ * C * R)) = bottom B (gram A C) := by
  have h (t : ℝ) : t ≤ bottom (pull R B) (gram (pull P A) (Pᴴ * C * R)) ↔
      t ≤ bottom B (gram A C) := by
    rw [bottom_iff (pull_pos hr hb) (gram_nn (pull_pos hp ha) _),gram_change ha hp,
      bound_iff hr,bottom_iff hb (gram_nn ha _)]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem gain_change [Nonempty I] (ha : A.PosDef) (hb : B.PosDef) (hp : IsUnit P)
    (hr : IsUnit R) (C : Matrix I I ℝ) :
    gain (pull P A) (pull R B) (Pᴴ * C * R) = gain A B C := by
  rw [gain,gain,bottom_change ha hb hp hr]

end DDM.TraceChange
```

</details>

### CommonBlock graph

One shear removes the common off-diagonal blocks from all three matrices. It also splits the projected quadratic form.

<p id="chapter-route-23" align="center"><a href="../../Visualization/routes/chapter-route-23.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-23-mobile.svg"><img src="../../Visualization/routes/chapter-route-23.svg" width="1080" alt="Eliminating a common block"></picture></a></p><p><strong>Fig. A3.</strong> Eliminating a common block. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    shear_unit --> shear_det
    simultaneous --> right_eliminate
    diagonal_pos --> shear_unit
    diagonal_pos --> block_pos
    diagonal_pos --> simultaneous
    diagonal_gram --> diagonal_project
    split_gram --> shear_unit
    split_gram --> block_pos
    split_gram --> reduced_pos
    split_gram --> simultaneous
    split_gram --> diagonal_pos
    split_gram --> diagonal_gram
```</pre></details>

<details>
<summary>Lean 4 · CommonBlock</summary>

```lean4 CommonBlock
module
public import TraceChange

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.MortarWork DDM.TraceRatio DDM.TraceChange
namespace DDM.CommonBlock

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {D : Matrix X X ℝ} {E : Matrix X Y ℝ} {U V W : Matrix Y Y ℝ}

def joined (D : Matrix X X ℝ) (E : Matrix X Y ℝ) (U : Matrix Y Y ℝ) :=
  fromBlocks D E Eᴴ U

def apart (D : Matrix X X ℝ) (U : Matrix Y Y ℝ) :=
  fromBlocks D 0 0 U

def shear (D : Matrix X X ℝ) (E : Matrix X Y ℝ) :=
  fromBlocks (1 : Matrix X X ℝ) (-(D⁻¹ * E)) 0 (1 : Matrix Y Y ℝ)

theorem shear_det (D : Matrix X X ℝ) (E : Matrix X Y ℝ) : (shear D E).det = 1 := by
  rw [shear,det_fromBlocks_zero₂₁,det_one,det_one,mul_one]

theorem shear_unit (D : Matrix X X ℝ) (E : Matrix X Y ℝ) : IsUnit (shear D E) := by
  rw [isUnit_iff_isUnit_det,shear_det]
  exact isUnit_one

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem block_pos (ha : (joined D E U).PosDef) : D.PosDef :=
  DDM.Schur.interior_pos ha

omit [DecidableEq Y] in
theorem reduced_pos (ha : (joined D E U).PosDef) : (DDM.Schur.S D E U).PosDef :=
  DDM.Schur.positive ha

theorem right_eliminate (hd : D.PosDef) (E : Matrix X Y ℝ) (W : Matrix Y Y ℝ) :
    joined D E W * shear D E = fromBlocks D 0 Eᴴ (DDM.Schur.S D E W) := by
  have hi := D.mul_nonsing_inv (D.isUnit_iff_isUnit_det.mp hd.isUnit)
  simp only [joined,shear,fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,add_zero,
    Matrix.mul_neg,← Matrix.mul_assoc,hi,Matrix.one_mul,neg_add_cancel,DDM.Schur.S,
    sub_eq_neg_add]

theorem simultaneous (hd : D.PosDef) (E : Matrix X Y ℝ) (W : Matrix Y Y ℝ) :
    pull (shear D E) (joined D E W) = apart D (DDM.Schur.S D E W) := by
  rw [pull,Matrix.mul_assoc,right_eliminate hd]
  have hi := D.nonsing_inv_mul (D.isUnit_iff_isUnit_det.mp hd.isUnit)
  simp only [apart,shear,fromBlocks_conjTranspose,conjTranspose_one,conjTranspose_zero,
    conjTranspose_neg,conjTranspose_mul,hd.inv.1.eq,fromBlocks_multiply,Matrix.one_mul,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.neg_mul,Matrix.mul_assoc,hi,
    Matrix.mul_one,neg_add_cancel]

theorem diagonal_pos (ha : (joined D E U).PosDef) :
    (apart D (DDM.Schur.S D E U)).PosDef := by
  rw [← simultaneous (block_pos ha)]
  exact pull_pos (shear_unit _ _) ha

theorem diagonal_project (ha : (apart D U).PosDef) (hu : U.PosDef) (W : Matrix Y Y ℝ) :
    project (apart D U) (apart D W) = apart 1 (project U W) := by
  apply cancel_left ha.isUnit
  rw [projection ha]
  simp only [apart,fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,
    zero_add,add_zero,projection hu]

theorem diagonal_gram (hd : D.PosDef) (ha : (apart D U).PosDef) (hu : U.PosDef)
    (W : Matrix Y Y ℝ) : gram (apart D U) (apart D W) = apart D (gram U W) := by
  rw [gram,diagonal_project ha hu]
  simp only [gram,apart,fromBlocks_conjTranspose,hd.1.eq,conjTranspose_zero,
    fromBlocks_multiply,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

theorem split_gram (ha : (joined D E U).PosDef) (W : Matrix Y Y ℝ) :
    pull (shear D E) (gram (joined D E U) (joined D E W)) =
      apart D (gram (DDM.Schur.S D E U) (DDM.Schur.S D E W)) := by
  rw [← gram_change ha (shear_unit D E)]
  change gram (pull (shear D E) (joined D E U)) (pull (shear D E) (joined D E W)) = _
  rw [simultaneous (block_pos ha),simultaneous (block_pos ha),
    diagonal_gram (block_pos ha) (diagonal_pos ha) (reduced_pos ha)]

omit [DecidableEq X] [DecidableEq Y] in
theorem quadratic (D : Matrix X X ℝ) (U : Matrix Y Y ℝ) (x : X → ℝ) (y : Y → ℝ) :
    Q (apart D U) (Sum.elim x y) = Q D x + Q U y := by
  simp [Q,apart,fromBlocks_mulVec]

end DDM.CommonBlock
```

</details>

### PatchMinimum graph

Split the bound, handle a missing block and compute the sharp lower gain.

<p id="chapter-route-24" align="center"><a href="../../Visualization/routes/chapter-route-24.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-24-mobile.svg"><img src="../../Visualization/routes/chapter-route-24.svg" width="1080" alt="The local inf–sup constant"></picture></a></p><p><strong>Fig. A4.</strong> The local inf–sup constant.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    threshold --> diagonal_bound
    inf_sup --> threshold
    squared --> inf_sup
    local_min --> squared
    local_min --> same_square
    empty_exterior --> squared
    empty_exterior --> same_square
    empty_patch --> inf_sup
    empty_patch --> same_square
```</pre></details>

<details>
<summary>Lean 4 · PatchMinimum</summary>

```lean4 PatchMinimum
module
public import CommonBlock

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.TraceRatio DDM.TraceChange DDM.CommonBlock
namespace DDM.PatchMinimum

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {D : Matrix X X ℝ} {E : Matrix X Y ℝ} {U V W : Matrix Y Y ℝ} {s : ℝ}

theorem diagonal_bound (hd : D.PosDef) :
    Bound (apart D V) (apart D W) s ↔ (Nonempty X → s ≤ 1) ∧ Bound V W s := by
  constructor
  · intro h
    constructor
    · intro hex
      obtain ⟨x,hx⟩ := has_input (I := X)
      have t := h (Sum.elim x 0)
      rw [quadratic,quadratic] at t
      have k : s * Q D x ≤ Q D x := by simpa [Q] using t
      exact le_of_mul_le_mul_right (k.trans_eq (one_mul _).symm) (pos hd hx)
    · intro y
      have t := h (Sum.elim 0 y)
      rw [quadratic,quadratic] at t
      simpa [Q] using t
  · rintro ⟨hx,hy⟩ z
    have hh (x : X → ℝ) : s * Q D x ≤ Q D x := by
      cases isEmpty_or_nonempty X with
      | inl he =>
        have hz : x = 0 := funext fun i => isEmptyElim i
        simp [hz,Q]
      | inr hne =>
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hx hne) (nonneg hd.posSemidef x)
    rw [← Sum.elim_comp_inl_inr z,quadratic,quadratic,mul_add]
    exact add_le_add (hh _) (hy _)

variable [DecidableEq X] [DecidableEq Y]

theorem threshold (ha : (joined D E U).PosDef) (V W : Matrix Y Y ℝ) :
    Bound (joined D E V) (gram (joined D E U) (joined D E W)) s ↔
      (Nonempty X → s ≤ 1) ∧
      Bound (DDM.Schur.S D E V) (gram (DDM.Schur.S D E U) (DDM.Schur.S D E W)) s := by
  rw [← bound_iff (shear_unit D E),simultaneous (block_pos ha),split_gram ha,
    diagonal_bound (block_pos ha)]

theorem inf_sup (ha : (joined D E U).PosDef) (hb : (joined D E V).PosDef)
    (W : Matrix Y Y ℝ) :
    Pairing (joined D E U) (joined D E V) (joined D E W) s ↔
      (Nonempty X → s ≤ 1) ∧
      Pairing (DDM.Schur.S D E U) (DDM.Schur.S D E V) (DDM.Schur.S D E W) s := by
  rw [pairing_iff ha hb,threshold ha,pairing_iff (reduced_pos ha) (reduced_pos hb)]

theorem squared [Nonempty Y] (ha : (joined D E U).PosDef) (hb : (joined D E V).PosDef)
    (W : Matrix Y Y ℝ) :
    s ≤ (gain (joined D E U) (joined D E V) (joined D E W))^2 ↔
      (Nonempty X → s ≤ 1) ∧
      s ≤ (gain (DDM.Schur.S D E U) (DDM.Schur.S D E V) (DDM.Schur.S D E W))^2 := by
  rw [exact_threshold ha hb,inf_sup ha hb,exact_threshold (reduced_pos ha) (reduced_pos hb)]

theorem same_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, t ≤ a^2 ↔ t ≤ b^2) : a = b := by
  have he := le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
  exact (sq_eq_sq₀ ha hb).mp he

theorem local_min [Nonempty X] [Nonempty Y]
    (ha : (joined D E U).PosDef) (hb : (joined D E V).PosDef) (W : Matrix Y Y ℝ) :
    gain (joined D E U) (joined D E V) (joined D E W) =
      min 1 (gain (DDM.Schur.S D E U) (DDM.Schur.S D E V) (DDM.Schur.S D E W)) := by
  apply same_square
  · exact Real.sqrt_nonneg _
  · exact (le_min zero_le_one (Real.sqrt_nonneg _))
  intro t
  rw [squared ha hb]
  let b := gain (DDM.Schur.S D E U) (DDM.Schur.S D E V) (DDM.Schur.S D E W)
  have hn : 0 ≤ b := Real.sqrt_nonneg _
  have hm : (min 1 b)^2 = min 1 (b^2) := by
    rcases le_total 1 b with h|h
    · rw [min_eq_left h,min_eq_left (one_le_pow₀ h),one_pow]
    · rw [min_eq_right h,min_eq_right (pow_le_one₀ hn h)]
  rw [hm,le_min_iff]
  exact and_congr_left' ⟨fun h => h inferInstance,fun h _ => h⟩

theorem empty_exterior [IsEmpty X] [Nonempty Y]
    (ha : (joined D E U).PosDef) (hb : (joined D E V).PosDef) (W : Matrix Y Y ℝ) :
    gain (joined D E U) (joined D E V) (joined D E W) =
      gain (DDM.Schur.S D E U) (DDM.Schur.S D E V) (DDM.Schur.S D E W) := by
  apply same_square
  · exact Real.sqrt_nonneg _
  · exact (Real.sqrt_nonneg _)
  intro t
  rw [squared ha hb]
  exact and_iff_right (fun h => isEmptyElim h.some)

theorem empty_patch [Nonempty X] [IsEmpty Y] (ha : (joined D E U).PosDef)
    (hb : (joined D E V).PosDef) (W : Matrix Y Y ℝ) :
    gain (joined D E U) (joined D E V) (joined D E W) = 1 := by
  apply same_square
  · exact Real.sqrt_nonneg _
  · exact zero_le_one
  intro t
  rw [exact_threshold ha hb,inf_sup ha hb,one_pow]
  constructor
  · exact fun h => h.1 inferInstance
  · intro ht
    refine ⟨fun _ => ht,?_⟩
    intro x hx
    have hz : x = 0 := funext fun i => isEmptyElim i
    simp [hz,Q] at hx

end DDM.PatchMinimum
```

</details>

### PatchSpectrum graph

Mass factors turn the variational problem into an ordinary one. The normalized determinant separates the exterior factor for every real parameter.

<p id="chapter-route-25" align="center"><a href="../../Visualization/routes/chapter-route-25.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-25-mobile.svg"><img src="../../Visualization/routes/chapter-route-25.svg" width="1080" alt="Generalized eigenvalues on a patch"></picture></a></p><p><strong>Fig. A5.</strong> Generalized eigenvalues on a patch. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    pencil_gram --> pencil_change
    normal_unit --> factor_unit
    normalize --> factor_unit
    gain_formula --> normal_unit
    gain_formula --> normalize
    spectrum_formula --> pencil_gram
    spectrum_formula --> normal_unit
    spectrum_formula --> normalize
    spectrum_formula --> gram_one
    spectrum_split --> pencil_change
    spectrum_split --> apart_pencil
    all_modes --> spectrum_formula
    all_modes --> spectrum_split
```</pre></details>

<details>
<summary>Lean 4 · PatchSpectrum</summary>

```lean4 PatchSpectrum
module
public import PatchMinimum

@[expose] public section
noncomputable section
open Matrix DDM.TraceRatio DDM.TraceChange DDM.CommonBlock
namespace DDM.PatchSpectrum

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B C G P R : Matrix I I ℝ}

def pencil (B G : Matrix I I ℝ) (t : ℝ) :=
  (t • B - G).det / B.det

theorem pencil_change (hr : IsUnit R) (B G : Matrix I I ℝ) (t : ℝ) :
    pencil (pull R B) (pull R G) t = pencil B G t := by
  have h : t • pull R B - pull R G = pull R (t • B - G) := by
    simp only [pull,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hn : R.det ≠ 0 := (R.isUnit_iff_isUnit_det.mp hr).ne_zero
  rw [pencil,pencil,h]
  simp only [pull,det_mul,det_conjTranspose,star_trivial]
  rw [mul_div_mul_right _ _ hn,mul_div_mul_left _ _ hn]

theorem pencil_gram (ha : A.PosDef) (hp : IsUnit P) (hr : IsUnit R)
    (B C : Matrix I I ℝ) (t : ℝ) :
    pencil (pull R B) (gram (pull P A) (Pᴴ * C * R)) t = pencil B (gram A C) t := by
  rw [gram_change ha hp,pencil_change hr]

def factor (A L : Matrix I I ℝ) : Prop := A = L * Lᴴ

theorem factor_unit {L : Matrix I I ℝ} (ha : A.PosDef) (h : factor A L) : IsUnit L := by
  rw [isUnit_iff_isUnit_det]
  have he := ha.det_pos
  unfold factor at h
  rw [h,det_mul,det_conjTranspose,star_trivial] at he
  exact isUnit_iff_ne_zero.mpr (fun hz => by simp [hz] at he)

theorem normal_unit {L : Matrix I I ℝ} (ha : A.PosDef) (h : factor A L) :
    IsUnit (Lᴴ⁻¹) := by
  rw [isUnit_nonsing_inv_iff,isUnit_conjTranspose]
  exact factor_unit ha h

theorem normalize {L : Matrix I I ℝ} (ha : A.PosDef) (h : factor A L) :
    pull (Lᴴ⁻¹) A = 1 := by
  have hu := factor_unit ha h
  have hv : IsUnit Lᴴ := by rwa [isUnit_conjTranspose]
  unfold factor at h
  rw [pull,h,conjTranspose_nonsing_inv,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,L.nonsing_inv_mul (L.isUnit_iff_isUnit_det.mp hu),
    Matrix.one_mul,Lᴴ.mul_nonsing_inv (Lᴴ.isUnit_iff_isUnit_det.mp hv)]

def white (L C R : Matrix I I ℝ) := L⁻¹ * C * Rᴴ⁻¹

def least (M : Matrix I I ℝ) := gain 1 1 M

theorem gain_formula [Nonempty I] {L : Matrix I I ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hl : factor A L) (hr : factor B R) (C : Matrix I I ℝ) :
    gain A B C = least (white L C R) := by
  have h := gain_change ha hb (normal_unit ha hl) (normal_unit hb hr) C
  rw [normalize ha hl,normalize hb hr,conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose] at h
  exact h.symm

theorem gram_one (M : Matrix I I ℝ) : gram 1 M = Mᴴ * M := by
  have h := projection (Matrix.PosDef.one (n := I) (R := ℝ)) M
  rw [Matrix.one_mul] at h
  rw [gram,h]

def squaredSpectrum (M : Matrix I I ℝ) (t : ℝ) :=
  (t • (1 : Matrix I I ℝ) - Mᴴ * M).det

theorem spectrum_formula {L : Matrix I I ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hl : factor A L) (hr : factor B R)
    (C : Matrix I I ℝ) (t : ℝ) :
    squaredSpectrum (white L C R) t = pencil B (gram A C) t := by
  have h := pencil_gram ha (normal_unit ha hl) (normal_unit hb hr) B C t
  rw [normalize ha hl,normalize hb hr,conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose,gram_one,pencil,det_one,div_one] at h
  exact h

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {D : Matrix X X ℝ} {E : Matrix X Y ℝ} {U V W : Matrix Y Y ℝ}

theorem apart_pencil (hd : D.PosDef) (V W : Matrix Y Y ℝ) (t : ℝ) :
    pencil (apart D V) (apart D W) t = (t-1)^Fintype.card X * pencil V W t := by
  have he : t • apart D V - apart D W = apart ((t-1) • D) (t • V - W) := by
    rw [sub_smul,one_smul]
    simp only [apart,sub_eq_add_neg,fromBlocks_smul,fromBlocks_neg,
      fromBlocks_add,smul_zero,neg_zero,add_zero]
  rw [pencil,he,pencil,apart,apart,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,det_smul]
  rw [mul_assoc,mul_div_assoc,mul_div_mul_left _ _ hd.det_pos.ne']

theorem spectrum_split (ha : (joined D E U).PosDef) (V W : Matrix Y Y ℝ) (t : ℝ) :
    pencil (joined D E V) (gram (joined D E U) (joined D E W)) t =
      (t-1)^Fintype.card X *
        pencil (DDM.Schur.S D E V) (gram (DDM.Schur.S D E U) (DDM.Schur.S D E W)) t := by
  rw [← pencil_change (shear_unit D E),simultaneous (block_pos ha),split_gram ha,
    apart_pencil (block_pos ha)]

theorem all_modes (ha : (joined D E U).PosDef) (hb : (joined D E V).PosDef)
    {L R : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} {l r : Matrix Y Y ℝ}
    (hl : factor (joined D E U) L) (hr : factor (joined D E V) R)
    (hu : factor (DDM.Schur.S D E U) l) (hv : factor (DDM.Schur.S D E V) r)
    (W : Matrix Y Y ℝ) (t : ℝ) :
    squaredSpectrum (white L (joined D E W) R) t =
      (t-1)^Fintype.card X * squaredSpectrum (white l (DDM.Schur.S D E W) r) t := by
  rw [spectrum_formula ha hb hl hr,spectrum_split ha,
    spectrum_formula (reduced_pos ha) (reduced_pos hb) hu hv]

end DDM.PatchSpectrum
```

</details>

### MassFactor graph

Construct a real square factor by induction for each positive definite matrix, including dimension zero. This does not prescribe a numerical factorization.

<p id="chapter-route-26" align="center"><a href="../../Visualization/routes/chapter-route-26.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-26-mobile.svg"><img src="../../Visualization/routes/chapter-route-26.svg" width="1080" alt="A square factor of the mass matrix"></picture></a></p><p><strong>Fig. A6.</strong> A square factor of the mass matrix.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    combine --> block_form
    combine --> undo
    exists_factor --> relabel
    exists_factor --> unit_case
    exists_factor --> combine
```</pre></details>

<details>
<summary>Lean 4 · MassFactor</summary>

```lean4 MassFactor
module
public import PatchSpectrum

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.TraceRatio DDM.TraceChange DDM.CommonBlock DDM.PatchSpectrum
namespace DDM.MassFactor

def ExistsOn (X : Type) [Fintype X] : Prop :=
  ∀ A : Matrix X X ℝ, A.PosDef → ∃ L, factor A L

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem relabel (e : X ≃ Y) (h : ExistsOn X) : ExistsOn Y := by
  intro A ha
  obtain ⟨L,hL⟩ := h _ (ha.submatrix e.injective)
  refine ⟨L.submatrix e.symm e.symm,?_⟩
  rw [factor,conjTranspose_submatrix,submatrix_mul_equiv,← (show A.submatrix e e = _ from hL)]
  ext i j
  simp

omit [Fintype X] [Fintype Y] in
theorem block_form {A : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} (ha : A.PosDef) :
    A = joined A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₂ := by
  have ht : A.toBlocks₂₁ = A.toBlocks₁₂ᴴ := by
    ext i j
    exact (ha.1.apply (Sum.inr i) (Sum.inl j)).symm
  rw [joined,← ht,fromBlocks_toBlocks]

theorem unit_case : ExistsOn PUnit.{1} := by
  intro A ha
  let x := A PUnit.unit PUnit.unit
  have hp : 0 < x := ha.diag_pos
  refine ⟨Matrix.of (fun _ _ => Real.sqrt x),?_⟩
  unfold factor
  ext i j
  cases i
  cases j
  simpa [Matrix.mul_apply, ← sq] using (Real.sq_sqrt hp.le).symm

theorem undo [DecidableEq X] {A P L : Matrix X X ℝ} (hp : IsUnit P)
    (h : factor (pull P A) L) : factor A (P⁻¹ᴴ * L) := by
  have hi := P.mul_nonsing_inv (P.isUnit_iff_isUnit_det.mp hp)
  have hj : P⁻¹ᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul,hi,conjTranspose_one]
  unfold factor at *
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc L,← h,pull,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hj,Matrix.one_mul,Matrix.mul_assoc,hi,Matrix.mul_one]

theorem combine (hx : ExistsOn X) (hy : ExistsOn Y) : ExistsOn (X ⊕ Y) := by
  classical
  intro A ha
  let D := A.toBlocks₁₁
  let E := A.toBlocks₁₂
  let U := A.toBlocks₂₂
  have ht : A = joined D E U := block_form ha
  have hk : (joined D E U).PosDef := ht ▸ ha
  have hd := block_pos hk
  obtain ⟨L,hL⟩ := hx _ hd
  obtain ⟨R,hR⟩ := hy _ (reduced_pos hk)
  refine ⟨_,undo (shear_unit D E) (L := apart L R) ?_⟩
  rw [ht,simultaneous hd]
  unfold factor at *
  simp only [apart,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rw [← hL,← hR]

theorem exists_factor (A : Matrix X X ℝ) (ha : A.PosDef) : ∃ L, factor A L := by
  have h : ExistsOn X := by
    refine Fintype.induction_empty_option (P := fun t => ExistsOn t) ?_ ?_ ?_ X
    · intro α β _ e ih
      let _ := Fintype.ofEquiv β e.symm
      exact relabel e ih
    · intro M _
      exact ⟨M,Subsingleton.elim _ _⟩
    · intro α _ ih
      exact relabel (Equiv.optionEquivSumPUnit α).symm (combine ih unit_case)
  exact h A ha

theorem least_variational [DecidableEq X] (M : Matrix X X ℝ) :
    least M = Real.sqrt (sInf {r | ∃ x : X → ℝ, x ≠ 0 ∧
      r = ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)}) := by
  simp only [least,gain,bottom,values,gram_one,Q,← mulVec_mulVec,
    DDM.Substructure.scatter,one_mulVec]

end DDM.MassFactor
```

</details>

### PatchSupport graph

Turn the row and column support condition into simultaneous block structure. Only one exterior correction is needed.

<p id="chapter-route-27" align="center"><a href="../../Visualization/routes/chapter-route-27.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-27-mobile.svg"><img src="../../Visualization/routes/chapter-route-27.svg" width="1080" alt="Restriction to a common patch"></picture></a></p><p><strong>Fig. A7.</strong> Restriction to a common patch.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    assembled --> additive
    reduced_definite --> shared
    transfer --> shared
    localized --> reduced_definite
    localized --> transfer
    complete_spectrum --> shared
    complete_spectrum --> reduced_definite
    reduction_exists --> reduced_definite
    reduction_exists --> localized
```</pre></details>

<details>
<summary>Lean 4 · PatchSupport</summary>

```lean4 PatchSupport
module
public import MassFactor

@[expose] public section
noncomputable section
open Matrix DDM.TraceRatio DDM.CommonBlock DDM.PatchSpectrum DDM.MassFactor
namespace DDM.PatchSupport

variable {X Y : Type}
variable {A B C : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}

def Local (A T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) : Prop :=
  ∀ (i : X) (j : X ⊕ Y),
    T (Sum.inl i) j = A (Sum.inl i) j ∧ T j (Sum.inl i) = A j (Sum.inl i)

theorem additive {A' B' : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}
    (h : Local A B) (g : Local A' B') : Local (A + A') (B + B') := by
  intro i j
  exact ⟨congrArg₂ (· + ·) (h i j).1 (g i j).1,congrArg₂ (· + ·) (h i j).2 (g i j).2⟩

theorem assembled {ι : Type} (s : Finset ι)
    (A B : ι → Matrix (X ⊕ Y) (X ⊕ Y) ℝ)
    (h : ∀ i ∈ s, Local (A i) (B i)) :
    Local (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Local]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact additive (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem shared (ha : A.PosDef) (h : Local A B) :
    B = joined A.toBlocks₁₁ A.toBlocks₁₂ B.toBlocks₂₂ := by
  ext i j
  cases i with
  | inl k =>
    have he := (h k j).1
    cases j <;> exact he
  | inr k =>
    cases j with
    | inl j => exact (h j (Sum.inr k)).2.trans (ha.1.apply _ _).symm
    | inr _ => rfl

variable [Fintype X] [DecidableEq X]

def reduced (A T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) :=
  DDM.Schur.S A.toBlocks₁₁ A.toBlocks₁₂ T.toBlocks₂₂

theorem update (A T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) :
    reduced A T = reduced A A + (T.toBlocks₂₂ - A.toBlocks₂₂) := by
  unfold reduced DDM.Schur.S
  abel

variable [Fintype Y]

theorem reduced_definite (ha : A.PosDef) (hb : B.PosDef) (h : Local A B) :
    (reduced A B).PosDef := by
  apply reduced_pos
  rwa [← shared ha h]

variable [DecidableEq Y]

theorem transfer [Nonempty X] [Nonempty Y] (ha : A.PosDef) (hb : B.PosDef)
    (hB : Local A B) (hC : Local A C) :
    gain A B C = min 1 (gain (reduced A A) (reduced A B) (reduced A C)) := by
  have hu : (joined A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₂).PosDef := by
    rwa [← block_form ha]
  have hv : (joined A.toBlocks₁₁ A.toBlocks₁₂ B.toBlocks₂₂).PosDef := by
    rwa [← shared ha hB]
  have ht := DDM.PatchMinimum.local_min hu hv C.toBlocks₂₂
  rw [← block_form ha,← shared ha hB,← shared ha hC] at ht
  exact ht

theorem localized [Nonempty X] [Nonempty Y] (ha : A.PosDef) (hb : B.PosDef)
    (hB : Local A B) (hC : Local A C) {l r : Matrix Y Y ℝ}
    (hl : factor (reduced A A) l) (hr : factor (reduced A B) r) :
    gain A B C = min 1 (least (white l (reduced A C) r)) := by
  have hu := reduced_definite ha ha (show Local A A from fun _ _ => ⟨rfl,rfl⟩)
  have hv := reduced_definite ha hb hB
  rw [transfer ha hb hB hC,gain_formula hu hv hl hr]

theorem complete_spectrum (ha : A.PosDef) (hb : B.PosDef)
    (hB : Local A B) (hC : Local A C)
    {L R : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} {l r : Matrix Y Y ℝ}
    (hl : factor A L) (hr : factor B R)
    (hu : factor (reduced A A) l) (hv : factor (reduced A B) r) (t : ℝ) :
    squaredSpectrum (white L C R) t =
      (t-1)^Fintype.card X * squaredSpectrum (white l (reduced A C) r) t := by
  have h0 := reduced_definite ha ha (show Local A A from fun _ _ => ⟨rfl,rfl⟩)
  have h1 := reduced_definite ha hb hB
  rw [spectrum_formula ha hb hl hr,spectrum_formula h0 h1 hu hv]
  have hd : (joined A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₂).PosDef := by
    rwa [← block_form ha]
  have ht := spectrum_split hd B.toBlocks₂₂ C.toBlocks₂₂ t
  rw [← block_form ha,← shared ha hB,← shared ha hC] at ht
  exact ht

theorem reduction_exists [Nonempty X] [Nonempty Y] (ha : A.PosDef) (hb : B.PosDef)
    (hB : Local A B) (hC : Local A C) :
    ∃ l r, factor (reduced A A) l ∧ factor (reduced A B) r ∧
      gain A B C = min 1 (least (white l (reduced A C) r)) := by
  obtain ⟨l,hl⟩ := exists_factor (reduced A A)
    (reduced_definite ha ha (fun _ _ => ⟨rfl,rfl⟩))
  obtain ⟨r,hr⟩ := exists_factor (reduced A B) (reduced_definite ha hb hB)
  exact ⟨l,r,hl,hr,localized ha hb hB hC hl hr⟩

end DDM.PatchSupport
```

</details>

### LeastMode graph

Reuse the extremal mode theorem for a shifted Gram matrix. The least squared gain is attained and equals the smallest real root, even for a singular mixed matrix.

<p id="chapter-route-28" align="center"><a href="../../Visualization/routes/chapter-route-28.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-28-mobile.svg"><img src="../../Visualization/routes/chapter-route-28.svg" width="1080" alt="The least trace mode"></picture></a></p><p><strong>Fig. A8.</strong> The least trace mode.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    mode_iff --> kernel_iff
    optimal_mode --> attained
    smallest_root --> attained
    smallest_root --> mode_iff
    smallest_root --> optimal_mode
    localized_root --> smallest_root
```</pre></details>

<details>
<summary>Lean 4 · LeastMode</summary>

```lean4 LeastMode
module
public import PatchSupport
public import DDM.SharpDN

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.TraceRatio DDM.PatchSpectrum
namespace DDM.LeastMode

variable {I : Type} [Fintype I] [DecidableEq I]

theorem attained [Nonempty I] (M : Matrix I I ℝ) :
    Bound 1 (Mᴴ * M) ((least M)^2) ∧
    ∃ u : I → ℝ, u ≠ 0 ∧ Q (Mᴴ * M) u = (least M)^2 * Q 1 u := by
  have hp : (1 : Matrix I I ℝ).PosDef := Matrix.PosDef.one
  have hq := posSemidef_conjTranspose_mul_self M
  obtain ⟨a,_,ha,h⟩ := DDM.SharpDN.extrema hp hq
  obtain ⟨u,hu,he⟩ := h.2.2.2.1
  have add (x : I → ℝ) : Q (1 + Mᴴ * M) x = Q 1 x + Q (Mᴴ * M) x := by
    rw [Q,add_mulVec,dotProduct_add]
    rfl
  have lo : Bound 1 (Mᴴ * M) (a-1) := by
    intro x
    have t := (h.2.2.1 x).1
    rw [add] at t
    linarith only [t]
  rw [add] at he
  have eq : Q (Mᴴ * M) u = (a-1)*Q 1 u := by linarith only [he]
  have ht (s : ℝ) : s ≤ (least M)^2 ↔ Bound 1 (Mᴴ * M) s := by
    rw [least,exact_threshold hp hp,pairing_iff hp hp,gram_one]
  have hk : (least M)^2 = a-1 := by
    refine le_antisymm ?_ ((ht _).mpr lo)
    apply le_of_mul_le_mul_right _ (pos hp hu)
    exact (((ht _).mp le_rfl) u).trans_eq eq
  rw [hk]
  exact ⟨lo,u,hu,eq⟩

theorem kernel_iff (H : Matrix I I ℝ) :
    H.det = 0 ↔ ∃ x : I → ℝ, x ≠ 0 ∧ H *ᵥ x = 0 := by
  constructor
  · intro he
    have hn : ¬Function.Injective H.mulVec := by
      rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,he]
      exact not_isUnit_zero
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨x,y,heq,hne⟩ := hn
    exact ⟨x-y,sub_ne_zero.mpr hne,by rw [mulVec_sub,heq,sub_self]⟩
  · rintro ⟨x,hx,h⟩
    by_contra hd
    have hunit := H.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    apply hx
    exact (mulVec_injective_iff_isUnit.mpr hunit) (h.trans (mulVec_zero H).symm)

theorem mode_iff (M : Matrix I I ℝ) (t : ℝ) :
    squaredSpectrum M t = 0 ↔
      ∃ x : I → ℝ, x ≠ 0 ∧ (Mᴴ * M) *ᵥ x = t • x := by
  rw [squaredSpectrum,kernel_iff]
  simp only [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero,eq_comm (a := t • _)]

theorem optimal_mode [Nonempty I] (M : Matrix I I ℝ) :
    ∃ u : I → ℝ, u ≠ 0 ∧ (Mᴴ * M) *ᵥ u = (least M)^2 • u := by
  obtain ⟨hb,u,hu,he⟩ := attained M
  have hp : (1 : Matrix I I ℝ).PosDef := Matrix.PosDef.one
  have hd : (Mᴴ * M - (least M)^2 • (1 : Matrix I I ℝ)).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,fun x => ?_⟩
    · unfold IsHermitian
      rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hp.1.eq,
        (posSemidef_conjTranspose_mul_self M).1.eq]
    · rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      exact sub_nonneg.mpr (hb x)
  have hz : star u ⬝ᵥ ((Mᴴ * M - (least M)^2 • (1 : Matrix I I ℝ)) *ᵥ u) = 0 := by
    rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr he
  have ht := hd.dotProduct_mulVec_zero_iff.mp hz
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at ht
  exact ⟨u,hu,ht⟩

theorem smallest_root [Nonempty I] (M : Matrix I I ℝ) :
    IsLeast {t : ℝ | squaredSpectrum M t = 0} ((least M)^2) := by
  refine ⟨(mode_iff _ _).mpr (optimal_mode M),?_⟩
  intro t ht
  obtain ⟨x,hx,he⟩ := (mode_iff _ _).mp ht
  apply le_of_mul_le_mul_right _ (pos (Matrix.PosDef.one : (1 : Matrix I I ℝ).PosDef) hx)
  apply ((attained M).1 x).trans_eq
  rw [Q,he,dotProduct_smul,smul_eq_mul,Q,one_mulVec]

open DDM.PatchSupport

theorem localized_root {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {A B C L R : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} {l r : Matrix Y Y ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hB : Local A B) (hC : Local A C)
    (hL : factor A L) (hR : factor B R)
    (hl : factor (reduced A A) l) (hr : factor (reduced A B) r) :
    IsLeast {t : ℝ | squaredSpectrum (white L C R) t = 0}
      ((min 1 (least (white l (reduced A C) r)))^2) := by
  rw [← localized ha hb hB hC hl hr,gain_formula ha hb hL hR]
  exact smallest_root _

end DDM.LeastMode
```

</details>

### CellTransfer graph

Read free nodes and impose zero on fixed nodes. Coverage makes the combined restriction injective. Positive local masses give a positive definite assembly. Changed cells preserve every exterior row and column.

<p id="chapter-route-29" align="center"><a href="../../Visualization/routes/chapter-route-29.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-29-mobile.svg"><img src="../../Visualization/routes/chapter-route-29.svg" width="1080" alt="Transfer of cell values"></picture></a></p><p><strong>Fig. A9.</strong> Transfer of cell values.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    detected --> read_node
    definite --> detected
    definite --> energy
    support --> on_cell
```</pre></details>

<details>
<summary>Lean 4 · CellTransfer</summary>

```lean4 CellTransfer
module
public import LeastMode

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.TraceRatio DDM.PatchSupport
namespace DDM.CellTransfer

variable {I J K : Type} [DecidableEq I]

def rows (p : J → Option I) : Matrix J I ℝ :=
  Matrix.of fun a i => if p a = some i then 1 else 0

def Covers (p : K → J → Option I) := ∀ i : I, ∃ e a, p e a = some i

variable [Fintype I]

theorem read_node {p : J → Option I} {a : J} {i : I}
    (h : p a = some i) (x : I → ℝ) : (rows p *ᵥ x) a = x i := by
  simp [mulVec,dotProduct,rows,h]

theorem fixed_node {p : J → Option I} {a : J}
    (h : p a = none) (x : I → ℝ) : (rows p *ᵥ x) a = 0 := by
  simp [mulVec,dotProduct,rows,h]

theorem detected {p : K → J → Option I} (h : Covers p)
    {x : I → ℝ} (hx : x ≠ 0) : ∃ e, rows (p e) *ᵥ x ≠ 0 := by
  by_contra! hn
  apply hx
  funext i
  obtain ⟨e,a,he⟩ := h i
  rw [← read_node he x,hn e]
  rfl

variable [Fintype J] [Fintype K]

def assemble (p : K → J → Option I) (T : K → Matrix J J ℝ) :=
  ∑ e, (rows (p e))ᴴ * T e * rows (p e)

theorem energy (p : K → J → Option I) (T : K → Matrix J J ℝ) (x : I → ℝ) :
    Q (assemble p T) x = ∑ e, Q (T e) (rows (p e) *ᵥ x) := by
  rw [Q,assemble,sum_mulVec,dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec,DDM.Substructure.scatter]
  rfl

theorem definite {p : K → J → Option I} {T : K → Matrix J J ℝ}
    (hp : Covers p) (ht : ∀ e, (T e).PosDef) : (assemble p T).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,fun x hx => ?_⟩
  · unfold IsHermitian assemble
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        (ht e).1.eq,Matrix.mul_assoc]
  · rw [star_trivial]
    change 0 < Q (assemble p T) x
    rw [energy]
    obtain ⟨e,he⟩ := detected hp hx
    exact Finset.sum_pos' (fun k _ => nonneg (ht k).posSemidef _)
      ⟨e,Finset.mem_univ _,pos (ht e) he⟩

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def Inside (p : J → Option (X ⊕ Y)) :=
  ∀ a i, p a ≠ some (Sum.inl i)

theorem on_cell {p : J → Option (X ⊕ Y)} {A B : Matrix J J ℝ}
    (h : A = B ∨ Inside p) :
    Local ((rows p)ᴴ * A * rows p) ((rows p)ᴴ * B * rows p) := by
  rcases h with h|h
  · subst B
    exact fun _ _ => ⟨rfl,rfl⟩
  intro i j
  have hi (a : J) := h a i
  simp [Matrix.mul_apply,rows,hi]

theorem support {p : K → J → Option (X ⊕ Y)} {A B : K → Matrix J J ℝ}
    (h : ∀ e, A e = B e ∨ Inside (p e)) :
    Local (assemble p A) (assemble p B) :=
  assembled _ _ _ (fun i _ => on_cell (h i))

end DDM.CellTransfer
```

</details>

### TraceTables graph

Check all three nine-node matrices against the two triangle orientations and the mixed subdivision form for arbitrary coefficients.

<p id="chapter-route-30" align="center"><a href="../../Visualization/routes/chapter-route-30.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-30-mobile.svg"><img src="../../Visualization/routes/chapter-route-30.svg" width="1080" alt="Element matrices on a nine-node patch"></picture></a></p><p><strong>Fig. A10.</strong> Element matrices on a nine-node patch.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    left_form --> patch
    left_form --> leftTable
    right_form --> patch
    right_form --> rightTable
    cross_form --> patch
    cross_form --> crossTable
```</pre></details>

<details>
<summary>Lean 4 · TraceTables</summary>

```lean4 TraceTables
module
public import CrossedCell

@[expose] public section
noncomputable section
open Matrix DDM.CrossedCell
namespace DDM.TraceTables

def patch (x : Fin 9 → ℝ) : Patch :=
  ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8⟩

def leftTable : Matrix (Fin 9) (Fin 9) ℝ :=
  (1/720 : ℝ) • !![24,-2,-4,-2,0,-8,-8,0,0;
    -2,12,-2,0,0,0,0,0,-8;
    -4,-2,24,-2,-8,0,0,-8,0;
    -2,0,-2,12,0,0,0,0,-8;
    0,0,-8,0,64,32,0,0,32;
    -8,0,0,0,32,64,0,0,32;
    -8,0,0,0,0,0,64,32,32;
    0,0,-8,0,0,0,32,64,32;
    0,-8,0,-8,32,32,32,32,128]

def rightTable : Matrix (Fin 9) (Fin 9) ℝ :=
  (1/720 : ℝ) • !![12,-2,0,-2,0,0,0,0,-8;
    -2,24,-2,-4,0,0,-8,-8,0;
    0,-2,12,-2,0,0,0,0,-8;
    -2,-4,-2,24,-8,-8,0,0,0;
    0,0,0,-8,64,0,0,32,32;
    0,0,0,-8,0,64,32,0,32;
    0,-8,0,0,0,32,64,0,32;
    0,-8,0,0,32,0,0,64,32;
    -8,0,-8,0,32,32,32,32,128]

def crossTable : Matrix (Fin 9) (Fin 9) ℝ :=
  (1/720 : ℝ) • !![13,-5,1,-5,14,-10,-10,14,-12;
    -1,13,-1,1,-2,-2,-2,-2,-4;
    1,-5,13,-5,-10,14,14,-10,-12;
    -1,1,-1,13,-2,-2,-2,-2,-4;
    -2,14,-2,-10,52,12,4,12,40;
    -2,14,-2,-10,12,52,12,4,40;
    -2,-10,-2,14,4,12,52,12,40;
    -2,-10,-2,14,12,4,12,52,40;
    -4,-12,-4,-12,40,40,40,40,112]

set_option maxHeartbeats 4000000 in
theorem left_form (x y : Fin 9 → ℝ) :
    x ⬝ᵥ (leftTable *ᵥ y) = DDM.CrossedCell.inner (patch x) (patch y) := by
  rw [leftTable,smul_mulVec,dotProduct_smul,smul_eq_mul]
  norm_num [mulVec,dotProduct,Fin.sum_univ_succ,DDM.CrossedCell.inner,patch,lower,upper,pair]
  ring

set_option maxHeartbeats 4000000 in
theorem right_form (x y : Fin 9 → ℝ) :
    x ⬝ᵥ (rightTable *ᵥ y) = DDM.CrossedCell.inner (turn (patch x)) (turn (patch y)) := by
  rw [rightTable,smul_mulVec,dotProduct_smul,smul_eq_mul]
  norm_num [mulVec,dotProduct,Fin.sum_univ_succ,DDM.CrossedCell.inner,turn,patch,lower,upper,pair]
  ring

set_option maxHeartbeats 4000000 in
theorem cross_form (x y : Fin 9 → ℝ) :
    x ⬝ᵥ (crossTable *ᵥ y) = cross (patch x) (patch y) := by
  rw [crossTable,smul_mulVec,dotProduct_smul,smul_eq_mul]
  norm_num [mulVec,dotProduct,Fin.sum_univ_succ,cross,patch,tile,turn,evenSide,oddSide,near,away,pair]
  ring

end DDM.TraceTables
```

</details>

### TracePositive graph

The sum of squares on each triangle separates all six coefficients. Two triangles determine all nine patch values. Both assembled cell masses are positive definite.

<p id="chapter-route-31" align="center"><a href="../../Visualization/routes/chapter-route-31.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-31-mobile.svg"><img src="../../Visualization/routes/chapter-route-31.svg" width="1080" alt="Separation by cell energies"></picture></a></p><p><strong>Fig. A11.</strong> Separation by cell energies.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    mass_zero --> separates
    realized --> exchange
    left_pos --> mass_zero
    left_pos --> realized
    right_pos --> mass_zero
    right_pos --> realized
```</pre></details>

<details>
<summary>Lean 4 · TracePositive</summary>

```lean4 TracePositive
module
public import TraceTables

@[expose] public section
noncomputable section
open Matrix DDM.CrossedCell DDM.TraceTables
namespace DDM.TracePositive

theorem separates (u : Tri) (h : normSq u = 0) :
    u.a = 0 ∧ u.b = 0 ∧ u.c = 0 ∧ u.ab = 0 ∧ u.bc = 0 ∧ u.ca = 0 := by
  have hs : 3*(u.a^2+u.b^2+u.c^2) + (u.a-u.b)^2 + (u.b-u.c)^2 + (u.c-u.a)^2 +
      (u.a-4*u.bc)^2 + (u.b-4*u.ca)^2 + (u.c-4*u.ab)^2 +
      16*(u.ab+u.bc+u.ca)^2 = 0 := by
    rw [← mul_zero (180 : ℝ),← h]
    unfold normSq pair
    ring
  have ha : u.a = 0 := by by_contra hn; exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_eq (by positivity) hs)
  have hb : u.b = 0 := by by_contra hn; exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_eq (by positivity) hs)
  have hc : u.c = 0 := by by_contra hn; exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_eq (by positivity) hs)
  simp only [ha,hb,hc,zero_sub,neg_sq] at hs
  refine ⟨ha,hb,hc,?_,?_,?_⟩ <;> by_contra hn <;> exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_eq (by positivity) hs)

theorem mass_zero (u : Patch) (h : mass u = 0) :
    u.a = 0 ∧ u.b = 0 ∧ u.c = 0 ∧ u.d = 0 ∧ u.e = 0 ∧
    u.f = 0 ∧ u.g = 0 ∧ u.h = 0 ∧ u.o = 0 := by
  change (normSq (lower u) + normSq (upper u))/2 = 0 at h
  have hl := separates (lower u) (by linarith [positive (lower u),positive (upper u)])
  have hr := separates (upper u) (by linarith [positive (lower u),positive (upper u)])
  simp only [lower,upper] at hl hr
  exact ⟨hl.1,hl.2.1,hl.2.2.1,hr.2.1,hl.2.2.2.1,hl.2.2.2.2.1,
    hr.2.2.2.1,hr.2.2.2.2.1,hl.2.2.2.2.2⟩

theorem exchange (x y : Patch) :
    DDM.CrossedCell.inner x y = DDM.CrossedCell.inner y x := by
  simp only [DDM.CrossedCell.inner,pair]
  ring

theorem realized {T : Matrix (Fin 9) (Fin 9) ℝ} (f : (Fin 9 → ℝ) → Patch)
    (he : ∀ x y, x ⬝ᵥ (T *ᵥ y) = DDM.CrossedCell.inner (f x) (f y))
    (hz : ∀ x, mass (f x) = 0 → x = 0) : T.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,fun x hx => ?_⟩
  · unfold IsHermitian
    ext i j
    have h := (he (Pi.single j 1) (Pi.single i 1)).trans
      ((exchange _ _).trans (he _ _).symm)
    simpa [mulVec,dotProduct,Pi.single_apply] using h
  · rw [star_trivial,he]
    exact lt_of_le_of_ne (mass_nonneg _) (fun h => hx (hz x h.symm))

theorem left_pos : leftTable.PosDef := by
  apply realized patch left_form
  intro x h
  have hx := mass_zero _ h
  simp only [patch] at hx
  funext i
  fin_cases i <;> simp_all

theorem right_pos : rightTable.PosDef := by
  apply realized (fun x => turn (patch x)) right_form
  intro x h
  have hx := mass_zero _ h
  simp only [patch,turn] at hx
  funext i
  fin_cases i <;> simp_all

end DDM.TracePositive
```

</details>

### DiagonalPatch graph

The final threshold uses only cell energies and mixed tests on the full side. The input is a covered node map with every changed free node retained. The spectrum statement allows an empty block.

<p id="chapter-route-32" align="center"><a href="../../Visualization/routes/chapter-route-32.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-32-mobile.svg"><img src="../../Visualization/routes/chapter-route-32.svg" width="1080" alt="The threshold on a diagonal patch"></picture></a></p><p><strong>Fig. A12.</strong> The threshold on a diagonal patch.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    spectrum --> support_pair
    spectrum --> masses
    sharp --> support_pair
    sharp --> masses
    sharp --> work
    sharp --> target_energy
    sharp --> source_energy
```</pre></details>

<details>
<summary>Lean 4 · DiagonalPatch</summary>

```lean4 DiagonalPatch
module
public import CellTransfer
public import TracePositive

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.TraceRatio DDM.PatchSupport DDM.CellTransfer
open DDM.TraceTables DDM.TracePositive DDM.CrossedCell DDM.PatchSpectrum
namespace DDM.DiagonalPatch

variable {X Y K : Type} [DecidableEq X] [DecidableEq Y] [Fintype K]
variable {p : K → Fin 9 → Option (X ⊕ Y)} {f : K → Bool}

def Active (p : K → Fin 9 → Option (X ⊕ Y)) (f : K → Bool) :=
  ∀ e, f e = true → Inside (p e)

def target (p : K → Fin 9 → Option (X ⊕ Y)) :=
  assemble p (fun _ => leftTable)
def source (p : K → Fin 9 → Option (X ⊕ Y)) (f : K → Bool) :=
  assemble p (fun e => if f e then rightTable else leftTable)
def mixed (p : K → Fin 9 → Option (X ⊕ Y)) (f : K → Bool) :=
  assemble p (fun e => if f e then crossTable else leftTable)

theorem support_pair (hf : Active p f) :
    Local (target p) (source p f) ∧ Local (target p) (mixed p f) := by
  constructor <;> apply support <;> intro e <;> by_cases h : f e = true
  · exact Or.inr (hf e h)
  · exact Or.inl (by simp [h])
  · exact Or.inr (hf e h)
  · exact Or.inl (by simp [h])

variable [Fintype X] [Fintype Y]

theorem masses (hp : Covers p) (f : K → Bool) :
    (target p).PosDef ∧ (source p f).PosDef := by
  refine ⟨definite hp (fun _ => left_pos),definite hp (fun e => ?_)⟩
  split
  · exact right_pos
  · exact left_pos

def trace (p : K → Fin 9 → Option (X ⊕ Y)) (x : X ⊕ Y → ℝ) (e : K) :=
  patch (rows (p e) *ᵥ x)

def coupling (p : K → Fin 9 → Option (X ⊕ Y)) (f : K → Bool)
    (x y : X ⊕ Y → ℝ) :=
  ∑ e, if f e then cross (trace p x e) (trace p y e)
    else DDM.CrossedCell.inner (trace p x e) (trace p y e)

theorem work (x y : X ⊕ Y → ℝ) :
    x ⬝ᵥ (mixed p f *ᵥ y) = coupling p f x y := by
  rw [mixed,assemble,sum_mulVec,dotProduct_sum,coupling]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec,DDM.Substructure.scatter]
  split
  · exact cross_form _ _
  · exact left_form _ _

theorem target_energy (x : X ⊕ Y → ℝ) :
    Q (target p) x = ∑ e, mass (trace p x e) := by
  rw [target,energy]
  exact Finset.sum_congr rfl fun e _ => left_form _ _

theorem source_energy (x : X ⊕ Y → ℝ) :
    Q (source p f) x = ∑ e, mass (if f e then turn (trace p x e) else trace p x e) := by
  rw [source,energy]
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · exact right_form _ _
  · exact left_form _ _

theorem spectrum (hp : Covers p) (hf : Active p f)
    {L R : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} {l r : Matrix Y Y ℝ}
    (hL : factor (target p) L) (hR : factor (source p f) R)
    (hl : factor (reduced (target p) (target p)) l)
    (hr : factor (reduced (target p) (source p f)) r) (t : ℝ) :
    squaredSpectrum (white L (mixed p f) R) t =
      (t-1)^Fintype.card X *
      squaredSpectrum (white l (reduced (target p) (mixed p f)) r) t := by
  obtain ⟨ha,hb⟩ := masses hp f
  obtain ⟨hB,hC⟩ := support_pair hf
  exact complete_spectrum ha hb hB hC hL hR hl hr t

theorem sharp [Nonempty X] [Nonempty Y] (hp : Covers p) (hf : Active p f) :
    ∃ l r, factor (reduced (target p) (target p)) l ∧
      factor (reduced (target p) (source p f)) r ∧
    ∀ s : ℝ, s ≤ (min 1 (least (white l (reduced (target p) (mixed p f)) r)))^2 ↔
      ∀ x : X ⊕ Y → ℝ,
        0 < ∑ e, mass (if f e then turn (trace p x e) else trace p x e) →
        ∃ y : X ⊕ Y → ℝ, 0 < ∑ e, mass (trace p y e) ∧
          s * (∑ e, mass (trace p y e)) *
            (∑ e, mass (if f e then turn (trace p x e) else trace p x e)) ≤
              (coupling p f y x)^2 := by
  obtain ⟨ha,hb⟩ := masses hp f
  obtain ⟨hB,hC⟩ := support_pair hf
  obtain ⟨l,r,hl,hr,ht⟩ := reduction_exists ha hb hB hC
  refine ⟨l,r,hl,hr,fun s => ?_⟩
  rw [← ht,exact_threshold ha hb,Pairing]
  simp only [source_energy,target_energy,work]

end DDM.DiagonalPatch
```

</details>

### RunWeight graph

Control the change in a weighted vertex square across one reversed cell. A matching cell can pay for the start of a run of any allowed length.

<p id="chapter-route-33" align="center"><a href="../../Visualization/routes/chapter-route-33.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-33-mobile.svg"><img src="../../Visualization/routes/chapter-route-33.svg" width="1080" alt="A weighted estimate per vertex"></picture></a></p><p><strong>Fig. A13.</strong> A weighted estimate per vertex.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    transition --> young
    reversed --> transition
    matching --> limits
```</pre></details>

<details>
<summary>Lean 4 · RunWeight</summary>

```lean4 RunWeight
module
public import Alternating

@[expose] public section
noncomputable section
open DDM.CrossedCell
namespace DDM.RunWeight

def weight (k r : ℝ) := r*k/(k-r+1)

theorem limits {k r : ℝ} (hr : 0 ≤ r) (hk : r ≤ k) :
    0 ≤ weight k r ∧ weight k r ≤ k^2 := by
  have h := hr.trans hk
  have hd : 1 ≤ k-r+1 := by linarith
  unfold weight
  refine ⟨by positivity,(div_le_iff₀ (by linarith : 0 < k-r+1)).mpr ?_⟩
  calc
    r*k ≤ k*k := mul_le_mul_of_nonneg_right hk h
    _ ≤ k^2*(k-r+1) := by simpa [sq] using mul_le_mul_of_nonneg_left hd (sq_nonneg k)

theorem young {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    b^2/(s+1) ≤ a^2/s+(b-a)^2 := by
  field_simp
  nlinarith only [sq_nonneg (s*(b-a)-a)]

theorem transition {k r : ℝ} (hr : 0 ≤ r) (hk : r+1 ≤ k) (a b : ℝ) :
    weight k r*b^2 - (weight k (r+1)-1)*a^2 ≤ k^2*(b-a)^2 := by
  have hs : 0 < k-r := by linarith
  have ht : 0 ≤ k := by linarith
  have id : weight k (r+1)-1 = r*(k+1)/(k-r) := by
    unfold weight
    rw [show k-(r+1)+1 = k-r by ring]
    field_simp
    ring
  have hu := mul_le_mul_of_nonneg_left (young hs a b) (mul_nonneg hr ht)
  have hv := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : k ≤ k+1) hr) hs.le) (sq_nonneg a)
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : r ≤ k) ht) (sq_nonneg (b-a))
  rw [id,weight]
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv,hw]

theorem reversed {k r : ℝ} (hr : 0 ≤ r) (hk : r+1 ≤ k) (u : Patch) :
    3*mass u + (weight k r*u.d^2 - weight k (r+1)*u.a^2) ≤
      240*k^2*cross u u := by
  have he := DDM.Anchored.local_bound u
  have hd := DDM.Anchored.diff_bound u
  have hf : 0 ≤ k^2-1 := by nlinarith [show 1 ≤ k by linarith]
  linarith only [he,transition hr hk u.a u.d,mul_le_mul_of_nonneg_left hd hf]

theorem matching {k r : ℝ} (hr : 0 ≤ r) (hk : r ≤ k) (h : 1 ≤ k) (u : Patch) :
    3*mass u + weight k r*u.d^2 ≤ 240*k^2*mass u := by
  have ht : 1 ≤ k^2 := one_le_pow₀ h
  linarith only [mul_le_mul_of_nonneg_right (limits hr hk).2 (sq_nonneg u.d),
    mul_le_mul_of_nonneg_left (DDM.Alternating.corner u) (sq_nonneg k),
    mul_le_mul_of_nonneg_right ht (mass_nonneg u),mass_nonneg u]

end DDM.RunWeight
```

</details>

### RunLength graph

Compute the shortest distance to a matching cell or the top boundary and prove its exact recurrence. A strip of height K or an isolated pattern gives a concrete bound.

<p id="chapter-route-34" align="center"><a href="../../Visualization/routes/chapter-route-34.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-34-mobile.svg"><img src="../../Visualization/routes/chapter-route-34.svg" width="1080" alt="Distance to a matching cell"></picture></a></p><p><strong>Fig. A14.</strong> Distance to a matching cell.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    shortest --> bound
    matched --> shortest
    step --> stop
    step --> shortest
```</pre></details>

<details>
<summary>Lean 4 · RunLength</summary>

```lean4 RunLength
module
public import Alternating

@[expose] public section
noncomputable section
open DDM.Alternating
namespace DDM.RunLength

def Bounded (F : Pattern) (n k : ℕ) :=
  ∀ i j, ∃ d : ℕ, d ≤ k ∧ (n ≤ j+d ∨ F i (j+d) = false)

variable {F : Pattern} {n k : ℕ}

def remaining (h : Bounded F n k) (i j : ℕ) := Nat.find (h i j)

theorem bound (h : Bounded F n k) (i j : ℕ) : remaining h i j ≤ k :=
  (Nat.find_spec (h i j)).1

theorem stop (h : Bounded F n k) (i j : ℕ) :
    n ≤ j+remaining h i j ∨ F i (j+remaining h i j) = false :=
  (Nat.find_spec (h i j)).2

theorem shortest (h : Bounded F n k) (i j d : ℕ)
    (hs : n ≤ j+d ∨ F i (j+d) = false) : remaining h i j ≤ d := by
  by_cases hd : d ≤ k
  · exact Nat.find_min' (h i j) ⟨hd,hs⟩
  exact (bound h i j).trans (le_of_not_ge hd)

theorem matched (h : Bounded F n k) {i j : ℕ} (hm : F i j = false) :
    remaining h i j = 0 := Nat.eq_zero_of_le_zero (shortest h i j 0 (Or.inr hm))

theorem step (h : Bounded F n k) {i j : ℕ} (hj : j < n) (hr : F i j = true) :
    remaining h i j = remaining h i (j+1)+1 := by
  have ht := stop h i (j+1)
  rw [show j+1+remaining h i (j+1) = j+(remaining h i (j+1)+1) by omega] at ht
  refine le_antisymm (shortest h i j _ ht) ?_
  have hs := stop h i j
  have hp : 0 < remaining h i j := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn,hj.not_ge,hr] at hs
  rw [show j+remaining h i j = j+1+(remaining h i j-1) by omega] at hs
  have := shortest h i (j+1) _ hs
  omega

theorem strip (a : ℕ) (hf : ∀ i j, j < n → F i j = true → a ≤ j ∧ j < a+k) :
    Bounded F n k := by
  intro i j
  by_cases h : j < n ∧ F i j = true
  · obtain ⟨ha,hb⟩ := hf i j h.1 h.2
    refine ⟨a+k-j,by omega,?_⟩
    by_contra! hs
    have := (hf i _ hs.1 (by simpa using hs.2)).2
    omega
  refine ⟨0,Nat.zero_le _,?_⟩
  by_contra! hn
  exact h ⟨hn.1,by simpa using hn.2⟩

theorem separated (h : isolated F) (n : ℕ) : Bounded F n 1 := by
  intro i j
  cases hj : F i j with
  | false => exact ⟨0,by decide,Or.inr hj⟩
  | true => exact ⟨1,le_rfl,Or.inr (h i j hj)⟩

end DDM.RunLength
```

</details>

### RunStability graph

Sum the weighted local estimate along each column. The resulting lower bound is independent of the overall grid dimensions for bounded vertical runs.

<p id="chapter-route-35" align="center"><a href="../../Visualization/routes/chapter-route-35.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-35-mobile.svg"><img src="../../Visualization/routes/chapter-route-35.svg" width="1080" alt="Stability on a run of cells"></picture></a></p><p><strong>Fig. A15.</strong> Stability on a run of cells.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    telescope --> local_step
    uniform --> telescope
    localized --> uniform
```</pre></details>

<details>
<summary>Lean 4 · RunStability</summary>

```lean4 RunStability
module
public import RunLength
public import RunWeight

@[expose] public section
noncomputable section
open Finset DDM.CrossedCell DDM.CrossedTrace DDM.Alternating DDM.RunLength DDM.RunWeight
namespace DDM.RunStability

variable {n k : ℕ} {F : Pattern}

def potential (h : Bounded F n k) (Q : Grid) (i j : ℕ) :=
  weight k (remaining h i j) * (Q.vertex i j)^2

theorem local_step (h : Bounded F n k) (hk : 1 ≤ k)
    (Q : Grid) (i j : ℕ) (hj : j < n) :
    3*mass (cell Q i j) + (potential h Q i (j+1)-potential h Q i j) ≤
      240*(k:ℝ)^2*interaction F Q Q i j := by
  unfold potential interaction
  cases he : F i j with
  | false =>
    rw [ite_eq_right (by decide),matched h he,Nat.cast_zero]
    have hm := matching (Nat.cast_nonneg (α := ℝ) (remaining h i (j+1)))
      (by exact_mod_cast bound h i (j+1) : (remaining h i (j+1) : ℝ) ≤ k)
      (by exact_mod_cast hk) (cell Q i j)
    rw [show weight (k:ℝ) 0 = 0 by simp [weight],zero_mul,sub_zero]
    exact hm
  | true =>
    have ht := bound h i j
    rw [RunLength.step h hj he] at ht
    rw [ite_eq_left rfl,RunLength.step h hj he,Nat.cast_add,Nat.cast_one]
    exact RunWeight.reversed (Nat.cast_nonneg _)
      (by exact_mod_cast ht) (cell Q i j)

theorem telescope (h : Bounded F n k) (hk : 1 ≤ k)
    (Q : Grid) (hq : clamped n Q) (i : ℕ) :
    (∑ j ∈ range n, mass (cell Q i j)) ≤
      80*(k:ℝ)^2*∑ j ∈ range n, interaction F Q Q i j := by
  have ht := sum_le_sum (s := range n)
    fun j hj => local_step h hk Q i j (mem_range.mp hj)
  have ha : potential h Q i 0 = 0 := by simp [potential,(hq i).1]
  have hb : potential h Q i n = 0 := by
    have hr : remaining h i n = 0 :=
      Nat.eq_zero_of_le_zero (shortest h i n 0 (Or.inl le_rfl))
    simp [potential,hr,weight]
  rw [sum_add_distrib,sum_range_sub,ha,hb,sub_zero,add_zero,← mul_sum,← mul_sum] at ht
  linarith only [ht]

theorem uniform (h : Bounded F n k) (hk : 1 ≤ k) (l : ℕ)
    (Q : Grid) (hq : clamped n Q) (hp : 0 < total F l n Q) :
    ∃ U, clamped n U ∧ 0 < leftMass l n U ∧
      (1/(160*(k:ℝ)^2))^2*leftMass l n U*total F l n Q ≤
        (mixedGrid F l n U Q)^2 := by
  have hc := Alternating.comparison F l n Q
  have hl : 0 < leftMass l n Q := by linarith only [hp,hc]
  have he : leftMass l n Q ≤ 80*(k:ℝ)^2*mixedGrid F l n Q Q := by
    unfold leftMass mixedGrid
    rw [mul_sum]
    exact sum_le_sum fun i _ => telescope h hk Q hq i
  refine ⟨Q,hq,hl,?_⟩
  have ht : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [div_pow,one_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ hl.le he 2,mul_le_mul_of_nonneg_left hc hl.le]

theorem localized (a : ℕ) (hk : 1 ≤ k)
    (hf : ∀ i j, j < n → F i j = true → a ≤ j ∧ j < a+k) (l : ℕ)
    (Q : Grid) (hq : clamped n Q) (hp : 0 < total F l n Q) :
    ∃ U, clamped n U ∧ 0 < leftMass l n U ∧
      (1/(160*(k:ℝ)^2))^2*leftMass l n U*total F l n Q ≤
        (mixedGrid F l n U Q)^2 :=
  uniform (strip a hf) hk l Q hq hp

end DDM.RunStability
```

</details>

### RunOrder graph

Quantify over every rectangular layout with the same run cap. The fully reversed square belongs to the family, so the existing upper obstruction matches the lower bound in its power of K.

<p id="chapter-route-36" align="center"><a href="../../Visualization/routes/chapter-route-36.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-36-mobile.svg"><img src="../../Visualization/routes/chapter-route-36.svg" width="1080" alt="Comparison across rectangular layouts"></picture></a></p><p><strong>Fig. A16.</strong> Comparison across rectangular layouts.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
    optimal_order --> lower
    optimal_order --> inclusion
```</pre></details>

<details>
<summary>Lean 4 · RunOrder</summary>

```lean4 RunOrder
module
public import RunStability

@[expose] public section
noncomputable section
open DDM.CrossedTrace DDM.Alternating DDM.RunLength
namespace DDM.RunOrder

def Guarantee (k : ℕ) (b : ℝ) : Prop :=
  ∀ (l n : ℕ) (F : Pattern), Bounded F n k → ∀ Q : Grid,
    clamped n Q → 0 < total F l n Q →
    ∃ U, clamped n U ∧ 0 < leftMass l n U ∧
      b^2*leftMass l n U*total F l n Q ≤ (mixedGrid F l n U Q)^2

theorem lower {k : ℕ} (hk : 1 ≤ k) : Guarantee k (1/(160*(k:ℝ)^2)) :=
  fun l _ _ h => RunStability.uniform h hk l

theorem inclusion {k : ℕ} {b : ℝ} (hb : Guarantee k b) : Stable k k b := by
  let F : Pattern := fun _ _ => true
  have hf : Bounded F k k := fun _ j => ⟨k,le_rfl,Or.inl (by omega)⟩
  have ht (Q : Grid) : total F k k Q = rightMass k k Q := rfl
  have hm (U Q : Grid) : mixedGrid F k k U Q = mixed k k U Q := rfl
  intro Q hq hp
  obtain ⟨U,_,hu,he⟩ := hb k k F hf Q hq ((ht Q).symm ▸ hp)
  rw [ht,hm] at he
  exact ⟨U,hu,he⟩

theorem optimal_order {k : ℕ} (hk : 3 ≤ k) :
    Guarantee k (1/(160*(k:ℝ)^2)) ∧
    ∀ b : ℝ, Guarantee k b → (k:ℝ)^4*b^2 ≤ 288000 :=
  ⟨lower (by omega),fun b hb => (DDM.Anchored.optimal_order hk).2 b (inclusion hb)⟩

end DDM.RunOrder
```

</details>

## Programs

<details>
<summary>check_local.py</summary>

```python check_local.py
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
local = (root/"Supplements/Localization/README.md").read_text(encoding="utf8")
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-localization-replay-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
graph = {}
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter if module=="Equilibration" else extra if module in ("Directions","Outputs","Patches") else addition if module in ("InexactPatch","GuardedSchwarz","KrylovCheck") else current if module in ("DefectChain","SharedLine","LoadBudget","ConjugateCertificate") else new if module in ("WeakReaction","ReactionGuard","FieldStop","TrialGuard","FaceObstruction") else part if module in ("MortarWork","SecantLaw","NonlinearPorts","TraceAssembly","CoupledGuard","MortarBounds","FreeTrace","PatchLoss") else more if module in ("StressBall","Directional","EnergyTrace","GapCone","NeuralTrace","HarmonicBasis","UniformGrid","LocalRepair","FiniteExit","HybridSolve","RawMesh","Inversion","SafeStep","Sampling","CrossedCell","AxialWave","CrossedTrace","TraceBlend","TrialAudit","RadialLaw","Cancellation","SideEstimate","Envelope","Taper","MixedBound","Anchored","BlendRate","Alternating") else local,re.S|re.M)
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
audit("TraceRatio","DDM.TraceRatio",local.split("### TraceRatio graph\n",1)[1],
      "5772ab7a9fa7d1e2b2fd15e2cc5dfb36a87710f05170d233a869569bd44a8e56",(7, 13, 16, 51),
      "21702d35757674e97d0539dfcdb6c85150873fd689435858d285f6c43e7a3ec9")
audit("TraceChange","DDM.TraceChange",local.split("### TraceChange graph\n",1)[1],
      "ab438654de842f8ba1983b536aeef69e6dda2947ba055663d6bd93f8ba8a5445",(10, 11, 14, 41),
      "ad692d68a822c3306db4892076c6312103383f2acffcced797d3d799254386b2")
audit("CommonBlock","DDM.CommonBlock",local.split("### CommonBlock graph\n",1)[1],
      "39ddd937b18be4426f005680f4f37da4a1ae6f24fc9b2f5af864018638a46fcd",(11, 14, 18, 56),
      "eab45a891593c1c8d054715860276e134fc14e11b99159493fc0053c23be97e8")
audit("PatchMinimum","DDM.PatchMinimum",local.split("### PatchMinimum graph\n",1)[1],
      "2245323b5cd8f8438dfb4a21b643c26988d849fe633d78f36f6bf1dc699de1a1",(8, 8, 8, 59),
      "c70922992c67d6a8bc17977fb010b6d3480b66e9fd4671bc6a4593869f97b8d0")
audit("PatchSpectrum","DDM.PatchSpectrum",local.split("### PatchSpectrum graph\n",1)[1],
      "1cae93dee7a1127bfe1626602220c63c6eb3c22071e68a9df9dbbb0c57eaed45",(11, 16, 17, 67),
      "426d7a70212735110ebed3b60c3bcc040f7b944600cf3ac848184fa8c49b9ddc")
audit("MassFactor","DDM.MassFactor",local.split("### MassFactor graph\n",1)[1],
      "e6e7afa552181a14826489f8736cbd22168b0e5c9ed8bf89ed5f55a148d61eb4",(7, 8, 14, 45),
      "09191ae8801a6be6f9775b98ba5abd1279e08c1ca454178048acbf984731c521")
audit("PatchSupport","DDM.PatchSupport",local.split("### PatchSupport graph\n",1)[1],
      "1be3654167d6bda114ebdbc49dcb1b5dc12cdd2bb32e254f5cdd2b31c95a415e",(9, 11, 13, 55),
      "88fa64e0ff8d66b896aa570589cdaac1217986a15ac0bc3b16ecf8733f552b4a")
audit("LeastMode","DDM.LeastMode",local.split("### LeastMode graph\n",1)[1],
      "6ade2b57773edc85467c2851b1648a009a419dbeb0bd5ffc409ec78ee7f0a5f3",(6, 6, 8, 42),
      "3c7b81618c1602e55dda46ff67eb87266d814950560baa5aa2f7a4f6434da922")
audit("CellTransfer","DDM.CellTransfer",local.split("### CellTransfer graph\n",1)[1],
      "14f04596e37aad577e34ed2968fea060603016190c5152408b827b1cebfdf98d",(7, 11, 14, 33),
      "08059614ea7793cb24233f7843e4b94a64745e76aa0c3d1f85e311105c43610d")
audit("TraceTables","DDM.TraceTables",local.split("### TraceTables graph\n",1)[1],
      "81353255ac1d08d4d235fb38e28aff415fbcbd1d37c7c38f79423ca3237246e6",(3, 7, 28, 131),
      "d718b1e58cd39b16a306f5dda582b2ad63a37dc1c2fef427e7988f0574decc03")
audit("TracePositive","DDM.TracePositive",local.split("### TracePositive graph\n",1)[1],
      "b5c4c4c89aec84a18a5994803217376c08e14550f0c79869ada58fed943024be",(6, 6, 6, 86),
      "a63a50dcf40ccf3062d2eeb01848b32fd11e5410bea6ba5a060b5b0742222bd7")
audit("DiagonalPatch","DDM.DiagonalPatch",local.split("### DiagonalPatch graph\n",1)[1],
      "dda7678a5f18c4d7564b0639cf40e03218874e04303435043eddb3c577cd3d63",(7, 13, 23, 134),
      "ece0eebe2fb183349cc22e7f3d36dbe97aace2f8b82848b2a6e004c052b571a1")
audit("RunWeight","DDM.RunWeight",local.split("### RunWeight graph\n",1)[1],
      "49db4df2e1ad283301f9ebf72c2aaf6ecc252638002370abc014f4c42e7eb2dc",(5, 6, 7, 21),
      "f50d6de1b12e39d6f92692c56c680f8a004e9f73a1358af022b1c6b80cdccab3")
audit("RunLength","DDM.RunLength",local.split("### RunLength graph\n",1)[1],
      "7c8fbdb2d7a468d1b46ca9ab6f39df9af426c0efd5e7e43adb901fbaa9e5d4e2",(7, 9, 15, 44),
      "50702e984b6160588c27cfddb1878666c3929d82ceb129f9b5f73af50af9d188")
audit("RunStability","DDM.RunStability",local.split("### RunStability graph\n",1)[1],
      "53d52463b5b36eb3d0a2305e5036451fdb1d8076e193d18a78e7cabb6a8cbe09",(4, 5, 6, 65),
      "3df1a490392a9c97bca9d3a6ccbb246825d2807beb843f89c1236679ff57c48b")
audit("RunOrder","DDM.RunOrder",local.split("### RunOrder graph\n",1)[1],
      "a858c823e8c95e43ef8f1019abd0a38d7898a4aaf4e9616ed9ecac9373be55f3",(3, 4, 6, 29),
      "cc5d46a29395d2d22ec833116662535d214b6efe4d96f83b74bd35bd036d8f65")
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
<summary>proof_local.py</summary>

```python proof_local.py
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
for a,b in [("DDM.RunOrder.optimal_order","DDM.MixedBound.quadratic_decay"),
            ("DDM.RunOrder.optimal_order","DDM.RunWeight.transition"),
            ("DDM.RunStability.localized","DDM.RunWeight.young"),
            ("DDM.RunStability.uniform","DDM.RunLength.shortest"),
            ("DDM.RunStability.uniform","DDM.Anchored.local_identity"),
            ("DDM.RunStability.uniform","DDM.Alternating.corner"),
            ("DDM.DiagonalPatch.sharp","DDM.TraceTables.cross_form"),
            ("DDM.DiagonalPatch.sharp","DDM.CellTransfer.detected"),
            ("DDM.DiagonalPatch.sharp","DDM.TracePositive.separates"),
            ("DDM.DiagonalPatch.sharp","DDM.TraceRatio.pairing_iff"),
            ("DDM.DiagonalPatch.spectrum","DDM.CommonBlock.simultaneous"),
            ("DDM.LeastMode.localized_root","DDM.SharpDN.extrema"),
            ("DDM.PatchSupport.reduction_exists","DDM.Schur.positive"),
            ("DDM.PatchSupport.transfer","DDM.Equilibration.q_cauchy"),
            ("DDM.PatchSupport.complete_spectrum","DDM.CommonBlock.simultaneous"),
            ("DDM.Alternating.uniform","DDM.Anchored.local_identity"),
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
<summary>tables_check.py</summary>

```python tables_check.py
"""Compare every integer numerator against an independent barycentric integration."""
from pathlib import Path
import json, re
if not __debug__:
    raise SystemExit("Use Python without -O")
ref = json.loads(Path("rational.json").read_bytes())
src = Path("TraceTables.lean").read_text(encoding="utf8")
for name in ("left","right","cross"):
    blocks = re.findall(r"def "+name+r"Table [^\n]*\n  \(1/720 : ℝ\) • !!\[(.*?)\]", src, re.S)
    assert len(blocks)==1
    vals = [list(map(int, row.split(","))) for row in blocks[0].split(";")]
    assert len(vals)==9 and all(len(row)==9 for row in vals)
    assert vals == ref[name]
print("All 243 rational entries agree.")
```

</details>

<details>
<summary>localize.py</summary>

```python localize.py
"""Check patch elimination against dense SVD on the same free trace indices."""
from waves import A, B, C, grid, sp, np, json, Path
from scipy.linalg import cholesky, solve_triangular, svdvals
from scipy.sparse.linalg import splu

def spectrum(H, J, V):
    assert np.allclose(H, H.T, rtol=0, atol=1.e-13)
    assert np.allclose(J, J.T, rtol=0, atol=1.e-13)
    L = cholesky(H, lower=True)
    R = cholesky(J, lower=True)
    W = solve_triangular(L, V, lower=True)
    return svdvals(solve_triangular(R, W.T, lower=True).T)[::-1]

def compare(H, J, V, y, dense=True):
    # y lists retained indices after restrictions, x is its complement.
    y = np.asarray(y, int)
    x = np.setdiff1d(np.arange(H.shape[0]), y)
    assert len(x)+len(y) == H.shape[0] > 0
    diffs = []
    for G in (J, V):
        d = G-H
        assert abs(d[x, :]).sum() == abs(d[:, x]).sum() == 0
        diffs.append(d[y][:, y].toarray())
    S = H[y][:, y].toarray()
    if len(y) and len(x):
        E = H[x][:, y].tocsc()
        S -= E.T @ splu(H[x][:, x].tocsc()).solve(E.toarray())
    local = spectrum(S, S+diffs[0], S+diffs[1]) if len(y) else np.array([])
    pred = np.sort(np.r_[local, np.ones(len(x))])
    row = dict(free=len(pred), retained=len(y), beta=float(pred[0]))
    if dense:
        ref = spectrum(*(T.toarray() for T in (H, J, V)))
        row.update(full=float(ref[0]), error=float(np.max(abs(ref-pred))))
        assert row["error"] < 1.e-12
    return row

def assemble(n, large=False):
    g, H, _, _ = grid(n, n)
    i, j = np.indices((n, n))
    first = (2*i*(2*n+1)+2*j).reshape(-1, 1)
    q = first + np.array([0, 4*n+2, 4*n+4, 2, 2*n+1, 4*n+3, 2*n+3, 1, 2*n+2])
    keep = np.ones_like(g, bool)
    keep[:, [0, -1]] = False
    keep = keep.ravel()
    index = np.flatnonzero(keep)
    restrict = lambda T: T[keep][:, keep].tocsc()
    fixed = restrict(H)
    def mixed(flip, matrix):
        vals = np.where(flip.reshape(-1, 1, 1), matrix, A)
        return restrict(sp.coo_matrix((vals.ravel(), (q.repeat(9, axis=1).ravel(),
            np.tile(q, (1, 9)).ravel())), shape=H.shape).tocsr())
    for k in ([4] if large else range(2, n+1, 2)):
        a = (n-k)//2
        slab = (i>=a) & (i<a+k)
        box = slab & (j>=a) & (j<a+k)
        cases = [("square", box)]
        if not large:
            cases += [("left", i<k), ("middle", slab), ("bottom", j<k)]
        for kind, flip in cases:
            selected = np.unique(q[flip.ravel()])
            y = np.flatnonzero(np.isin(index, selected))
            if kind == "square" and k < n:
                assert len(y) == (2*k+1)**2
            row = compare(fixed, mixed(flip, B), mixed(flip, C), y, not large)
            assert 0 < row["beta"] <= 1+1.e-12
            yield dict(n=n, k=k, kind=kind, **row)

def controls():
    eye = sp.eye(3, format="csc")
    def diag(vals, y, beta):
        row = compare(eye, eye, sp.diags(vals, format="csc"), y)
        assert abs(row["beta"]-beta) < 1.e-13
    diag([1, 2, 3], [1, 2], 1)
    diag([2, 2, 3], [0, 1, 2], 2)
    diag([1, 0, 3], [1, 2], 0)
    diag([1, 1, 1], [], 1)
    H = sp.csc_matrix([[4., 1, 2], [1, 4, 1], [2, 1, 4]])
    V = H + sp.csc_matrix([[0., 0, 0], [0, 0, .5], [0, -1, 0]])
    compare(H, H+sp.diags([0., 1., 2.]), V, [1, 2])
    for a, b in ((0, 1), (1, 0)):
        bad = eye + sp.csc_matrix(([.3], ([a], [b])), shape=(3, 3))
        try:
            compare(eye, eye, bad, [1, 2], False)
        except AssertionError:
            continue
        raise AssertionError("One-sided off-patch change accepted")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    controls()
    rows = []
    for n in (12, 16, 20, 24, 32, 40, 48):
        rows.extend(assemble(n, n>20))
        print(n, len(rows), flush=True)
    small = [r for r in rows if "error" in r]
    assert len(small) == 96
    print("Largest spectrum discrepancy", max(r["error"] for r in small))
    print("Largest minimum discrepancy", max(abs(r["full"]-r["beta"]) for r in small))
    print(rows[-1])
    Path("localize.json").write_text(json.dumps(rows, allow_nan=False)+"\n", encoding="utf8")
```

</details>

<details>
<summary>check_runs.py</summary>

```python check_runs.py
"""Exhaust all reversal patterns on two small grids. Check the long runs separately."""
from itertools import groupby, product
from localize import A, B, C, np, sp, compare, json, Path

def run(mask):
    return max([1]+[sum(1 for _ in block) for col in mask
                    for changed, block in groupby(col) if changed])

def direct(mask):
    n = len(mask)
    points = [(i,j) for i in range(2*n+1) for j in range(1,2*n)]
    free = {q:i for i,q in enumerate(points)}
    x, y, z = np.zeros((3,len(points),len(points)))
    patch = set()
    offset = [(0,0),(2,0),(2,2),(0,2),(1,0),(2,1),(1,2),(0,1),(1,1)]
    for (i,j), flip in np.ndenumerate(mask):
        q = [(2*i+a,2*j+b) for a,b in offset]
        pairs = [(r,free[node]) for r,node in enumerate(q) if node in free]
        local, glob = zip(*pairs)
        if flip:
            patch.update(glob)
        for T,U in [(x,A),(y,B if flip else A),(z,C if flip else A)]:
            T[np.ix_(glob,glob)] += U[np.ix_(local,local)]
    return compare(*(sp.csc_matrix(M) for M in (x,y,z)), sorted(patch))

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    records = []
    for n in (2,3):
        for layout in product((False,True), repeat=n*n):
            mask = np.reshape(layout,(n,n))
            k = run(mask)
            row = direct(mask)
            assert row["full"] >= 1/(160*k*k)-1.e-12
            records.append(dict(n=n, K=k, bits="".join("1" if b else "0" for b in layout), **row))
    assert len(records)==528
    print("Exhausted",len(records),"layouts. Largest spectrum error",max(r["error"] for r in records))
    large = json.loads(Path("localize.json").read_bytes())
    for row in large:
        K = row["k"] if row["kind"] in ("square","bottom") else row["n"]
        assert row["beta"] >= 1/(160*K*K)-1.e-12
    print("Additional bounds checked",len(large))
    for n in (2,3):
        for k in range(1,n+1):
            subset = [r for r in records if r["n"]==n and r["K"]==k]
            print(n,k,len(subset),min(r["full"] for r in subset),1/(160*k*k))
    Path("runs.json").write_text(json.dumps(records,allow_nan=False)+"\n",encoding="utf8")
```

</details>

<details>
<summary>patch_plot.py</summary>

```python patch_plot.py
"""Mesh and transmission factors, all measurements from localize.json."""
from style import plt, np, ax, key, finish, load, Line2D, ink, gray, teal, rust
from matplotlib.collections import LineCollection
from matplotlib.patches import Rectangle
data = load("localize")
fig = plt.figure(figsize=(8.65, 3.36))
a = ax(fig, [.035,.307,.233,.60], "a", "Local diagonal reversal", y=1.065)
a.axis("off")
a.set_aspect("equal")
a.add_patch(Rectangle((4,4),4,4,facecolor="#def0ea",edgecolor="none",zorder=0))
mesh = [[(0,i),(12,i)] for i in range(13)] + [[(i,0),(i,12)] for i in range(13)]
diag, rev = [], []
for i in range(12):
    for j in range(12):
        if 4<=i<8 and 4<=j<8:
            rev.append([(i+1,j),(i,j+1)])
        else:
            diag.append([(i,j),(i+1,j+1)])
for lines, color, lw in [(mesh,"#849aa7",.44),(diag,"#9eb1ba",.36),(rev,teal,.85)]:
    a.add_collection(LineCollection(lines,colors=color,linewidths=lw))
a.hlines([0,12],0,12,color=ink,lw=1.5)
x,y = np.mgrid[4:8.1:.5,4:8.1:.5]
a.scatter(x,y,s=4.3,facecolors=teal,edgecolors="white",linewidths=.23,zorder=4)
a.set(xlim=(-.12,12.12),ylim=(-.12,12.12))
a.text(.5,-.155,r"$N=12,\quad k=4$",ha="center",transform=a.transAxes)
for tag, n, box in [("b",12,[.35,.307,.251,.60]), ("c",20,[.727,.307,.251,.60])]:
    a = ax(fig, box, tag, rf"Transmission at $N={n}$", log=True, y=1.065)
    for shape, color, marker in [("square",teal,"o"),("middle",rust,"s")]:
        group = [d for d in data if d["n"]==n and d["kind"]==shape]
        widths = [r["k"] for r in group]
        a.plot(widths, [r["full"] for r in group], color=color, lw=1.2)
        # At k=N both shapes coincide and all nodes are retained.
        a.plot(widths[:-1], [r["beta"] for r in group[:-1]], ls="none", marker=marker,
               color=color, ms=4.6, mfc="white", mew=1.05)
    a.scatter(n,group[-1]["full"],marker="D",color=ink,s=14,zorder=5)
    a.set(xlim=(1,n+1), xticks=widths if n==12 else [2,6,10,14,18,20],
          ylim=(.00094,.23), xlabel=r"Patch width", ylabel=r"Minimum gain")
    a.set_yticks([.001,.01,.1])
    a.set_yticklabels([r"$10^{-3}$",r"$10^{-2}$",r"$10^{-1}$"])
handles = []
for what, color, m in [("Square",teal,"o"),("Strip",rust,"s")]:
    handles += [Line2D([],[],color=color,lw=1.2,label=what+", full"),
                Line2D([],[],color=color,ls="none",marker=m,ms=4.6,mfc="white",
                       mew=1.05,label=what+", reduced")]
handles.append(Line2D([],[],ls="none",marker="D",color=ink,ms=4,label="All cells reversed"))
key(fig,handles,.068,5,sz=8.9,space=1.35)
finish(fig,"locality")
```

</details>
