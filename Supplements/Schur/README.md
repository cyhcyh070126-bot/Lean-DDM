# Choosing weights for Schur residual bounds

[Project overview](../../README.md) · [Original Schur model](../../docs/Proofs.md#singular-subdomain-stiffness-matrices) · [Shared weights](#one-set-of-trace-weights-is-enough) · [Four-piece family](#recovering-the-curvature-and-the-sharp-weight) · [Stopping test](#one-stopping-constant-from-the-stiffness) · [Replay](#reproduce-the-results)

Small interface reactions can coexist with large interior residuals. A weighted bound must account for both, and some systems admit no choice of local weights with the required properties.

The first result is a feasibility test for arbitrary finite real symmetric blocks with shared trace coordinates. The second gives a sharp stopping test for a specified family of four-piece chains. The [Lean modules](#substructures-source) prove the statements over exact arithmetic. The [independent SymPy implementation](#exact-numerical-checks) returns checkable weights or counterexamples on rational inputs.

## One set of trace weights is enough

Take a finite family of symmetric matrices $K_i$ acting on private coordinates $I_i$ and the same trace coordinates $V$. These are the matrices to be tested, such as the [modified local blocks](../../docs/Proofs.md#checking-the-bound-without-forming-a-schur-matrix). The physical stiffness may use smaller trace spaces with restriction maps. Inactive rows on the common trace can be zero.

For a positive local vector $h_i$, the lower bound in row $j$ is

```math
b_{ij}(h_i)=(K_i)_{jj}-\sum_{\ell\ne j}|(K_i)_{j\ell}|\,h_{i\ell}/h_{ij}.
```

Write $\mathrm{Rows}(K,w,h)$ when every interior row bound is nonnegative and $\sum_i b_{ij}(h_i)\ge w_j$ on each trace coordinate. Individual trace contributions and the target vector $w$ may be signed. Write $E_i$ for the map selecting piece $i$'s interior and copying the shared trace. Define $P_i$ by keeping the **signed diagonal** of $K_i$ and replacing off-diagonal entries with their negative absolute values.

```math
D=\sum_i E_i^\top P_i E_i-\mathrm{diag}(0,w).
```

**Theorem** (`feasible` and `synchronize`). The following statements are equivalent, including at a singular threshold.

1. Some positive local vectors satisfy $\mathrm{Rows}(K,w,h)$.
2. $D\succeq0$.
3. There is a single global vector $x>0$ for which the choices $h_i=E_i x$ satisfy the same target.

The common vector may differ from the original local vectors. The feasible set of **targets** stays the same.

### Proof and construction

**Necessity.** Pair the two off-diagonal terms of each quadratic form using a weighted square. This bounds the form from below by its row bounds times squared coordinates. Passing from $K_i$ to $P_i$ preserves those bounds. Sum over pieces and subtract the target. The remainder is nonnegative for every global vector, proving $D\succeq0$ (`rows_psd`).

**Sufficiency.** We need $x>0$ and $Dx\ge0$. On an interior index the product is the corresponding local row bound multiplied by $x_j$. On a trace index it is $x_j(\sum_i b_{ij}-w_j)$. This is where the shared value of $x_j$ matters (`common_rows`).

The construction below also covers disconnected or singular systems.

1. Find a nullspace basis of $D$. Set $b_j=1$ where every null vector vanishes and $b_j=0$ elsewhere.
2. Solve $Dy=b$. The load is orthogonal to the kernel, so a solution exists.
3. Set $x=|y|+\sum_\ell |n_\ell|$ using null vectors that cover every coordinate where $b_j=0$. A basis suffices. Lean uses one witness per covered coordinate.

To see why step 3 works, write $Q_D(v)=v^\top Dv$. Nonpositive off-diagonals give $Q_D(|v|)\le Q_D(v)$. For any $Dv=b\ge0$,

```math
\begin{aligned} 0&\le Q_D(|v|-v)\\[7pt] &=Q_D(|v|)-Q_D(v)\\[7pt] &\quad-2(|v|-v)^\top b\\[7pt] &\le0. \end{aligned}
```

Positive semidefiniteness gives $D|v|=Dv$ (`abs_solves`), including for null vectors. Thus $Dx=b$. If $|y|_j=0$, comparing $Q_D(|y|+e_j)$ and $Q_D(|y|-e_j)$ gives $(D|y|)_j\le0$, impossible at $b_j=1$ (`zero_row`). Every remaining coordinate is covered by a null vector. This proves strict positivity. Lean establishes existence and correctness for the specified witnesses. The Python implementation computes a basis and a solve. This offline solve can be as expensive as the original problem.

**Order matters.** Compare each block before summing. For two trace-only pieces take

```math
\begin{aligned} K_1&=\begin{pmatrix}1&1\\1&1\end{pmatrix},\\[7pt]
K_2&=\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\\[7pt] w&=(1,1). \end{aligned}
```

Summing first gives $2I$ and passes a global row test. Comparing first gives $D$ with diagonal 1 and off-diagonal $-2$, so the requested local bound is impossible. Its negative direction is $(1,1)$. When each original block already has nonpositive off-diagonals, no comparison loss occurs. For the tilted blocks `sharp_rows` proves equivalence with the full uniform two-residual bound under the [original assumptions](../../docs/Proofs.md#a-sharp-bound-using-the-uncondensed-residuals). For general signs an infeasible row test rules out that certificate alone.

### Relation to earlier work

[Boman, Chen, Parekh and Toledo (2005), Lemma 5, Definitions 6–7 and Theorems 8–9](https://doi.org/10.1016/j.laa.2005.03.029) relate symmetric H-matrices, generalized diagonal dominance and factor width. Their comparison matrix uses absolute diagonal entries. Our row inequalities preserve the actual diagonal, including any negative value. [Yang, Cheung and Hu (2020), Theorem 1](https://arxiv.org/pdf/2001.10485#page=3) use a positive eigenvector to align Gershgorin discs for graph metric matrices. The finite proof above constructs a shared positive vector even when the comparison matrix has a nontrivial kernel and multiple components. We make no claim of priority.

## Recovering the curvature and the sharp weight

Use the [four-piece model](../../docs/Proofs.md#four-pieces-and-one-curvature-measurement) with eight springs of stiffness two, fixed ends and zero load. The free trace is $z=(a,b,c)$ and each piece has one interior node. Add $\kappa(a-2b+c)^2$ to the quadratic energy, with arbitrary $\kappa\ge0$.

**Identify the shared measurement.** On three equally spaced nodes a stencil $L$ that vanishes on constants and affine functions and has first coefficient 1 must be $(1,-2,1)$ (`normalized_stencil`). Only the added term couples the first and third trace nodes directly. Hence $\kappa$ is entry $(1,3)$ of the **uncondensed trace block**, counting from one (`infer_exact`). The code checks the entire physical matrix against this family before using the formula. An unrelated coupling in that entry breaks the identification.

Let $p,q$ be the interior and assembled trace residuals evaluated with the actual stiffness. Let $E^2$ denote the full quadratic energy error. For fixed $r>0$ put

```math
\begin{aligned}
\gamma&=1+r,\qquad \delta=2(1-r),\\[7pt]B&=\gamma+2\kappa,\\[0.95em]
t&=\frac{\sqrt{\kappa^2+2B^2}-\kappa}{B},\\[0.95em]
\lambda(r,\kappa)&=\delta+3\kappa-\sqrt{\kappa^2+2B^2}.
\end{aligned}
```

**Sharp bound** (`automatic_bound`). For $s>0$, the following holds for every trial field if and only if $s\le\lambda(r,\kappa)$.

```math
E^2\le \frac{1+1/r}{4}\|p\|_2^2+\frac{1}{s}\|q\|_2^2.
```

If $\lambda\le0$ no positive $s$ works for this $r$. At $\kappa=1$ and $r=1/16$, `old_endpoint` recovers $(78-\sqrt{5058})/16$.

**Derivation.** Remove the curvature term and use trace weights $(1,t,1)$ and interior averages $(1/2,(1+t)/2,(1+t)/2,1/2)$. The interior row bounds vanish and the summed trace bounds are

```math
w=(\delta-\gamma t,\ \delta-2\gamma/t,\ \delta-\gamma t).
```

The ratio $t>1$ uniquely solves $B(t^2-2)+2\kappa t=0$ among positive ratios. Restoring the shared measurement gives the exact identity

```math
\begin{aligned} &z^\top(\mathrm{diag}(w)+\kappa L^\top L-\lambda I)z\\[7pt]
&\quad=\kappa\biggl((t-1)(a-c)^2\\[7pt] &\qquad+\frac{(t(a+c)-2b)^2}{t}\biggr)\\[7pt] &\quad\ge0 . \end{aligned}
```

This proves sufficiency by `coarse_test`. Taking $z=(1,t,1)$ and the stated interior averages makes the full sparse test an equality (`witness_energy`). Every larger $s$ fails that test. The previously verified realization of arbitrary residual pairs gives necessity for the actual field budget. This argument also explains why a negative middle entry of $w$ can be compatible with a positive bound.

## One stopping constant from the stiffness

When the two residual groups have the same units and fixed coordinate scaling, we can ask for the best $\tau$ such that

```math
\tau E^2\le \|p\|_2^2+\|q\|_2^2
\qquad\text{for every trial field.}
```

For $0<\tau\le2$, matching the two weights gives $r=\tau/(4-\tau)$ and $s=\tau$. The function

```math
g_\kappa(\tau)=\tau-\lambda(\tau/(4-\tau),\kappa)
```

is continuous and strictly increasing on $[0,2]$ with opposite signs at the ends. Hence there is exactly one root $`\tau_*`$ in $`(0,2)`$. The requested bound holds precisely for $`0<\tau\le\tau_*`$ (`optimal`). Values above 2 would imply a bound at 2, which already fails.

**Use in a solve.** For a positive certified lower endpoint $\ell$ and desired energy tolerance $\varepsilon\ge0$, accept if $`\|p\|_2^2+\|q\|_2^2\le\ell\varepsilon^2`$. This criterion requires a conforming trial and the true discrete equilibrium rows. It applies to a field from FE or a neural operator under these assumptions. Changing coordinates, units or the stiffness can change the best constant.

### Exact rational bisection

For rational $\kappa$ and a trial value $\tau$, set $r=\tau/(4-\tau)$ and $H=2(1-r)+3\kappa-\tau$. The safe side is decided without a square root.

```math
\begin{gathered} g_\kappa(\tau)\le0\\[7pt]
\Longleftrightarrow\quad H\ge0\ \text{ and }\\[7pt]
\kappa^2+2(1+r+2\kappa)^2\le H^2 . \end{gathered}
```

The sign test is essential. The Lean function `bisect` starts at $[0,2]$. After $n$ steps, `bracket` and `certified` prove that $`\ell\le\tau_*<u`$, $u-\ell=2/2^n$, every positive lower endpoint is safe and the upper endpoint fails. The proof covers all $n$ and all rational $\kappa\ge0$. The replay executes `#eval DDM.Scaling.bisect 1 48` and checks the exact pair

```math
\begin{aligned} \biggl(&\frac{11740698719131}{35184372088832},\\[7pt]
&\frac{46962794876525}{140737488355328}\biggr). \end{aligned}
```

For $\kappa=1$, $`1/\tau_*\approx2.99678689749`$. The earlier pair $17/4$ and $100/43$ would give a common coefficient $17/4$ by taking the larger. The optimized common coefficient is about 29.5% smaller. This comparison concerns a single coefficient on the sum. If the trace residual dominates, the previous separate weights can give a smaller bound.

### Independent checks against the full stiffness

The SymPy script assembles the seven free rows from the eight physical springs and the curvature stencil in node order, then permutes them. For each $\kappa$ below it performs 48 bisections, checks the full $K-\ell I$ by exact symmetric elimination, finds $x$ with $x^\top(K-uI)x<0$ and verifies that the field $K^{-1}x$ fails the proposed bound at $u$.

| Curvature stiffness | Best $`1/\tau_*`$, rounded |
|---:|---:|
| 0 | 3.284268 |
| 1/2 | 3.064644 |
| 1 | 2.996787 |
| 2 | 2.944473 |
| 10 | 2.886843 |

A second experiment uses $n$ pieces with spring stiffness $2+((7j+3)\bmod 13)$ for $j=0,\ldots,2n-1$ and $r=1/(8n^2)$. It brackets the largest admissible trace parameter $s$ with 36 bisections of an independently assembled Schur matrix. The row algorithm must return a positive vector at the lower endpoint and an obstruction at the upper one. Each failed case is checked on a full trial field. The entries below are rounded for display. Run the script for exact decisions.

| Pieces | Lower, feasible | Upper, infeasible |
|---:|---:|---:|
| 3 | 3.85321251643 | 3.85321251657 |
| 5 | 0.99254145203 | 0.99254145217 |
| 8 | 0.52456738408 | 0.52456738422 |
| 12 | 0.17548540281 | 0.17548540296 |

The closed form applies to the stated four-piece geometry. The matrix experiments use fixed blocks and floating-point residuals. A certified residual bound would also account for roundoff.

## Verification scope

| Module | Named theorems | Other named declarations | Entries including generated names | Direct project references |
|---|---:|---:|---:|---:|
| `Substructures` | 74 | 41 | 210 | 1,065 |
| `Scaling` | 51 | 29 | 117 | 594 |

The first module is the unchanged source for the [assembled Schur proofs](../../docs/Proofs.md#checking-the-assembled-schur-proofs). The second imports it. Each direct reference counts one ordered source–target pair from declaration types or bodies to the module or project. Generated entries are included. Both modules passed Lean 4.36.0 compilation, kernel replay and the axiom audit with the pinned Mathlib revision. The only axiom dependencies found were `propext`, `Classical.choice` and `Quot.sound`. The core CI and inventory have separate counts.

## Proof dependencies

Each arrow follows a reference in the source theorem's proof term. The replay checks every displayed arrow against Lean. It also exports the complete type and body references.

<p id="chapter-route-71" align="center"><a href="../../Visualization/routes/chapter-route-71.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-71-mobile.svg"><img src="../../Visualization/routes/chapter-route-71.svg" width="1080" alt="Row constraints and the Schur estimate"></picture></a></p><p><strong>Fig. A1.</strong> Row constraints and the Schur estimate.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart LR
  sharp_rows --> feasible --> build_scale --> from_solve --> abs_solves
  synchronize --> common_rows --> gather_inner
  feasible --> rows_psd --> net_energy
  certified --> bracket --> acceptsQ_iff
  certified --> unique_root --> gap_mono
  certified --> optimal --> uniform_iff --> automatic_bound
  automatic_bound --> family_test --> family_lower --> restored_square
  family_test --> witness_energy --> strip_family
  family_lower --> family_rows
```</pre></details>

## Reproduce the results

Use the versions pinned at the repository root. Run `lake build` there. Copy the Python replay block below into `check_schur.py`, then run `lake env python check_schur.py` in that directory. The script uses the standard library, reads both Markdown files and writes to a new temporary directory. It verifies source digests, compiles with warnings as errors, replays both modules with `leanchecker`, runs the project's axiom audit, checks direct edges and executes the rational bisection. The directory includes `Substructures.json`, `Scaling.json`, sorted edge lists and the two extracted Lean files. No modification of the core inventory is required.

For the independent numerical checks, run the final Python block with SymPy 1.14.0 and assertions enabled. The generic row routine expects rational symmetric blocks, each ordered as private unknowns followed by all trace unknowns. It returns a common scaling or a negative direction. Its dense elimination targets small exact tests. It has no verified runtime or roundoff guarantee on large meshes.

### Substructures source

<details>
<summary>Substructures.lean · 74 named theorems</summary>

```lean4 Substructures
module
public import Mathlib.Tactic.FinCases
public import DDM.Assembly
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
open Matrix
namespace DDM.Substructure
open DDM.MatrixEnergy DDM.Schur

section Elimination
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq I]
variable {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

theorem inner_iff (ha : A.PosDef) (f u : I → ℝ) (v : J → ℝ) :
    A *ᵥ u + B *ᵥ v = f ↔ u = recover A B f v := by
  have hr : A *ᵥ recover A B f v = f - B *ᵥ v := by
    rw [recover, mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha.isUnit),
      one_mulVec]
  rw [← eq_sub_iff_add_eq, ← hr]
  exact ha.mulVec_injective.eq_iff

omit [Fintype J] in
theorem schur_psd (ha : A.PosDef) (hk : (fromBlocks A B Bᴴ D).PosSemidef) :
    (S A B D).PosSemidef := by
  let _ := ha.isUnit.invertible
  exact (Matrix.PosDef.fromBlocks₁₁ B D ha).mp hk

theorem local_split (ha : A.PosDef) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (u : I → ℝ) (v : J → ℝ) :
    Q (fromBlocks A B Bᴴ D) (Sum.elim u v) =
      Q A (u + (A⁻¹ * B) *ᵥ v) + Q (S A B D) v := by
  let _ := ha.isUnit.invertible
  unfold Q S
  simpa only [star_trivial, dotProduct_mulVec] using
    (Matrix.schur_complement_eq₁₁ B D u v ha.1)

theorem local_zero (ha : A.PosDef) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (u : I → ℝ) (v : J → ℝ) :
    (fromBlocks A B Bᴴ D) *ᵥ Sum.elim u v = 0 ↔
      u = -((A⁻¹ * B) *ᵥ v) ∧ S A B D *ᵥ v = 0 := by
  have hi : A *ᵥ u + B *ᵥ v = 0 ↔ u = -((A⁻¹ * B) *ᵥ v) := by
    rw [inner_iff ha]
    rw [recover,zero_sub,mulVec_neg,mulVec_mulVec]
  rw [fromBlocks_mulVec]
  constructor
  · intro he
    have hu := hi.mp (funext fun j => congrFun he (Sum.inl j))
    have hv : Bᴴ *ᵥ u + D *ᵥ v = 0 := funext fun j => congrFun he (Sum.inr j)
    rw [hu,mulVec_neg,neg_add_eq_sub] at hv
    exact ⟨hu, by simpa only [S,sub_mulVec,mulVec_mulVec,Matrix.mul_assoc] using hv⟩
  · rintro ⟨hu,hv⟩
    funext j
    cases j with
    | inl j => exact congrFun (hi.mpr hu) j
    | inr j =>
      have ht : Bᴴ *ᵥ u + D *ᵥ v = 0 := by
        rw [hu,mulVec_neg,neg_add_eq_sub]
        simpa only [S,sub_mulVec,mulVec_mulVec,Matrix.mul_assoc] using hv
      exact congrFun ht j

theorem off_equilibrium (ha : A.PosDef) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (u f : I → ℝ) (v g : J → ℝ) :
    Bᴴ *ᵥ u + D *ᵥ v - g =
    (S A B D *ᵥ v - rhs A B f g) + Bᴴ *ᵥ (A⁻¹ *ᵥ (A *ᵥ u + B *ᵥ v - f)) := by
  rw [S,rhs,sub_mulVec,mulVec_sub,mulVec_add,mulVec_mulVec u,
    A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp ha.isUnit),one_mulVec,
    mulVec_sub,mulVec_add]
  simp only [mulVec_mulVec,Matrix.mul_assoc]
  abel

end Elimination

section QuadraticForms
variable {V J : Type} [Fintype V] [Fintype J] {M : Matrix V V ℝ}

theorem scatter (R : Matrix J V ℝ) (x : V → ℝ) (y : J → ℝ) :
    x ⬝ᵥ (Rᴴ *ᵥ y) = (R *ᵥ x) ⬝ᵥ y := by
  rw [conjTranspose_eq_transpose_of_trivial,dotProduct_transpose_mulVec,dotProduct_comm]

theorem q_zero (h : M.PosSemidef) (x : V → ℝ) : Q M x = 0 ↔ M *ᵥ x = 0 := by
  simpa only [Q,star_trivial] using h.dotProduct_mulVec_zero_iff (x := x)

theorem work_iff (h : M.PosSemidef) (b : V → ℝ) :
    (∃ x, M *ᵥ x = b) ↔ ∀ z, M *ᵥ z = 0 → z ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨x,rfl⟩ z hz
    have ht : Mᵀ = M := by simpa using h.1.eq
    simpa only [ht,hz,dotProduct_zero] using dotProduct_transpose_mulVec M z x
  · intro hw
    by_contra hn
    have nb : b ∉ LinearMap.range M.mulVecLin := hn
    obtain ⟨f,hfb,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nb inferInstance
    let z : V → ℝ := fun i => f (Pi.single i 1)
    have rep (v : V → ℝ) : f v = z ⬝ᵥ v := by
      have hex : ∑ i, v i • (Pi.single i 1 : V → ℝ) = v := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      calc
        f v = f (∑ i, v i • (Pi.single i 1 : V → ℝ)) := congrArg f hex.symm
        _ = z ⬝ᵥ v := by simp [map_sum,dotProduct,z,mul_comm]
    have hmem : f (M *ᵥ z) ∈ (LinearMap.range M.mulVecLin).map f := ⟨_,⟨z,rfl⟩,rfl⟩
    rw [hf,Submodule.mem_bot,rep] at hmem
    exact hfb ((rep b).trans (hw z ((q_zero h z).mp hmem)))

theorem definite_iff (h : M.PosSemidef) :
    M.PosDef ↔ ∀ z, M *ᵥ z = 0 → z = 0 := by
  classical
  constructor
  · intro hd z hz
    exact hd.mulVec_injective (hz.trans (mulVec_zero M).symm)
  · intro hk
    refine PosDef.of_dotProduct_mulVec_pos h.1 ?_
    intro z hn
    rw [star_trivial]
    exact lt_of_le_of_ne (nonneg h z) (fun he => hn (hk z ((q_zero h z).mp he.symm)))

theorem inverse_work [DecidableEq V] (h : M.PosDef) (p : V → ℝ) :
    Q M (M⁻¹ *ᵥ p) = Q M⁻¹ p := by
  rw [Q,Q,mulVec_mulVec,M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp h.isUnit),
    one_mulVec,dotProduct_comm]

theorem square_gap (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    2 * (b ⬝ᵥ (M *ᵥ a)) =
    t⁻¹ * Q M a + t * Q M b - t⁻¹ * Q M (a - t • b) := by
  rw [expand h]
  apply mul_left_cancel₀ ht.ne'
  rw [mul_sub,mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',
      ← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne']
  ring

theorem weighted_pair (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    2 * (b ⬝ᵥ (M *ᵥ a)) ≤ t⁻¹ * Q M a + t * Q M b := by
  rw [square_gap h ht]
  exact sub_le_self _ (mul_nonneg (inv_pos.mpr ht).le (nonneg h.posSemidef _))

theorem squared_pair {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    2 * (b ⬝ᵥ a) ≤ t⁻¹ * (a ⬝ᵥ a) + t * (b ⬝ᵥ b) := by
  classical
  simpa only [Q,one_mulVec] using
    weighted_pair (M := (1 : Matrix V V ℝ)) PosDef.one ht a b

theorem neg_pair (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    -(2 * (b ⬝ᵥ (M *ᵥ a))) ≤ t⁻¹ * Q M a + t * Q M b := by
  simpa only [Q,neg_dotProduct,mulVec_neg,dotProduct_neg,neg_neg,mul_neg] using
    weighted_pair h ht a (-b)

theorem saturated (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a : V → ℝ) :
    -(2 * (a ⬝ᵥ (M *ᵥ ((-t) • a)))) =
    t⁻¹ * Q M ((-t) • a) + t * Q M a := by
  have he := square_gap h ht ((-t) • a) (-a)
  rw [smul_neg,neg_smul,sub_self] at he
  simpa only [Q,neg_smul,neg_dotProduct,mulVec_neg,dotProduct_neg,neg_neg,mul_neg,
    zero_dotProduct,mul_zero,sub_zero] using he

theorem sat_sq {t : ℝ} (ht : 0 < t) (b : V → ℝ) :
    2 * (b ⬝ᵥ (t • b)) = t⁻¹ * ((t • b) ⬝ᵥ (t • b)) + t * (b ⬝ᵥ b) := by
  classical
  have he := square_gap (M := (1 : Matrix V V ℝ)) PosDef.one ht (t • b) b
  rw [sub_self] at he
  simpa only [Q,one_mulVec,zero_dotProduct,mul_zero,sub_zero] using he

end QuadraticForms

structure Piece (I J V : Type) where
  A : Matrix I I ℝ
  B : Matrix I J ℝ
  D : Matrix J J ℝ
  R : Matrix J V ℝ
  f : I → ℝ
  g : J → ℝ

variable {T V : Type} {I J : T → Type}
variable [Fintype T] [Fintype V] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)]
variable (P : ∀ i, Piece (I i) (J i) V)

def Interior := ∀ i, (P i).A.PosDef

def Stable := ∀ i, (fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D).PosSemidef

def block (i : T) := S (P i).A (P i).B (P i).D

def assembled := ∑ i, (P i).Rᴴ * block P i * (P i).R

def load := ∑ i, (P i).Rᴴ *ᵥ rhs (P i).A (P i).B (P i).f (P i).g

def liftField (x : V → ℝ) (i : T) :=
  recover (P i).A (P i).B (P i).f ((P i).R *ᵥ x)

def bulk (u : ∀ i, I i → ℝ) (x : V → ℝ) (i : T) :=
  (P i).A *ᵥ u i + (P i).B *ᵥ ((P i).R *ᵥ x) - (P i).f

def reaction (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, (P i).Rᴴ *ᵥ ((P i).Bᴴ *ᵥ u i + (P i).D *ᵥ ((P i).R *ᵥ x) - (P i).g)

def defect (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, (P i).Rᴴ *ᵥ ((P i).Bᴴ *ᵥ ((P i).A⁻¹ *ᵥ bulk P u x i))

def Full (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  bulk P u x = 0 ∧ reaction P u x = 0

def Reduced (x : V → ℝ) := assembled P *ᵥ x = load P

theorem corrected (ha : Interior P) (u : ∀ i, I i → ℝ) (x : V → ℝ) :
    reaction P u x - defect P u x = assembled P *ᵥ x - load P := by
  rw [reaction,defect,assembled,load,sum_mulVec,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bulk
  rw [off_equilibrium (ha i) _ _ _ (P i).f,mulVec_add,add_sub_cancel_right,mulVec_sub]
  simp only [block,mulVec_mulVec,Matrix.mul_assoc]

omit [Fintype T] in
theorem recover_iff (ha : Interior P) (u : ∀ i, I i → ℝ) (x : V → ℝ) :
    bulk P u x = 0 ↔ u = liftField P x := by
  rw [funext_iff,funext_iff (f := u)]
  exact forall_congr' fun i => sub_eq_zero.trans (inner_iff (ha i) _ _ _)

theorem full_iff (ha : Interior P) (u : ∀ i, I i → ℝ) (x : V → ℝ) :
    Full P u x ↔ u = liftField P x ∧ Reduced P x := by
  rw [Full,← recover_iff P ha,Reduced]
  conv_rhs => rhs; rw [← sub_eq_zero,← corrected P ha u x]
  refine and_congr_right fun h => ?_
  have hz : defect P u x = 0 := by simp [defect,h]
  rw [hz,sub_zero]

theorem exists_iff (ha : Interior P) :
    (∃ u x, Full P u x) ↔ ∃ x, Reduced P x := by
  constructor
  · rintro ⟨u,x,h⟩
    exact ⟨x,((full_iff P ha u x).mp h).2⟩
  · rintro ⟨x,h⟩
    exact ⟨_,x,(full_iff P ha _ x).mpr ⟨rfl,h⟩⟩

def Mode (z : V → ℝ) := ∀ i, block P i *ᵥ ((P i).R *ᵥ z) = 0

def Fixed := ∀ z, Mode P z → z = 0

def extension (z : V → ℝ) (i : T) := -(((P i).A⁻¹ * (P i).B) *ᵥ ((P i).R *ᵥ z))

omit [Fintype T] in
theorem mode_iff (ha : Interior P) (z : V → ℝ) :
    Mode P z ↔ ∀ i, fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D *ᵥ
      Sum.elim (extension P z i) ((P i).R *ᵥ z) = 0 := by
  refine forall_congr' fun i => ?_
  rw [local_zero (ha i),extension,and_iff_right rfl]
  rfl

omit [Fintype V] in
theorem assembled_psd (ha : Interior P) (hk : Stable P) : (assembled P).PosSemidef :=
  posSemidef_sum _ fun i _ => (schur_psd (ha i) (hk i)).conjTranspose_mul_mul_same (P i).R

theorem energy_sum (x : V → ℝ) :
    Q (assembled P) x = ∑ i, Q (block P i) ((P i).R *ᵥ x) := by
  rw [Q,assembled,sum_mulVec,dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec,scatter]
  rfl

theorem kernel_iff (ha : Interior P) (hk : Stable P) (z : V → ℝ) :
    assembled P *ᵥ z = 0 ↔ Mode P z := by
  rw [← q_zero (assembled_psd P ha hk),energy_sum]
  have hp (i : T) : (block P i).PosSemidef := schur_psd (ha i) (hk i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg (hp i) _)]
  simp only [Finset.mem_univ,forall_const,Mode,q_zero (hp _)]

theorem positive_iff (ha : Interior P) (hk : Stable P) :
    (assembled P).PosDef ↔ Fixed P := by
  simp only [definite_iff (assembled_psd P ha hk),kernel_iff P ha hk,Fixed]

theorem difference (ha : Interior P) (hk : Stable P) {x : V → ℝ}
    (h : Reduced P x) (y : V → ℝ) : Reduced P y ↔ Mode P (y - x) := by
  rw [Reduced,← kernel_iff P ha hk,mulVec_sub,sub_eq_zero,show assembled P *ᵥ x = _ from h]

omit [Fintype T] in
theorem piece_work (ha : Interior P) (z : V → ℝ) (i : T) :
    ((P i).R *ᵥ z) ⬝ᵥ rhs (P i).A (P i).B (P i).f (P i).g =
    extension P z i ⬝ᵥ (P i).f + ((P i).R *ᵥ z) ⬝ᵥ (P i).g := by
  rw [rhs,dotProduct_sub,scatter,cross (ha i).inv,extension,neg_dotProduct,
    ← mulVec_mulVec,dotProduct_comm (P i).f,neg_add_eq_sub]

theorem load_work (ha : Interior P) (z : V → ℝ) :
    z ⬝ᵥ load P = ∑ i, (extension P z i ⬝ᵥ (P i).f + ((P i).R *ᵥ z) ⬝ᵥ (P i).g) := by
  rw [load,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => (scatter _ _ _).trans (piece_work P ha z i)

theorem compatible_iff (ha : Interior P) (hk : Stable P) :
    (∃ u x, Full P u x) ↔ ∀ z, Mode P z →
      (∑ i, (extension P z i ⬝ᵥ (P i).f + ((P i).R *ᵥ z) ⬝ᵥ (P i).g)) = 0 := by
  rw [exists_iff P ha]
  unfold Reduced
  rw [work_iff (assembled_psd P ha hk)]
  simp only [kernel_iff P ha hk,load_work P ha]

theorem all_solutions (ha : Interior P) (hk : Stable P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : Full P u x) (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    Full P v y ↔ v - u = extension P (y - x) ∧ Mode P (y - x) := by
  obtain ⟨hu,hx⟩ := (full_iff P ha u x).mp h
  have hs : liftField P y - liftField P x = extension P (y - x) := by
    funext i
    simp only [Pi.sub_apply,liftField,recover,extension,mulVec_sub,mulVec_mulVec,Matrix.mul_assoc]
    abel
  rw [full_iff P ha,difference P ha hk hx,hu,← hs,sub_left_inj]

theorem unique_iff (ha : Interior P) (hk : Stable P) :
    (∃! w : (∀ i, I i → ℝ) × (V → ℝ), Full P w.1 w.2) ↔ Fixed P := by
  classical
  constructor
  · rintro ⟨⟨u,x⟩,h,hu⟩ z hz
    have hx := ((full_iff P ha u x).mp h).2
    have hs : Reduced P (z + x) := (difference P ha hk hx _).mpr (by simpa using hz)
    have he : (liftField P (z + x), z + x) = (u,x) :=
      hu _ ((full_iff P ha _ _).mpr ⟨rfl,hs⟩)
    exact add_right_cancel (show z + x = 0 + x by rw [zero_add]; exact congrArg Prod.snd he)
  · intro hf
    have hp := (positive_iff P ha hk).mpr hf
    let x := (assembled P)⁻¹ *ᵥ load P
    have hx : Reduced P x := by
      unfold Reduced x
      rw [mulVec_mulVec,
        (assembled P).mul_nonsing_inv ((assembled P).isUnit_iff_isUnit_det.mp hp.isUnit),
        one_mulVec]
    refine ⟨(liftField P x,x),(full_iff P ha _ _).mpr ⟨rfl,hx⟩,?_⟩
    rintro ⟨v,y⟩ h
    obtain ⟨hv,hy⟩ := (full_iff P ha v y).mp h
    have he : y = x := sub_eq_zero.mp (hf _ ((difference P ha hk hx y).mp hy))
    exact Prod.ext (hv.trans (congrArg (liftField P) he)) he

def fieldEnergy (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, Q (fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D) (Sum.elim (u i) ((P i).R *ᵥ x))

def bulkCost (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, Q (P i).A⁻¹ (bulk P u x i)

omit [Fintype T] in
theorem interior_error (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : bulk P u x = 0) (v : ∀ i, I i → ℝ) (y : V → ℝ) (i : T) :
    (v - u) i + ((P i).A⁻¹ * (P i).B) *ᵥ ((P i).R *ᵥ (y - x)) =
    (P i).A⁻¹ *ᵥ bulk P v y i := by
  have he := congrFun ((recover_iff P ha u x).mp h) i
  rw [Pi.sub_apply,he,liftField,recover,bulk,mulVec_sub (P i).A⁻¹,
    mulVec_sub (P i).A⁻¹,mulVec_add,mulVec_mulVec (v i),
    (P i).A.nonsing_inv_mul ((P i).A.isUnit_iff_isUnit_det.mp (ha i).isUnit),one_mulVec]
  simp only [mulVec_sub,mulVec_mulVec,Matrix.mul_assoc]
  abel

theorem error_split (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : bulk P u x = 0) (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    fieldEnergy P (v - u) (y - x) = bulkCost P v y + Q (assembled P) (y - x) := by
  rw [fieldEnergy,bulkCost,energy_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [local_split (ha i),interior_error P ha h,inverse_work (ha i)]
  rfl

theorem residual_eq (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    reaction P v y - defect P v y = assembled P *ᵥ (y - x) := by
  rw [corrected P ha,mulVec_sub,show assembled P *ᵥ x = load P from
    ((full_iff P ha u x).mp h).2]

theorem correction_work (ha : Interior P) (hk : Stable P)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    (v : ∀ i, I i → ℝ) (y w : V → ℝ)
    (hw : assembled P *ᵥ w = reaction P v y - defect P v y) :
    fieldEnergy P (v - u) (y - x) =
      bulkCost P v y + w ⬝ᵥ (reaction P v y - defect P v y) := by
  have ht : (assembled P)ᵀ = assembled P := by simpa using (assembled_psd P ha hk).1.eq
  rw [error_split P ha h.1,Q,residual_eq P ha h]
  rw [residual_eq P ha h] at hw
  have hc := dotProduct_transpose_mulVec (assembled P) w (y - x)
  rw [ht,hw] at hc
  rw [hc]

theorem inverse_certificate [DecidableEq V] (ha : Interior P) (hk : Stable P) (hf : Fixed P)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    fieldEnergy P (v - u) (y - x) =
      bulkCost P v y + Q (assembled P)⁻¹ (reaction P v y - defect P v y) := by
  have hp := (positive_iff P ha hk).mpr hf
  rw [error_split P ha h.1,residual_eq P ha h,← inverse_work hp,mulVec_mulVec,
    (assembled P).nonsing_inv_mul ((assembled P).isUnit_iff_isUnit_det.mp hp.isUnit),
    one_mulVec]

def couplingLoad (z : V → ℝ) (i : T) := (P i).B *ᵥ ((P i).R *ᵥ z)

def cost (p : ∀ i, I i → ℝ) := ∑ i, Q (P i).A⁻¹ (p i)

def transfer (p : ∀ i, I i → ℝ) :=
  ∑ i, (P i).Rᴴ *ᵥ ((P i).Bᴴ *ᵥ ((P i).A⁻¹ *ᵥ p i))

def Test (r s : ℝ) := ∀ z, r * cost P (couplingLoad P z) + s * (z ⬝ᵥ z) ≤ Q (assembled P) z

def Budget (u : ∀ i, I i → ℝ) (x : V → ℝ) (r s : ℝ) :=
  ∀ v y, fieldEnergy P (v - u) (y - x) ≤
    (1 + r⁻¹) * bulkCost P v y + s⁻¹ * (reaction P v y ⬝ᵥ reaction P v y)

theorem transfer_pair (p : ∀ i, I i → ℝ) (z : V → ℝ) :
    -(2 * (z ⬝ᵥ transfer P p)) =
    ∑ i, -(2 * (couplingLoad P z i ⬝ᵥ ((P i).A⁻¹ *ᵥ p i))) := by
  rw [transfer,dotProduct_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scatter,scatter,couplingLoad]

theorem transfer_le (ha : Interior P) {r : ℝ} (hr : 0 < r)
    (p : ∀ i, I i → ℝ) (z : V → ℝ) :
    -(2 * (z ⬝ᵥ transfer P p)) ≤ r⁻¹ * cost P p + r * cost P (couplingLoad P z) := by
  rw [transfer_pair,cost,cost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => neg_pair (ha i).inv hr _ _

theorem transfer_eq (ha : Interior P) {r : ℝ} (hr : 0 < r) (z : V → ℝ) :
    -(2 * (z ⬝ᵥ transfer P ((-r) • couplingLoad P z))) =
    r⁻¹ * cost P ((-r) • couplingLoad P z) + r * cost P (couplingLoad P z) := by
  rw [transfer_pair,cost,cost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => saturated (ha i).inv hr _

theorem budget_of_test (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : Full P u x) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : Test P r s) :
    Budget P u x r s := by
  intro v y
  let e := y - x
  have he : Q (assembled P) e = e ⬝ᵥ reaction P v y - e ⬝ᵥ transfer P (bulk P v y) := by
    rw [Q,← residual_eq P ha h v y,dotProduct_sub]
    rfl
  rw [error_split P ha h.1]
  change cost P (bulk P v y) + Q (assembled P) e ≤
    (1 + r⁻¹) * cost P (bulk P v y) + s⁻¹ * (reaction P v y ⬝ᵥ reaction P v y)
  linarith only [he,ht e,transfer_le P ha hr (bulk P v y) e,squared_pair hs (reaction P v y) e]

theorem realize (ha : Interior P) (hp : (assembled P).PosDef)
    (p : ∀ i, I i → ℝ) (q : V → ℝ) : ∃ v y, bulk P v y = p ∧ reaction P v y = q := by
  classical
  let y := (assembled P)⁻¹ *ᵥ (q - transfer P p + load P)
  let v := fun i => recover (P i).A (P i).B (p i + (P i).f) ((P i).R *ᵥ y)
  have hb : bulk P v y = p := by
    funext i
    rw [bulk,sub_eq_iff_eq_add,inner_iff (ha i)]
  refine ⟨v,y,hb,?_⟩
  have hc := corrected P ha v y
  change reaction P v y - transfer P (bulk P v y) = _ at hc
  unfold y at hc
  rw [hb,mulVec_mulVec,
    (assembled P).mul_nonsing_inv ((assembled P).isUnit_iff_isUnit_det.mp hp.isUnit),
    one_mulVec,add_sub_cancel_right] at hc
  exact sub_left_inj.mp hc

theorem test_of_budget (ha : Interior P) (hp : (assembled P).PosDef)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : Budget P u x r s) : Test P r s := by
  intro z
  let p := (-r) • couplingLoad P z
  let q := s • z
  obtain ⟨v,y,hv,hy⟩ := realize P ha hp p q
  have bound := hb v y
  rw [error_split P ha h.1,hy] at bound
  change cost P (bulk P v y) + _ ≤ (1 + r⁻¹) * cost P (bulk P v y) + _ at bound
  rw [hv] at bound
  have ht := nonneg hp.posSemidef (y - x - z)
  have he := residual_eq P ha h v y
  change reaction P v y - transfer P (bulk P v y) = _ at he
  rw [hy,hv] at he
  rw [diff hp,← he,dotProduct_sub] at ht
  have hq : 2 * (z ⬝ᵥ q) = s⁻¹ * (q ⬝ᵥ q) + s * (z ⬝ᵥ z) := sat_sq hs z
  have hc : -(2 * (z ⬝ᵥ transfer P p)) =
      r⁻¹ * cost P p + r * cost P (couplingLoad P z) := transfer_eq P ha hr z
  linarith only [bound,ht,hq,hc]

theorem sharp_budget (ha : Interior P) (hk : Stable P) (hf : Fixed P)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : Budget P u x r s ↔ Test P r s :=
  ⟨test_of_budget P ha ((positive_iff P ha hk).mpr hf) h hr hs,
    budget_of_test P ha h hr hs⟩

theorem local_cost {W : Type} [Fintype W] [DecidableEq W] {A : Matrix W W ℝ}
    (ha : A.PosDef) {m : ℝ} (hm : 0 < m) (hl : ∀ w, m * (w ⬝ᵥ w) ≤ Q A w)
    (p : W → ℝ) : Q A⁻¹ p ≤ m⁻¹ * (p ⬝ᵥ p) := by
  have ht := hl (A⁻¹ *ᵥ p)
  rw [inverse_work ha] at ht
  have hy := squared_pair hm p (A⁻¹ *ᵥ p)
  rw [dotProduct_comm (A⁻¹ *ᵥ p) p] at hy
  unfold Q at ht ⊢
  linarith only [ht,hy]

theorem online_bound (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : Full P u x) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : Test P r s)
    (m : T → ℝ) (hm : ∀ i, 0 < m i) (hl : ∀ i w, m i * (w ⬝ᵥ w) ≤ Q (P i).A w)
    (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    fieldEnergy P (v - u) (y - x) ≤
    (1 + r⁻¹) * (∑ i, (m i)⁻¹ * (bulk P v y i ⬝ᵥ bulk P v y i)) +
    s⁻¹ * (reaction P v y ⬝ᵥ reaction P v y) := by
  refine le_trans (budget_of_test P ha h hr hs ht v y) (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => local_cost (ha i) (hm i) (hl i) _)
    (add_nonneg zero_le_one (inv_pos.mpr hr).le)

theorem three_piece_test {r s : ℝ} (hr : 0 < r) :
    (∀ a b : ℝ, r * (2*a^2 + 2*a*b + 2*b^2) + s * (a^2 + b^2) ≤
      2*a^2 - 2*a*b + 2*b^2) ↔ 3*r + s ≤ 1 := by
  constructor
  · intro h
    linarith only [h 1 1]
  · intro h a b
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg a) (sq_nonneg b))
    have h₂ := mul_nonneg (add_nonneg zero_le_one hr.le) (sq_nonneg (a-b))
    linarith only [h₁,h₂]

def springs (u v w a b : ℝ) :=
  2 * (u^2 + (u-a)^2 + (a-v)^2 + (v-b)^2 + (b-w)^2 + w^2)

def rawSq (u v w a b : ℝ) := (4*a-2*(u+v))^2 + (4*b-2*(v+w))^2

def innerSq (u v w a b : ℝ) :=
  (4*u-2*a)^2 + (4*v-2*(a+b))^2 + (4*w-2*b)^2

def margin (r s u v w a b : ℝ) :=
  (1+r⁻¹) * innerSq u v w a b / 4 + s⁻¹ * rawSq u v w a b - springs u v w a b

theorem hidden_error (t : ℝ) :
    rawSq t t t t t = 0 ∧ innerSq t t t t t = 8*t^2 ∧ springs t t t t t = 4*t^2 := by
  unfold rawSq innerSq springs
  constructor
  · ring
  · constructor <;> ring

theorem margin_split {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u v w a b : ℝ) :
    margin r s u v w a b =
      ((4*u-2*a-2*r*a)^2 + (4*v-2*(a+b)-2*r*(a+b))^2 + (4*w-2*b-2*r*b)^2)/(4*r) +
      ((4*a-2*(u+v)-s*a)^2 + (4*b-2*(v+w)-s*b)^2)/s +
      ((1-(3*r+s))*(a^2+b^2) + (1+r)*(a-b)^2) := by
  unfold margin innerSq rawSq springs
  field_simp
  ring

theorem witness {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    margin r s ((4*r+s)/2) (4*r+s) ((4*r+s)/2) (3*r+s) (3*r+s) =
    2*(3*r+s)*(1-(3*r+s)) := by
  unfold margin innerSq rawSq springs
  field_simp
  ring

theorem spring_budget_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∀ u v w a b, 0 ≤ margin r s u v w a b) ↔ 3*r+s ≤ 1 := by
  constructor
  · intro h
    have hn := h ((4*r+s)/2) (4*r+s) ((4*r+s)/2) (3*r+s) (3*r+s)
    rw [witness hr hs] at hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))
  · intro h u v w a b
    rw [margin_split hr hs]
    have h₀ := sub_nonneg.mpr h
    positivity

theorem boundary_examples :
    margin (1/4) (1/4) (5/8) (5/4) (5/8) 1 1 = 0 ∧
    springs (5/8) (5/4) (5/8) 1 1 = 19/8 ∧
    margin (1/4) (1/2) (3/4) (3/2) (3/4) (5/4) (5/4) = -5/8 ∧
    springs (3/4) (3/2) (3/4) (5/4) (5/4) = 7/2 := by
  norm_num [margin,innerSq,rawSq,springs]

def tilt (r : ℝ) (i : T) :=
  let H := (P i).B * (P i).R
  fromBlocks ((1+r) • (P i).A) ((1+r) • H) ((1+r) • Hᴴ) ((P i).Rᴴ * (P i).D * (P i).R)

omit [Fintype T] [∀ i, DecidableEq (I i)] in
theorem tilt_energy (r : ℝ) (i : T) (u : I i → ℝ) (z : V → ℝ) :
    Q (tilt P r i) (Sum.elim u z) =
    (1+r) * Q (fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D)
        (Sum.elim u ((P i).R *ᵥ z)) - r * Q (P i).D ((P i).R *ᵥ z) := by
  simp only [tilt,Q,fromBlocks_mulVec,sumElim_dotProduct_sumElim,smul_mulVec,
    Sum.elim_comp_inr,Sum.elim_comp_inl,
    dotProduct_add,dotProduct_smul,smul_eq_mul,conjTranspose_mul,← mulVec_mulVec,scatter]
  ring

omit [Fintype T] in
theorem tilt_split (ha : Interior P) (r : ℝ) (i : T) (u : I i → ℝ) (z : V → ℝ) :
    Q (tilt P r i) (Sum.elim u z) =
    (1+r) * Q (P i).A (u - extension P z i) + Q (block P i) ((P i).R *ᵥ z)
      - r * Q (P i).A⁻¹ (couplingLoad P z i) := by
  rw [tilt_energy,local_split (ha i),extension,sub_neg_eq_add]
  have he : Q (block P i) ((P i).R *ᵥ z) =
      Q (P i).D ((P i).R *ᵥ z) - Q (P i).A⁻¹ (couplingLoad P z i) := by
    simp only [block,S,Q,sub_mulVec,dotProduct_sub,← mulVec_mulVec,scatter,couplingLoad]
  rw [show S (P i).A (P i).B (P i).D = block P i from rfl,he]
  ring

def Sparse (r s : ℝ) := ∀ (u : ∀ i, I i → ℝ) (z : V → ℝ),
  s * (z ⬝ᵥ z) ≤ ∑ i, Q (tilt P r i) (Sum.elim (u i) z)

theorem sparse_iff (ha : Interior P) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Sparse P r s ↔ Test P r s := by
  have eqn (u : ∀ i, I i → ℝ) (z : V → ℝ) :
      (∑ i, Q (tilt P r i) (Sum.elim (u i) z)) =
      (1+r) * (∑ i, Q (P i).A (u i - extension P z i)) + Q (assembled P) z -
      r * cost P (couplingLoad P z) := by
    simp only [tilt_split P ha,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,energy_sum,cost]
  constructor
  · intro h z
    have he := h (extension P z) z
    rw [eqn] at he
    simp only [sub_self,show ∀ i, Q (P i).A 0 = 0 from fun i => by simp [Q],
      Finset.sum_const_zero,mul_zero,zero_add] at he
    linarith only [he]
  · intro h u z
    rw [eqn]
    have hn := mul_nonneg (add_nonneg zero_le_one hr.le)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        nonneg (ha i).posSemidef (u i - extension P z i))
    linarith only [hn,h z]

section Scaling
variable {N : Type} [Fintype N] [DecidableEq N]

def charge (M : Matrix N N ℝ) (h : N → ℝ) (i j : N) :=
  if i = j then M i j else -|M i j| * h j / h i

def floorRow (M : Matrix N N ℝ) (h : N → ℝ) (i : N) := ∑ j, charge M h i j

theorem pair_floor (a b m u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    -|m| * v / u * a^2 + -|m| * u / v * b^2 ≤ 2*a*(m*b) := by
  have h₁ : 2 * |a| * |b| ≤ v / u * a^2 + u / v * b^2 := by
    have hx := sq_nonneg (v * |a| - u * |b|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hx
    field_simp
    linarith only [hx]
  have h₂ := neg_abs_le (a*(m*b))
  rw [abs_mul,abs_mul] at h₂
  simp only [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg m),h₂]

theorem floor_bound {M : Matrix N N ℝ} (hm : M.IsHermitian)
    {h : N → ℝ} (hh : ∀ i, 0 < h i) (x : N → ℝ) :
    (∑ i, floorRow M h i * (x i)^2) ≤ Q M x := by
  let g := fun i j => charge M h i j * (x i)^2
  have hpair (i j : N) : g i j + g j i ≤ 2 * x i * (M i j * x j) := by
    have hs : M j i = M i j := by simpa using congrArg (fun A => A i j) hm.eq
    by_cases he : i = j
    · subst j
      simp only [g,charge,ite_true]
      exact le_of_eq (by ring)
    · simp only [g,charge,ite_eq_right he,ite_eq_right (Ne.symm he),hs]
      exact pair_floor _ _ _ _ _ (hh i) (hh j)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc] at ht
  rw [Finset.sum_comm (f := fun i j => g j i)] at ht
  simp only [g,← Finset.sum_mul] at ht
  simp only [floorRow,Q,mulVec,dotProduct]
  linarith only [ht]

end Scaling

variable [DecidableEq V] {W : Type} [Fintype W]

def stripped (r : ℝ) (L : Matrix W V ℝ) (C : T → Matrix W W ℝ) (i : T) :=
  tilt P r i - fromBlocks 0 0 0 (Lᴴ * C i * L)

omit [Fintype T] [∀ i, DecidableEq (I i)] [DecidableEq V] in
theorem restore (r : ℝ) (L : Matrix W V ℝ) (C : T → Matrix W W ℝ)
    (i : T) (u : I i → ℝ) (z : V → ℝ) :
    Q (tilt P r i) (Sum.elim u z) =
    Q (stripped P r L C i) (Sum.elim u z) + Q (C i) (L *ᵥ z) := by
  rw [stripped,Q,Q,sub_mulVec,dotProduct_sub]
  simp only [fromBlocks_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,
    add_zero,zero_add,sumElim_dotProduct_sumElim,dotProduct_zero,
    ← mulVec_mulVec,scatter,Q,sub_add_cancel]

def Rows (K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ) (w : V → ℝ)
    (h : ∀ i, I i ⊕ V → ℝ) :=
  (∀ i, (K i).IsHermitian) ∧
  (∀ i j, 0 < h i j) ∧
  (∀ i j, 0 ≤ floorRow (K i) (h i) (Sum.inl j)) ∧
  (∀ j, w j ≤ ∑ i, floorRow (K i) (h i) (Sum.inr j))

theorem glue_rows {K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ} {w : V → ℝ}
    {h : ∀ i, I i ⊕ V → ℝ} (hh : Rows K w h) (u : ∀ i, I i → ℝ) (z : V → ℝ) :
    (∑ j, w j * (z j)^2) ≤ ∑ i, Q (K i) (Sum.elim (u i) z) := by
  obtain ⟨hs,hp,hi,hb⟩ := hh
  let b := fun i j => floorRow (K i) (h i) (Sum.inr j) * (z j)^2
  have piece (i : T) : ∑ j, b i j ≤ Q (K i) (Sum.elim (u i) z) := by
    refine le_trans ?_ (floor_bound (hs i) (hp i) _)
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => mul_nonneg (hi i j) (sq_nonneg _))
  have trace : (∑ j, w j * (z j)^2) ≤ ∑ i, ∑ j, b i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [b,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)
  exact trace.trans (Finset.sum_le_sum fun i _ => piece i)

theorem coarse_test (ha : Interior P) {r s : ℝ} (hr : 0 < r)
    {L : Matrix W V ℝ} {C : T → Matrix W W ℝ} {w : V → ℝ}
    {h : ∀ i, I i ⊕ V → ℝ} (hh : Rows (stripped P r L C) w h)
    (hc : ∀ z, s * (z ⬝ᵥ z) ≤ (∑ j, w j * (z j)^2) + Q (∑ i, C i) (L *ᵥ z)) : Test P r s := by
  apply (sparse_iff P ha hr s).mp
  intro u z
  have hn := hc z
  simp only [Q,sum_mulVec,dotProduct_sum] at hn
  simp only [restore P r L C,Finset.sum_add_distrib]
  exact hn.trans (add_le_add_left (glue_rows hh u z) _)

def comparison {N : Type} [DecidableEq N] (M : Matrix N N ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j => if i = j then M i j else -|M i j|

theorem same_rows {N : Type} [Fintype N] [DecidableEq N] (M : Matrix N N ℝ)
    (h : N → ℝ) (i : N) : floorRow (comparison M) h i = floorRow M h i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j <;> simp [charge,comparison,he]

theorem no_rows (K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ) (s : ℝ)
    (u : ∀ i, I i → ℝ) (z : V → ℝ)
    (hw : ∑ i, Q (comparison (K i)) (Sum.elim (u i) z) < s * (z ⬝ᵥ z)) :
    ¬ ∃ h, Rows K (fun _ => s) h := by
  rintro ⟨h,hs,hp,hi,hb⟩
  apply (not_le.mpr hw)
  rw [dotProduct,Finset.mul_sum]
  simp only [← sq]
  refine glue_rows (w := fun _ => s) (K := fun i => comparison (K i)) (h := h) ⟨?_,hp,?_,?_⟩ u z
  · intro i
    ext j k
    have he : K i k j = K i j k := by simpa using congrArg (fun A => A j k) (hs i).eq
    simp [comparison,he,eq_comm]
  · simpa only [same_rows] using hi
  · simpa only [same_rows] using hb

def inc4 : Fin 4 → Fin 3 → ℝ :=
  ![![1,0,0],![1,1,0],![0,1,1],![0,0,1]]

def bend : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ => ![1,-2,1]

def share (i : Fin 4) : Matrix (Fin 1) (Fin 1) ℝ := if i = 0 then 1 else 0

def bar4 (i : Fin 4) : Piece (Fin 1) (Fin 3) (Fin 3) := {
  A := (4:ℝ) • 1
  B := Matrix.of fun _ j => -2 * inc4 i j
  D := (2:ℝ) • diagonal (inc4 i) + bendᴴ * share i * bend
  R := 1
  f := 0
  g := 0 }

def scales4 (i : Fin 4) : Fin 1 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => ![4,17/2,17/2,4] i) ![8,9,8]

def panel (i : Fin 4) :=
  let H := Matrix.of fun (_ : Fin 1) j => (-17/8:ℝ) * inc4 i j
  fromBlocks ((17/4:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) H Hᴴ
    ((2:ℝ) • diagonal (inc4 i))

theorem strip_panel (i : Fin 4) :
    stripped bar4 (1/16) bend share i = panel i := by
  ext j k
  cases j <;> cases k <;>
    simp [stripped,tilt,bar4,panel,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
          fromBlocks_apply₂₁,fromBlocks_apply₂₂] <;> ring

theorem panel_sym (i : Fin 4) : (panel i).IsHermitian := by
  unfold panel
  apply IsHermitian.fromBlocks
  · simp [IsHermitian]
  · rfl
  · simp [IsHermitian]

theorem bar_interior : Interior bar4 := by
  intro i
  exact PosDef.smul (PosDef.one) (show (0:ℝ) < 4 by norm_num)

set_option maxHeartbeats 1000000 in
theorem bar_rows : Rows (stripped bar4 (1/16) bend share) ![87/128,-1/72,87/128] scales4 := by
  unfold Rows
  simp only [strip_panel]
  refine ⟨panel_sym,?_,?_,?_⟩
  · intro i j
    cases j with
    | inl j => fin_cases i <;> norm_num [scales4]
    | inr j => fin_cases j <;> norm_num [scales4]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [floorRow,charge,scales4,panel,inc4,Fintype.sum_sum_type,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;>
      norm_num [floorRow,charge,scales4,panel,inc4,Fintype.sum_sum_type,Fin.sum_univ_succ,
        diagonal_apply]

theorem curvature (a b c : ℝ) :
    43/100 * (a*a+b*b+c*c) ≤
      87/128*a^2 - 1/72*b^2 + 87/128*c^2 + (a-2*b+c)^2 := by
  linarith only [sq_nonneg (a-c),sq_nonneg (7199*(a+c)-12800*b),sq_nonneg b]

theorem bar_test : Test bar4 (1/16) (43/100) := by
  refine coarse_test bar4 bar_interior (by norm_num) bar_rows ?_
  intro z
  have hs : (∑ i, share i) = 1 := by simp [share]
  rw [hs,Q,one_mulVec]
  norm_num [bend,mulVec,dotProduct,Fin.sum_univ_succ]
  linarith only [curvature (z 0) (z 1) (z 2)]

set_option maxHeartbeats 1800000 in
theorem bar_obstruction {s : ℝ} (hs : 0 ≤ s) : ¬ ∃ h, Rows (tilt bar4 (1/16)) (fun _ => s) h := by
  let u : Fin 4 → Fin 1 → ℝ := fun i _ => ![1/2,1,1,1/2] i
  let z : Fin 3 → ℝ := fun _ => 1
  refine no_rows _ _ u z ?_
  have h (i : Fin 4) : tilt bar4 (1/16) i =
      panel i + fromBlocks 0 0 0 (bendᴴ * share i * bend) := sub_eq_iff_eq_add.mp (strip_panel i)
  have val : (∑ i, Q (comparison (tilt bar4 (1/16) i)) (Sum.elim (u i) z)) = -21/8 := by
    simp only [h]
    norm_num [u,z,Q,dotProduct,mulVec,comparison,panel,inc4,Fintype.sum_sum_type,
      Fin.sum_univ_succ,diagonal_apply,one_apply,share,bend,Matrix.mul_apply,Function.swap]
  rw [val]
  exact lt_of_lt_of_le (by norm_num : (-21/8:ℝ) < 0) (mul_nonneg hs (by norm_num [z,dotProduct,Fin.sum_univ_succ]))

theorem zero_bar : Full bar4 0 0 := by
  constructor
  · funext i
    simp [bulk,bar4]
  · simp [reaction,bar4]

theorem scaled_stop (v : Fin 4 → Fin 1 → ℝ) (y : Fin 3 → ℝ) :
    fieldEnergy bar4 v y ≤
      17 * bulkCost bar4 v y + (100/43) * (reaction bar4 v y ⬝ᵥ reaction bar4 v y) := by
  have ht := budget_of_test bar4 bar_interior zero_bar (by norm_num : (0:ℝ) < 1/16)
    (by norm_num : (0:ℝ) < 43/100) bar_test v y
  norm_num at ht
  exact ht

theorem raw_stop (v : Fin 4 → Fin 1 → ℝ) (y : Fin 3 → ℝ) :
    fieldEnergy bar4 v y ≤
      (17/4) * (∑ i, bulk bar4 v y i ⬝ᵥ bulk bar4 v y i) +
      (100/43) * (reaction bar4 v y ⬝ᵥ reaction bar4 v y) := by
  have he (i : Fin 4) (p : Fin 1 → ℝ) : Q (bar4 i).A⁻¹ p = (1/4) * (p ⬝ᵥ p) := by
    have hm : (bar4 i).A⁻¹ *ᵥ p = (1/4:ℝ) • p := by
      apply (bar_interior i).mulVec_injective
      rw [mulVec_mulVec,(bar4 i).A.mul_nonsing_inv
        ((bar4 i).A.isUnit_iff_isUnit_det.mp (bar_interior i).isUnit),one_mulVec]
      simp only [bar4,smul_mulVec,one_mulVec,smul_smul]
      norm_num
    rw [Q,hm,dotProduct_smul,smul_eq_mul]
  have hb := scaled_stop v y
  simp only [bulkCost,he,← Finset.mul_sum] at hb
  linarith only [hb]

def limit4 : ℝ := (78 - Real.sqrt 5058) / 16

def rem4 (z : Fin 3 → ℝ) :=
  let d := 47/8 - limit4
  d * (15/8-limit4) * (z 0-z 2)^2 / 2 + (d*z 1 - 49/16*(z 0+z 2))^2

set_option maxHeartbeats 2200000 in
theorem bar_identity (u : Fin 4 → Fin 1 → ℝ) (z : Fin 3 → ℝ) :
    (47/8-limit4) * ((∑ i, Q (tilt bar4 (1/16) i) (Sum.elim (u i) z)) -
      limit4 * (z ⬝ᵥ z)) = rem4 z + (47/8-limit4) * (17/16) *
      ((2*u 0 0-z 0)^2 + (2*u 1 0-z 0-z 1)^2 +
       (2*u 2 0-z 1-z 2)^2 + (2*u 3 0-z 2)^2) := by
  have h (i : Fin 4) : tilt bar4 (1/16) i =
      panel i + fromBlocks 0 0 0 (bendᴴ * share i * bend) := sub_eq_iff_eq_add.mp (strip_panel i)
  simp only [h]
  norm_num [Q,dotProduct,mulVec,panel,inc4,Fintype.sum_sum_type,Fin.sum_univ_succ,
    diagonal_apply,one_apply,share,bend,Matrix.mul_apply,Function.swap,rem4,limit4]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5058 by norm_num)
  linarith only [congrArg (fun k => k*(z 0+z 2)^2) hs]

theorem bar_endpoint (s : ℝ) : Test bar4 (1/16) s ↔ s ≤ limit4 := by
  have hl : 0 < 15/8-limit4 := by
    unfold limit4
    have h := Real.sqrt_nonneg 5058
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5058 by norm_num)]
  let d : ℝ := 47/8-limit4
  have hd : 0 < d := by unfold d; linarith
  rw [← sparse_iff bar4 bar_interior (by norm_num : (0:ℝ) < 1/16)]
  constructor
  · intro h
    let z : Fin 3 → ℝ := ![d,49/8,d]
    let u : Fin 4 → Fin 1 → ℝ := fun i _ => ![d/2,(d+49/8)/2,(d+49/8)/2,d/2] i
    have he := bar_identity u z
    have hz : rem4 z = 0 := by norm_num [rem4,z,d]; ring
    rw [hz,zero_add] at he
    have hzero : (∑ i, Q (tilt bar4 (1/16) i) (Sum.elim (u i) z)) = limit4 * (z ⬝ᵥ z) := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left hd.ne'
      rw [show d = 47/8-limit4 from rfl,he]
      norm_num [u,z]
      right
      ring
    have hn : 0 < z ⬝ᵥ z := by norm_num [z,dotProduct,Fin.sum_univ_succ]; positivity
    exact (mul_le_mul_iff_left₀ hn).mp ((h u z).trans_eq hzero)
  · intro hs u z
    have hn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    apply le_trans (mul_le_mul_of_nonneg_right hs hn)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hd
    rw [show d = 47/8-limit4 from rfl,bar_identity]
    unfold rem4
    dsimp only
    unfold d at hd
    positivity

theorem bar_sharp {s : ℝ} (hs : 0 < s) :
    Budget bar4 0 0 (1/16) s ↔ s ≤ limit4 := by
  have hp : (assembled bar4).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · unfold assembled IsHermitian
      rw [conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold block S
      by_cases hi : i = 0 <;> simp [bar4,share,Matrix.mul_assoc,hi]
    · intro z hz
      have hn : 0 < z ⬝ᵥ z := by simpa using dotProduct_self_star_pos_iff.mpr hz
      have hc : 0 ≤ cost bar4 (couplingLoad bar4 z) :=
        Finset.sum_nonneg fun i _ => nonneg (bar_interior i).inv.posSemidef _
      rw [star_trivial]
      exact lt_of_lt_of_le (by positivity) (bar_test z)
  rw [← bar_endpoint]
  exact ⟨test_of_budget bar4 bar_interior hp zero_bar (by norm_num) hs,
    budget_of_test bar4 bar_interior zero_bar (by norm_num) hs⟩

end DDM.Substructure
```

</details>

### Scaling source

<details>
<summary>Scaling.lean · 51 named theorems</summary>

```lean4 Scaling
module
public import Substructures

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Substructure
namespace DDM.Scaling

section Construction
variable {N : Type} [Fintype N] {M : Matrix N N ℝ}

def av (x : N → ℝ) : N → ℝ := fun i => |x i|

def Contracts (M : Matrix N N ℝ) := ∀ x, Q M (av x) ≤ Q M x

theorem abs_solves (hp : M.PosSemidef) (hc : Contracts M) {x b : N → ℝ}
    (he : M *ᵥ x = b) (hb : ∀ i, 0 ≤ b i) : M *ᵥ av x = b := by
  have hm : Mᵀ = M := by simpa using hp.1.eq
  have hsym := dotProduct_transpose_mulVec M x (av x)
  rw [hm,he] at hsym
  have hle : x ⬝ᵥ b ≤ av x ⬝ᵥ b :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) (hb i)
  have hn := nonneg hp (av x - x)
  have hu := hc x
  unfold Q at hn hu
  rw [he] at hu
  rw [mulVec_sub,he,sub_dotProduct,dotProduct_sub,dotProduct_sub,hsym] at hn
  have hz : Q M (av x - x) = 0 := by
    rw [Q,mulVec_sub,he,sub_dotProduct,dotProduct_sub,dotProduct_sub,hsym]
    linarith only [hn,hu,hle]
  rw [q_zero hp,mulVec_sub,he,sub_eq_zero] at hz
  exact hz

theorem zero_row [DecidableEq N] (hm : M.IsHermitian) (hc : Contracts M)
    {x : N → ℝ} (h : ∀ i, 0 ≤ x i) {j : N} (hj : x j = 0) : (M *ᵥ x) j ≤ 0 := by
  let e := (Pi.single j 1 : N → ℝ)
  have ha : av (x-e) = x+e := by
    funext i
    by_cases he : i = j
    · subst i
      simp [av,e,hj]
    · simp [av,e,Pi.single_eq_of_ne he,abs_of_nonneg (h i)]
  have ht : Mᵀ = M := by simpa using hm.eq
  have hs := dotProduct_transpose_mulVec M x e
  rw [ht] at hs
  have hn := hc (x-e)
  rw [ha] at hn
  simp only [Q,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
    dotProduct_sub,hs] at hn
  have he : e ⬝ᵥ (M *ᵥ x) = (M *ᵥ x) j := by simp [e]
  linarith only [hn,he]

def Silent (M : Matrix N N ℝ) (i : N) := ∀ z, M *ᵥ z = 0 → z i = 0

open scoped Classical in
def mask (M : Matrix N N ℝ) (i : N) : ℝ := if Silent M i then 1 else 0

def liftScale (x : N → ℝ) (k : N → N → ℝ) := av x + ∑ j, av (k j)

theorem mask_solve (hp : M.PosSemidef) : ∃ x, M *ᵥ x = mask M := by
  rw [work_iff hp]
  intro z hz
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : Silent M i
  · simp [hi z hz]
  · simp [mask,hi]

theorem cover_null : ∃ k : N → N → ℝ,
    (∀ i, M *ᵥ k i = 0) ∧ (∀ i, ¬ Silent M i → k i i ≠ 0) := by
  classical
  have h (i : N) : ∃ z, M *ᵥ z = 0 ∧ (¬ Silent M i → z i ≠ 0) := by
    by_cases hi : Silent M i
    · exact ⟨0,mulVec_zero _,fun hn => (hn hi).elim⟩
    unfold Silent at hi
    push Not at hi
    obtain ⟨z,hz,hn⟩ := hi
    exact ⟨z,hz,fun _ => hn⟩
  choose k hk hn using h
  exact ⟨k,hk,hn⟩

theorem from_solve (hp : M.PosSemidef) (hc : Contracts M) {x : N → ℝ}
    (he : M *ᵥ x = mask M) {k : N → N → ℝ} (hk : ∀ i, M *ᵥ k i = 0)
    (hv : ∀ i, ¬ Silent M i → k i i ≠ 0) :
    (∀ i, 0 < liftScale x k i) ∧ M *ᵥ liftScale x k = mask M := by
  classical
  have hx := abs_solves hp hc he (by intro i; unfold mask; split <;> norm_num)
  have hn (i : N) := abs_solves hp hc (hk i) (fun _ => le_rfl)
  constructor
  · intro i
    rw [liftScale,Pi.add_apply,Finset.sum_apply]
    by_cases hi : Silent M i
    · refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun j _ => abs_nonneg _)
      by_contra! h
      have hm := zero_row hp.1 hc (x := av x) (fun j => abs_nonneg _) (le_antisymm h (abs_nonneg _))
      rw [hx] at hm
      norm_num [mask,hi] at hm
    · refine add_pos_of_nonneg_of_pos (abs_nonneg _) ?_
      exact lt_of_lt_of_le (abs_pos.mpr (hv i hi))
        (Finset.single_le_sum (f := fun j => av (k j) i) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  · simp [liftScale,mulVec_add,mulVec_sum,hx,hn]

theorem build_scale (hp : M.PosSemidef) (hc : Contracts M) :
    ∃ h, (∀ i, 0 < h i) ∧ ∀ i, 0 ≤ (M *ᵥ h) i := by
  obtain ⟨x,hx⟩ := mask_solve hp
  obtain ⟨k,hk,hv⟩ := cover_null (M := M)
  obtain ⟨hs,he⟩ := from_solve hp hc hx hk hv
  refine ⟨_,hs,?_⟩
  rw [he]
  intro i
  unfold mask
  split <;> norm_num

variable [DecidableEq N]

omit [Fintype N] in
theorem cmp_sym (hm : M.IsHermitian) : (comparison M).IsHermitian := by
  ext i j
  have hs : M j i = M i j := by simpa using congrArg (fun A => A i j) hm.eq
  simp [comparison,hs,eq_comm]

theorem cmp_abs (M : Matrix N N ℝ) : Contracts (comparison M) := by
  intro x
  simp only [Q,mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp only [av]
    rw [← mul_assoc,mul_comm _ ((comparison M) i i),mul_assoc,← sq,sq_abs]
    exact le_of_eq (by ring)
  · simp only [av,comparison,of_apply,ite_eq_right he]
    have hn := mul_le_mul_of_nonpos_left (le_abs_self (x i * x j)) (neg_nonpos.mpr (abs_nonneg (M i j)))
    rw [abs_mul] at hn
    linarith only [hn]

theorem charge_row (M : Matrix N N ℝ) {h : N → ℝ} (hp : ∀ i, 0 < h i) (j : N) :
    ((comparison M) *ᵥ h) j = floorRow M h j * h j := by
  rw [floorRow,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases he : j = k
  · subst k
    simp [comparison,charge]
  · simp [comparison,charge,he,(hp j).ne']

end Construction

section Assembly
variable {T V : Type} {I : T → Type}
variable [Fintype T] [Fintype V] [∀ i, Fintype (I i)]
variable [DecidableEq T] [DecidableEq V] [∀ i, DecidableEq (I i)]
variable (K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ) (w : V → ℝ)

abbrev Nodes (I : T → Type) (V : Type) := (Σ i, I i) ⊕ V

def slot (I : T → Type) (V : Type) (i : T) : I i ⊕ V → Nodes I V :=
  Sum.elim (fun j => Sum.inl ⟨i,j⟩) Sum.inr

def pick (I : T → Type) [∀ i, DecidableEq (I i)] (V : Type) [DecidableEq V] (i : T) :
    Matrix (I i ⊕ V) (Nodes I V) ℝ :=
  Matrix.of fun j k => if slot I V i j = k then 1 else 0

def localize (x : Nodes I V → ℝ) (i : T) : I i ⊕ V → ℝ := x ∘ slot I V i

def demand (I : T → Type) (w : V → ℝ) : Nodes I V → ℝ := Sum.elim 0 w

def net :=
  (∑ i, (pick I V i)ᴴ * comparison (K i) * pick I V i) - diagonal (demand I w)

theorem pick_eq (x : Nodes I V → ℝ) (i : T) : pick I V i *ᵥ x = localize x i := by
  funext j
  simp [pick,mulVec,dotProduct,localize]

theorem net_sym (hs : ∀ i, (K i).IsHermitian) : (net K w).IsHermitian := by
  refine IsHermitian.sub ?_ (isHermitian_diagonal _)
  unfold IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (isHermitian_conjTranspose_mul_mul _ (cmp_sym (hs i))).eq

theorem net_mul (x : Nodes I V → ℝ) :
    net K w *ᵥ x =
      (∑ i, (pick I V i)ᴴ *ᵥ (comparison (K i) *ᵥ localize x i)) -
      diagonal (demand I w) *ᵥ x := by
  simp only [net,sub_mulVec,sum_mulVec,← mulVec_mulVec,pick_eq]

theorem net_energy (x : Nodes I V → ℝ) :
    Q (net K w) x = (∑ i, Q (comparison (K i)) (localize x i)) -
      ∑ j, w j * (x (Sum.inr j))^2 := by
  rw [Q,net_mul,dotProduct_sub,dotProduct_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [scatter,pick_eq,Q]
  · rw [dotProduct,Fintype.sum_sum_type]
    simp only [mulVec_diagonal,demand,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
      zero_mul,mul_zero,Finset.sum_const_zero,zero_add]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem net_abs : Contracts (net K w) := by
  intro x
  rw [net_energy,net_energy]
  apply sub_le_sub
  · exact Finset.sum_le_sum fun i _ => cmp_abs _ (localize x i)
  · simp [av]

theorem gather_inner (q : ∀ i, I i ⊕ V → ℝ) (i : T) (j : I i) :
    (∑ k, (pick I V k)ᴴ *ᵥ q k) (Sum.inl ⟨i,j⟩) = q i (Sum.inl j) := by
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [pick,mulVec,dotProduct,Fintype.sum_sum_type,slot]
  · intro k _ hk
    have hn (t : I k) : (⟨k,t⟩ : Σ k, I k) ≠ ⟨i,j⟩ :=
      fun h => hk (congrArg Sigma.fst h)
    simp [pick,mulVec,dotProduct,Fintype.sum_sum_type,slot,hn]
  · simp

theorem gather_outer (q : ∀ i, I i ⊕ V → ℝ) (j : V) :
    (∑ k, (pick I V k)ᴴ *ᵥ q k) (Sum.inr j) = ∑ i, q i (Sum.inr j) := by
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pick,mulVec,dotProduct,Fintype.sum_sum_type,slot]

theorem common_rows (hs : ∀ i, (K i).IsHermitian) {x : Nodes I V → ℝ}
    (hx : ∀ j, 0 < x j) (hm : ∀ j, 0 ≤ (net K w *ᵥ x) j) : Rows K w (localize x) := by
  have hp (i : T) (j : I i ⊕ V) : 0 < localize x i j := hx _
  rw [net_mul] at hm
  refine ⟨hs,hp,?_,?_⟩
  · intro i j
    have ha := hm (Sum.inl ⟨i,j⟩)
    rw [Pi.sub_apply,gather_inner,mulVec_diagonal,charge_row _ (hp i)] at ha
    simp only [demand,Sum.elim_inl,Pi.zero_apply,zero_mul,sub_zero] at ha
    exact nonneg_of_mul_nonneg_left ha (hp i _)
  · intro j
    have hb := hm (Sum.inr j)
    rw [Pi.sub_apply,gather_outer,mulVec_diagonal,sub_nonneg] at hb
    simp only [charge_row _ (hp _)] at hb
    apply (mul_le_mul_iff_left₀ (hx (Sum.inr j))).mp
    rw [Finset.sum_mul]
    exact hb

theorem rows_psd {h : ∀ i, I i ⊕ V → ℝ} (hh : Rows K w h) :
    (net K w).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨net_sym K w hh.1,?_⟩
  intro x
  rw [star_trivial]
  change 0 ≤ Q (net K w) x
  rw [net_energy,sub_nonneg]
  have hc : Rows (fun i => comparison (K i)) w h := by
    refine ⟨fun i => cmp_sym (hh.1 i),hh.2.1,?_,?_⟩
    · simpa only [same_rows] using hh.2.2.1
    · simpa only [same_rows] using hh.2.2.2
  let u := fun i (j : I i) => x (Sum.inl ⟨i,j⟩)
  let z := fun j => x (Sum.inr j)
  have hloc (i : T) : localize x i = Sum.elim (u i) z := by
    funext j
    cases j <;> rfl
  simp_rw [hloc]
  exact glue_rows hc u z

theorem feasible (hs : ∀ i, (K i).IsHermitian) :
    (∃ h, Rows K w h) ↔ (net K w).PosSemidef := by
  constructor
  · rintro ⟨h,hh⟩
    exact rows_psd K w hh
  · intro hp
    obtain ⟨x,hx,hm⟩ := build_scale hp (net_abs K w)
    exact ⟨_,common_rows K w hs hx hm⟩

theorem synchronize {h : ∀ i, I i ⊕ V → ℝ} (hh : Rows K w h) :
    ∃ x : Nodes I V → ℝ, Rows K w (localize x) := by
  obtain ⟨x,hx,hm⟩ := build_scale (rows_psd K w hh) (net_abs K w)
  exact ⟨x,common_rows K w hh.1 hx hm⟩

def ZBlocks (K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ) :=
  ∀ i j k, j ≠ k → K i j k ≤ 0

theorem sign_exact (hs : ∀ i, (K i).IsHermitian) (hz : ZBlocks K) :
    (∃ h, Rows K w h) ↔ ∀ (u : ∀ i, I i → ℝ) (z : V → ℝ),
       (∑ j, w j * (z j)^2) ≤ ∑ i, Q (K i) (Sum.elim (u i) z) := by
  constructor
  · rintro ⟨h,hh⟩
    exact glue_rows hh
  · intro h
    apply (feasible K w hs).mpr
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨net_sym K w hs,?_⟩
    intro x
    rw [star_trivial]
    change 0 ≤ Q (net K w) x
    have hcmp (i : T) : comparison (K i) = K i := by
      ext j k
      by_cases he : j = k
      · simp [comparison,he]
      · simp [comparison,he,abs_of_nonpos (hz i j k he)]
    let u := fun i (j : I i) => x (Sum.inl ⟨i,j⟩)
    let z := fun j => x (Sum.inr j)
    have hc (i : T) : localize x i = Sum.elim (u i) z := by
      funext j
      cases j <;> rfl
    rw [net_energy,sub_nonneg]
    simp_rw [hcmp,hc]
    exact h u z

variable {J : T → Type} [∀ i, Fintype (J i)]
variable (P : ∀ i, Piece (I i) (J i) V)

omit [Fintype T] [DecidableEq T] [DecidableEq V] [∀ i, DecidableEq (I i)] [Fintype V]
  [∀ i, Fintype (I i)] in
theorem tilt_sym (hk : Stable P) (r : ℝ) (i : T) : (tilt P r i).IsHermitian := by
  obtain ⟨ha,_,_,hd⟩ := isHermitian_fromBlocks_iff.mp (hk i).1
  unfold tilt
  apply IsHermitian.fromBlocks
  · unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,ha.eq]
  · rw [conjTranspose_smul,star_trivial]
  · exact isHermitian_conjTranspose_mul_mul _ hd

theorem sharp_rows (ha : Interior P) (hk : Stable P) (hf : Fixed P)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (he : Full P u x) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hz : ZBlocks (tilt P r)) :
    Budget P u x r s ↔ (net (tilt P r) (fun _ => s)).PosSemidef := by
  rw [sharp_budget P ha hk hf he hr hs,← sparse_iff P ha hr,
    ← feasible _ _ (tilt_sym P hk r),sign_exact _ _ (tilt_sym P hk r) hz]
  simp only [Sparse,dotProduct,Finset.mul_sum,← sq]

theorem with_shared (ha : Interior P) {r s : ℝ} (hr : 0 < r)
    {W : Type} [Fintype W] (L : Matrix W V ℝ) (C : T → Matrix W W ℝ)
    (hs : ∀ i, (stripped P r L C i).IsHermitian)
    (hp : (net (stripped P r L C) w).PosSemidef)
    (hc : ∀ z, s * (z ⬝ᵥ z) ≤ (∑ j, w j * (z j)^2) + Q (∑ i, C i) (L *ᵥ z)) :
    Test P r s := by
  obtain ⟨h,hh⟩ := (feasible _ _ hs).mpr hp
  exact coarse_test P ha hr hh hc

end Assembly

def shareK (k : ℝ) (i : Fin 4) := k • share i

def family (k : ℝ) (i : Fin 4) :=
  {bar4 i with D := (2:ℝ) • diagonal (inc4 i) + bendᴴ * shareK k i * bend}

def inferK (P : Fin 4 → Piece (Fin 1) (Fin 3) (Fin 3)) := ∑ i, (P i).D 0 2

theorem infer_exact (k : ℝ) : inferK (family k) = k := by
  norm_num [inferK,family,Fin.sum_univ_succ,diagonal_apply,bend,shareK,share,
    Matrix.mul_apply,one_apply,Function.swap]

theorem normalized_stencil (l : Fin 3 → ℝ) (h0 : l 0 = 1)
    (hc : l 0+l 1+l 2 = 0) (hl : l 1+2*l 2 = 0) : l = ![1,-2,1] := by
  funext i
  fin_cases i <;> norm_num <;> linarith

theorem share_total (k : ℝ) : ∑ i, shareK k i = k • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  simp [shareK,share]

def band (r : ℝ) (i : Fin 4) :=
  let H := Matrix.of fun (_ : Fin 1) j => (-2*(1+r)) * inc4 i j
  fromBlocks ((4*(1+r)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) H Hᴴ
    ((2:ℝ) • diagonal (inc4 i))

theorem strip_family (r k : ℝ) (i : Fin 4) :
    stripped (family k) r bend (shareK k) i = band r i := by
  ext j l
  cases j <;> cases l <;>
    simp [stripped,tilt,family,bar4,band,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂] <;> ring

theorem band_sym (r : ℝ) (i : Fin 4) : (band r i).IsHermitian := by
  unfold band
  apply IsHermitian.fromBlocks
  · simp [IsHermitian]
  · rfl
  · simp [IsHermitian]

def mu (t : ℝ) (i : Fin 4) : Fin 1 → ℝ :=
  fun _ => ![1/2,(1+t)/2,(1+t)/2,1/2] i

def weights (t : ℝ) (i : Fin 4) := Sum.elim (mu t i) ![1,t,1]

def lower (r t : ℝ) : Fin 3 → ℝ :=
  ![2*(1-r)-(1+r)*t,2*(1-r)-2*(1+r)/t,2*(1-r)-(1+r)*t]

set_option maxHeartbeats 1800000 in
theorem family_rows (k : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Rows (stripped (family k) r bend (shareK k)) (lower r t) (weights t) := by
  have hg : 0 < 1+r := by positivity
  unfold Rows
  simp only [strip_family]
  refine ⟨band_sym r,?_,?_,?_⟩
  · intro i j
    cases j with
    | inl j => fin_cases i <;> norm_num [weights,mu] <;> positivity
    | inr j => fin_cases j <;> norm_num [weights]; positivity
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [floorRow,charge,weights,mu,band,inc4,Fintype.sum_sum_type,
        Fin.sum_univ_succ,abs_mul,abs_of_pos hg] <;> field_simp <;> linarith
  · intro j
    fin_cases j <;>
      norm_num [floorRow,charge,weights,mu,band,inc4,Fintype.sum_sum_type,
        Fin.sum_univ_succ,abs_mul,abs_of_pos hg,diagonal_apply,lower] <;>
      field_simp <;> linarith

def ratio (r k : ℝ) :=
  (Real.sqrt (k^2 + 2*(1+r+2*k)^2) - k) / (1+r+2*k)

def cutoff (r k : ℝ) :=
  2*(1-r) + 3*k - Real.sqrt (k^2 + 2*(1+r+2*k)^2)

def balanced (r k t : ℝ) := (1+r+2*k)*(t^2-2)+2*k*t = 0

theorem ratio_spec {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) :
    1 < ratio r k ∧ balanced r k (ratio r k) ∧
    cutoff r k = 2*(1-r) + 2*k - (1+r+2*k)*ratio r k := by
  have hg : 0 < 1+r+2*k := by positivity
  have hp := Real.sq_sqrt (show 0 ≤ k^2+2*(1+r+2*k)^2 by positivity)
  unfold ratio balanced cutoff
  refine ⟨?_,?_,?_⟩
  · apply (lt_div_iff₀ hg).mpr
    apply lt_sub_iff_add_lt.mpr
    apply (Real.lt_sqrt (by positivity)).mpr
    linarith only [mul_pos hg (show 0 < 1+r by positivity)]
  · field_simp
    linarith only [hp]
  · field_simp
    ring

theorem ratio_unique {r k t : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (ht : 0 < t)
    (he : balanced r k t) : t = ratio r k := by
  obtain ⟨h,hs,_⟩ := ratio_spec hr hk
  unfold balanced at he hs
  have hp : 0 < (1+r+2*k)*(t+ratio r k)+2*k := by
    have : 0 < ratio r k := by linarith
    positivity
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left hp.ne'
  linarith only [he,hs]

theorem restored_square {r k t : ℝ} (ht : 0 < t) (he : balanced r k t) (a b c : ℝ) :
    (2*(1-r)-(1+r)*t)*(a^2+c^2) + (2*(1-r)-2*(1+r)/t)*b^2 + k*(a-2*b+c)^2 -
    (2*(1-r)+2*k-(1+r+2*k)*t)*(a^2+b^2+c^2) =
      k*((t-1)*(a-c)^2 + (t*(a+c)-2*b)^2/t) := by
  unfold balanced at he
  field_simp
  linarith only [congrArg (fun d => d*b^2) he]

theorem family_lower {r k s : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hs : s ≤ cutoff r k) :
    Test (family k) r s := by
  obtain ⟨h1,he,hc⟩ := ratio_spec hr hk
  have ht : 0 < ratio r k := by linarith
  refine coarse_test (family k) bar_interior hr (family_rows k hr ht) ?_
  intro z
  rw [share_total,Q,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  norm_num [bend,mulVec,dotProduct,lower,Fin.sum_univ_succ]
  have hp := mul_nonneg hk (add_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg (z 0-z 2)))
    (div_nonneg (sq_nonneg (ratio r k*(z 0+z 2)-2*z 1)) ht.le))
  rw [hc] at hs
  have hm := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (z 0)^2+(z 1)^2+(z 2)^2 by positivity)
  linarith only [hm,hp,restored_square ht he (z 0) (z 1) (z 2)]

set_option maxHeartbeats 1800000 in
theorem witness_energy {r k t : ℝ} (he : balanced r k t) :
    (∑ i, Q (tilt (family k) r i) (weights t i)) =
    (2*(1-r)+2*k-(1+r+2*k)*t)*(1+t^2+1) := by
  have hp (i : Fin 4) : tilt (family k) r i =
      band r i + fromBlocks 0 0 0 (bendᴴ * shareK k i * bend) :=
    sub_eq_iff_eq_add.mp (strip_family r k i)
  simp only [hp]
  norm_num [weights,mu,Q,dotProduct,mulVec,band,inc4,Fintype.sum_sum_type,
    Fin.sum_univ_succ,diagonal_apply,one_apply,shareK,share,bend,Matrix.mul_apply,Function.swap]
  unfold balanced at he
  linarith only [congrArg (fun d => d*t) he]

theorem family_test {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (s : ℝ) :
    Test (family k) r s ↔ s ≤ cutoff r k := by
  refine ⟨fun h => ?_,family_lower hr hk⟩
  obtain ⟨_,he,hc⟩ := ratio_spec hr hk
  let t := ratio r k
  have hw := (sparse_iff (family k) bar_interior hr s).mpr h (mu t) ![1,t,1]
  change s * ((![1,t,1] : Fin 3 → ℝ) ⬝ᵥ ![1,t,1]) ≤
    ∑ i, Q (tilt (family k) r i) (weights t i) at hw
  rw [witness_energy he] at hw
  norm_num [dotProduct,Fin.sum_univ_succ] at hw
  rw [hc]
  apply (mul_le_mul_iff_left₀ (show 0 < 1+t^2+1 by positivity)).mp
  unfold t at *
  linarith only [hw]

theorem family_pd {k : ℝ} (hk : 0 ≤ k) : (assembled (family k)).PosDef := by
  have hu : 1/4 ≤ cutoff (1/16) k := by
    unfold cutoff
    rw [le_sub_comm,Real.sqrt_le_iff]
    constructor <;> linarith only [hk]
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold assembled IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = 0 <;> simp [block,DDM.Schur.S,family,bar4,shareK,share,hi,Matrix.mul_assoc]
  · intro z hz
    have hn : 0 < z ⬝ᵥ z := by simpa using dotProduct_self_star_pos_iff.mpr hz
    have he : 0 ≤ cost (family k) (couplingLoad (family k) z) :=
      Finset.sum_nonneg fun i _ => nonneg (bar_interior i).inv.posSemidef _
    rw [star_trivial]
    exact lt_of_lt_of_le (by positivity) (family_lower (by norm_num) hk hu z)

set_option maxHeartbeats 800000 in
theorem automatic_bound {r k s : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hs : 0 < s) :
    Budget (family k) 0 0 r s ↔ s ≤ cutoff r (inferK (family k)) := by
  have he : Full (family k) 0 0 := by
    constructor
    · funext i
      simp [bulk,family,bar4]
    · simp [reaction,family,bar4]
  rw [infer_exact,← family_test hr hk]
  exact ⟨test_of_budget (family k) bar_interior (family_pd hk) he hr hs,
    budget_of_test (family k) bar_interior he hr hs⟩

def matchR (s : ℝ) := s/(4-s)
def gap (k s : ℝ) := s - cutoff (matchR s) k

def Uniform (k s : ℝ) :=
  ∀ v y, s * fieldEnergy (family k) v y ≤
    (∑ i, bulk (family k) v y i ⬝ᵥ bulk (family k) v y i) +
    reaction (family k) v y ⬝ᵥ reaction (family k) v y

theorem quarter (k : ℝ) (v : Fin 4 → Fin 1 → ℝ) (y : Fin 3 → ℝ) :
    bulkCost (family k) v y = (1/4) *
      ∑ i, bulk (family k) v y i ⬝ᵥ bulk (family k) v y i := by
  rw [bulkCost,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let p := bulk (family k) v y i
  have hm : (family k i).A⁻¹ *ᵥ p = (1/4:ℝ) • p := by
    have ha : (family k i).A.PosDef := bar_interior i
    apply ha.mulVec_injective
    rw [mulVec_mulVec,(family k i).A.mul_nonsing_inv
      ((family k i).A.isUnit_iff_isUnit_det.mp ha.isUnit),one_mulVec]
    simp only [family,bar4,smul_mulVec,one_mulVec,smul_smul]
    norm_num
  rw [Q,hm,dotProduct_smul,smul_eq_mul]

theorem uniform_iff {k s : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hu : s ≤ 2) :
    Uniform k s ↔ gap k s ≤ 0 := by
  have h4 : 0 < 4-s := by linarith
  have hr : 0 < matchR s := div_pos hs h4
  have he : (1+(matchR s)⁻¹)*(1/4) = s⁻¹ := by unfold matchR; field_simp; ring
  rw [gap,sub_nonpos,← infer_exact k,← automatic_bound hr hk hs,infer_exact]
  unfold Budget Uniform
  refine forall_congr' fun v => forall_congr' fun y => ?_
  rw [sub_zero,sub_zero,quarter,← mul_assoc,he,← mul_add,le_inv_mul_iff₀ hs]

theorem gap_mono {k : ℝ} (hk : 0 ≤ k) : StrictMonoOn (gap k) (Set.Icc 0 2) := by
  intro a ha b hb hab
  have ha4 : 0 < 4-a := by linarith [ha.2]
  have hb4 : 0 < 4-b := by linarith [hb.2]
  have hr : matchR a < matchR b := by
    unfold matchR
    rw [div_lt_div_iff₀ ha4 hb4]
    linarith
  have h0 := div_nonneg ha.1 ha4.le
  change 0 ≤ matchR a at h0
  have hd : (1+matchR a+2*k)^2 ≤ (1+matchR b+2*k)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hw := Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left hd
    (by norm_num : (0:ℝ) ≤ 2)) (k^2))
  unfold gap cutoff
  linarith only [hw,hr,hab]

theorem gap_cont (k : ℝ) : ContinuousOn (gap k) (Set.Icc 0 2) := by
  have hm : ContinuousOn matchR (Set.Icc 0 2) := by
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) (by
      intro x h
      change 4-x ≠ 0
      linarith [h.2])
  unfold gap cutoff
  exact continuousOn_id.sub (((continuousOn_const.mul (continuousOn_const.sub hm)).add
    continuousOn_const).sub (continuousOn_const.add (continuousOn_const.mul
      (((continuousOn_const.add hm).add continuousOn_const).pow 2))).sqrt)

def headroom (k s : ℝ) := 2*(1-matchR s)+3*k-s

theorem rational_test (k s : ℝ) :
    gap k s ≤ 0 ↔ 0 ≤ headroom k s ∧
      k^2+2*(1+matchR s+2*k)^2 ≤ (headroom k s)^2 := by
  rw [gap,sub_nonpos,cutoff,le_sub_comm,Real.sqrt_le_iff]
  rfl

theorem endpoints {k : ℝ} (hk : 0 ≤ k) : gap k 0 < 0 ∧ 0 < gap k 2 := by
  unfold gap cutoff matchR
  norm_num
  constructor
  · have hn := Real.sqrt_nonneg (k^2+2*(1+2*k)^2)
    have he := Real.sq_sqrt (show (0:ℝ) ≤ k^2+2*(1+2*k)^2 by positivity)
    have h : Real.sqrt (k^2+2*(1+2*k)^2) < 2+3*k := by
      by_contra! hm
      have hw := pow_le_pow_left₀ (by positivity) hm 2
      linarith
    linarith
  · have hn := Real.sqrt_nonneg (k^2+2*(2+2*k)^2)
    have he := Real.sq_sqrt (show (0:ℝ) ≤ k^2+2*(2+2*k)^2 by positivity)
    have h : 3*k < Real.sqrt (k^2+2*(2+2*k)^2) := by
      by_contra! hm
      have hw := pow_le_pow_left₀ hn hm 2
      linarith
    linarith

theorem unique_root {k : ℝ} (hk : 0 ≤ k) :
    ∃! s : ℝ, s ∈ Set.Ioo 0 2 ∧ gap k s = 0 := by
  obtain ⟨h0,h2⟩ := endpoints hk
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2)
    (gap_cont k) (show (0:ℝ) ∈ Set.Icc (gap k 0) (gap k 2) from ⟨h0.le,h2.le⟩)
  refine ⟨s,⟨⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,he⟩,?_⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rintro y ⟨hy,hg⟩
    exact (gap_mono hk).injOn (Set.Ioo_subset_Icc_self hy) hs (hg.trans he.symm)

theorem optimal {k t : ℝ} (hk : 0 ≤ k) (ht : t ∈ Set.Ioo (0:ℝ) 2) (he : gap k t = 0)
    {s : ℝ} (hs : 0 < s) : Uniform k s ↔ s ≤ t := by
  have hti := Set.Ioo_subset_Icc_self ht
  by_cases hb : s ≤ 2
  · rw [uniform_iff hk hs hb]
    have hg := (gap_mono hk).le_iff_le (show s ∈ Set.Icc (0:ℝ) 2 from ⟨hs.le,hb⟩) hti
    rwa [he] at hg
  · rw [iff_false_intro (show ¬ s ≤ t by linarith [ht.2]),iff_false]
    intro hu
    have h₂ : Uniform k 2 := by
      intro v y
      by_cases hn : 0 ≤ fieldEnergy (family k) v y
      · exact le_trans (mul_le_mul_of_nonneg_right (le_of_not_ge hb) hn) (hu v y)
      · apply le_trans (b := 0) (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hn))
        exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact (endpoints hk).2.not_ge ((uniform_iff hk (by norm_num : (0:ℝ) < 2) le_rfl).mp h₂)

theorem unit_bracket :
    Uniform 1 (33369072750/100000000000) ∧ ¬ Uniform 1 (33369072751/100000000000) := by
  constructor
  · rw [uniform_iff (by norm_num) (by norm_num) (by norm_num),rational_test]
    norm_num [headroom,matchR]
  · rw [uniform_iff (by norm_num) (by norm_num) (by norm_num),rational_test]
    norm_num [headroom,matchR]

theorem old_endpoint : cutoff (1/16) 1 = limit4 := by
  unfold cutoff limit4
  have he : Real.sqrt ((1:ℝ)^2+2*(1+1/16+2*1)^2) = Real.sqrt 5058 / 16 := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 5058 / 16 by positivity),div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5058)]
    norm_num
  rw [he]
  ring

def acceptsQ (k s : ℚ) : Bool :=
  let r := s/(4-s)
  let h := 2*(1-r)+3*k-s
  decide (0 ≤ h ∧ k^2+2*(1+r+2*k)^2 ≤ h^2)

def bisect (k : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,2)
  | n+1 =>
    let p := bisect k n
    let m := (p.1+p.2)/2
    if acceptsQ k m then (m,p.2) else (p.1,m)

theorem acceptsQ_iff (k s : ℚ) : acceptsQ k s = true ↔ gap k s ≤ 0 := by
  simp only [acceptsQ,decide_eq_true_eq,rational_test,headroom,matchR]
  norm_cast

def Encloses (k : ℚ) (n : ℕ) (p : ℚ × ℚ) :=
  0 ≤ (p.1:ℝ) ∧ (p.2:ℝ) ≤ 2 ∧ gap k p.1 ≤ 0 ∧ 0 < gap k p.2 ∧
    (p.2:ℝ)-p.1 = 2/(2:ℝ)^n

theorem bracket {k : ℚ} (hk : 0 ≤ k) (n : ℕ) : Encloses k n (bisect k n) := by
  have hp : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  induction n with
  | zero =>
    obtain ⟨h0,h2⟩ := endpoints hp
    simpa [bisect,Encloses] using And.intro h0.le h2
  | succ n ih =>
    obtain ⟨ha,hb,hl,hu,hw⟩ := ih
    let p := bisect k n
    let m := (p.1+p.2)/2
    have hm : (m:ℝ) = ((p.1:ℝ)+p.2)/2 := by norm_cast
    have hw' : (p.2:ℝ)-p.1 = 2/2^n := hw
    have hv : (0:ℝ) < 2/2^n := by positivity
    have hstep : 2/(2:ℝ)^(n+1) = (2/2^n)/2 := by rw [pow_succ]; ring
    change 0 ≤ (p.1:ℝ) at ha
    change (p.2:ℝ) ≤ 2 at hb
    change Encloses k (n+1) (if acceptsQ k m then (m,p.2) else (p.1,m))
    split
    · rename_i h
      exact ⟨by dsimp; linarith only [ha,hm,hw',hv],hb,(acceptsQ_iff k m).mp h,hu,
        by dsimp; linarith only [hm,hw',hstep]⟩
    · rename_i h
      have hn := lt_of_not_ge (mt (acceptsQ_iff k m).mpr h)
      exact ⟨ha,by dsimp; linarith only [hb,hm,hw',hv],hl,hn,
        by dsimp; linarith only [hm,hw',hstep]⟩

theorem certified {k : ℚ} (hk : 0 ≤ k) (n : ℕ) :
    let p := bisect k n
    ((0 < (p.1:ℝ)) → Uniform k p.1) ∧ ¬ Uniform k p.2 ∧
      ∃ t : ℝ, gap k t = 0 ∧ (p.1:ℝ) ≤ t ∧ t < p.2 ∧
        ∀ s : ℝ, 0 < s → (Uniform k s ↔ s ≤ t) := by
  have hp : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨ha,hb,hl,hu,hw⟩ := bracket hk n
  obtain ⟨t,⟨ht,he⟩,_⟩ := unique_root hp
  have hv : (0:ℝ) < 2/2^n := by positivity
  have h₁ : (↑(bisect k n).1:ℝ) ∈ Set.Icc (0:ℝ) 2 := ⟨ha,by linarith⟩
  have h₂ : (↑(bisect k n).2:ℝ) ∈ Set.Icc (0:ℝ) 2 := ⟨by linarith,hb⟩
  have hₜ := Set.Ioo_subset_Icc_self ht
  have hlo := ((gap_mono hp).le_iff_le h₁ hₜ).mp (hl.trans_eq he.symm)
  have hhi := ((gap_mono hp).lt_iff_lt hₜ h₂).mp (he.trans_lt hu)
  exact ⟨fun h => (optimal hp ht he h).mpr hlo,
    fun h => hhi.not_ge ((optimal hp ht he (ht.1.trans hhi)).mp h),
    t,he,hlo,hhi,fun _ => optimal hp ht he⟩

end DDM.Scaling
```

</details>

### Replay script

<details>
<summary>Build, replay, audit and execute · check_schur.py</summary>

```python
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path.cwd()
main = (root/"docs/Proofs.md").read_text(encoding="utf8")
chapter = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-scale-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",chapter,re.S|re.M)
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
audit("Scaling","DDM.Scaling",chapter.split("## Proof dependencies\n",1)[1],
      "26f332030eea363eff54bb1d43124d7216637192b4e6e7c0a34b5271ad0968f6",(51,80,117,594),
      "3e717a907629abc416105b579275cb23d1dacaf314ca2a43e4494ec1128720bb")
Path("Run.lean").write_text("import Scaling\n#eval DDM.Scaling.bisect 1 48\n",encoding="utf8")
answer = subprocess.check_output(["lean","Run.lean"],text=True)
print(answer)
assert re.sub(r"\s","",answer)=="(11740698719131/35184372088832,46962794876525/140737488355328)"
```

</details>

### Exact numerical checks

<details>
<summary>Independent SymPy assembly, feasibility, witnesses and heterogeneous chains</summary>

```python
# Python 3, SymPy 1.14.0. Inputs to the row solver are exact rationals.
from sympy import Matrix, Rational as R, diag, eye, zeros, ones, sqrt, simplify, symbols

def negative(M):
    """A negative direction or None, using symmetric elimination."""
    if not M.rows:
        return None
    a, v, B = M[0,0], M[1:,0], M[1:,1:]
    if a < 0:
        return eye(M.rows)[:,0]
    if a == 0 and not v.is_zero_matrix:
        j = next(i for i,t in enumerate(v) if t)
        x = eye(M.rows)[:,j+1]
        x[0] = -(B[j,j]+1)/(2*v[j])
        return x
    y = negative(B-v*v.T/a if a else B)
    if y is None:
        return None
    return Matrix([-v.dot(y)/a if a else 0]).col_join(y)

def cmp(M):
    return Matrix(M.rows,M.cols,lambda i,j: M[i,j] if i==j else -abs(M[i,j]))

def scales(blocks, w):
    """Each block orders private indices first, then all common trace indices."""
    m = len(w)
    assert all(K.is_symmetric() and K.rows >= m for K in blocks)
    assert all(t.is_Rational for t in list(w)+[x for K in blocks for x in K])
    n = sum(K.rows-m for K in blocks)
    D = diag(*([0]*n+list(-w)))
    pieces, offset = [], 0
    for K in blocks:
        p = K.rows-m
        E = eye(n+m)[offset:offset+p,:].col_join(eye(n+m)[n:,:])
        pieces.append((cmp(K),E))
        D += E.T*cmp(K)*E
        offset += p
    bad = negative(D)
    if bad is not None:
        assert bad.dot(D*bad) < 0
        return "impossible", bad, bad.dot(D*bad)
    cover = sum((z.applyfunc(abs) for z in D.nullspace()),zeros(n+m,1))
    b = Matrix([int(v==0) for v in cover])
    x, params = D.gauss_jordan_solve(b)
    h = x.subs({p:0 for p in params}).applyfunc(abs)+cover
    assert min(h)>0 and D*h==b
    sums = zeros(m,1)
    for K,E in pieces:
        hi = E*h
        rows = Matrix([a/b for a,b in zip(K*hi,hi)])
        assert all(t>=0 for t in rows[:K.rows-m])
        sums += rows[K.rows-m:,:]
    assert all(t>=0 for t in sums-w)
    return "feasible", h, sums

# A singular disconnected comparison matrix, including a zero row.
U = diag(Matrix([[1,-1],[-1,1]]),2,0)
flag,h,_ = scales([U],zeros(4,1))
assert flag=="feasible" and U*h == Matrix([0,0,1,0])
# Opposite signs can cancel in assembly. Comparison must come first.
Z = Matrix([[1,1],[1,1]])
assert Z+cmp(Z) == 2*eye(2)
assert scales([Z,cmp(Z)],ones(2,1))[0]=="impossible"
assert scales([Z+cmp(Z)],ones(2,1))[0]=="feasible"

def assemble(k):
    # Physical order 0,u1,a,u2,b,u3,c,u4,0, with end nodes clamped.
    E = eye(9)[:8,1:8]-eye(9)[1:,1:8]
    L = Matrix([[0,1,0,-2,0,1,0]])
    A = 2*E.T*E + k*L.T*L
    order = [0,2,4,6,1,3,5]
    return A.extract(order,order)

def diagnose(H):
    k = H[4,6]
    if k < 0 or H != assemble(k):
        raise ValueError("not the calibrated chain")
    return k

def passed(k,s):
    assert 0 <= s <= 2
    r = s/(4-s)
    b = 2*(1-r)+3*k-s
    return b >= 0 and k*k+2*(1+r+2*k)**2 <= b*b

def bracket(k, steps=48):
    a,b=R(0),R(2)
    for _ in range(steps):
        mid=(a+b)/2
        if passed(k,mid):
            a=mid
        else:
            b=mid
    assert passed(k,a) and not passed(k,b)
    return a,b

for K in map(R,[0,R(1,2),1,2,10]):
    H=assemble(K)
    k=diagnose(H)
    lo,hi=bracket(k)
    assert negative(H-lo*eye(7)) is None
    x=negative(H-hi*eye(7))
    assert x is not None and x.dot(H*x)<hi*x.dot(x)
    # Turn the failing Rayleigh test into an actual failing trial.
    y=H.inv()*x
    assert hi*y.dot(H*y)>x.dot(x)
    print(k,lo,hi,float(1/lo))
    if k==1:
        assert R(33369072750,10**11) < lo < hi < R(33369072751,10**11)
        r=R(1,16)
        L=Matrix([[1,-2,1]])
        blocks=[]
        for i in range(4):
            B = H[i:i+1,4:]
            F = -diag(*B)
            M = Matrix([[4*(1+r)]]).row_join((1+r)*B)
            blocks.append(M.col_join(((1+r)*B.T).row_join(F)))
        plain=blocks.copy()
        plain[0] += diag(0,L.T*L)
        w=Matrix([R(87,128),-R(1,72),R(87,128)])
        assert scales(plain,zeros(3,1))[0]=="impossible"
        tag,h,floors=scales(blocks,w)
        assert tag=="feasible" and floors==w
        assert negative(diag(*w)+L.T*L-R(43,100)*eye(3)) is None
        print("common weights",list(8*h/h[4]))
perturbed = assemble(1)
perturbed[0,0] += 1
try:
    diagnose(perturbed)
except ValueError:
    print("mismatch detected")
else:
    raise AssertionError("unrecognized stiffness accepted")

# A separate heterogeneous family. No use of the four-piece formula here.
def chain(stiffness,r):
    n=len(stiffness)//2
    assert len(stiffness)==2*n and min(stiffness)>0
    m=n-1
    T=[zeros(1,m)] + [eye(m)[i,:] for i in range(m)] + [zeros(1,m)]
    blocks=[]
    for i in range(n):
        a,b=stiffness[2*i:2*i+2]
        v=a*T[i]+b*T[i+1]
        Z=Matrix([[(1+r)*(a+b)]]).row_join(-(1+r)*v)
        blocks.append(Z.col_join((-(1+r)*v.T).row_join(diag(*v))))
    # Independent element assembly in physical node order.
    E=eye(2*n+1)[:2*n,1:2*n]-eye(2*n+1)[1:,1:2*n]
    full=E.T*diag(*stiffness)*E
    order=list(range(0,2*n-1,2))+list(range(1,2*n-1,2))
    H=full.extract(order,order)
    A,B,F=H[:n,:n],H[:n,n:],H[n:,n:]
    M=F-(1+r)*B.T*A.inv()*B
    lo,hi=R(0),R(1)+max(M.diagonal())
    assert negative(M) is None and negative(M-hi*eye(m)) is not None
    for _ in range(36):
        mid=(lo+hi)/2
        if negative(M-mid*eye(m)) is None:
            lo=mid
        else:
            hi=mid
    status,weights,floors=scales(blocks,lo*ones(m,1))
    assert status=="feasible" and min(floors)>=lo
    status,x,loss=scales(blocks,hi*ones(m,1))
    assert status=="impossible" and loss<0
    z=x[n:,:]
    assert z.dot((M-hi*eye(m))*z)<=loss
    # Test actual residuals on the same physical problem.
    p=-r*B*z
    q=hi*z
    b=p.col_join(q)
    assert b.dot(H.inv()*b) > (1+1/r)*p.dot(A.inv()*p)+q.dot(q)/hi
    print(n, "pieces", f"{float(lo):.11f}",f"{float(hi):.11f}",status)

for n in [3,5,8,12]:
    chain([2+(7*j+3)%13 for j in range(2*n)],R(1,8*n*n))
```

</details>
