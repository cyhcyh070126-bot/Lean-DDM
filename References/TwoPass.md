# Single and paired updates in restricted additive Schwarz iteration

[Gander, Loisel and Szyld (2012)](https://epubs.siam.org/doi/10.1137/100796194) · [Published PDF, Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9)

The [definition on printed page 656](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=5) uses the spectral radius of the iteration matrix. In Theorem 3.2 the proof studies the powers of $T^2$. The distinction affects any rate reported per parallel restricted additive Schwarz (RAS) update. We check both readings of (3.16) below.

## Reduction to two interface maps

Let $E,F$ be the two spaces of retained unknowns, $U,V$ the two interface spaces. Work over the complex numbers, or complexify the finite real matrices. With the notation of [equations (3.4)–(3.8)](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=7), write

```math
\begin{aligned}
A&=\widetilde B_3^{(1)},\\[7pt]
C&=(I+D_1 B_{33})^{-1}[D_1,\,-A_{34}],\\[0.7em] B&=\widetilde B_1^{(2)},\\[7pt]
D&=(I+D_2 B_{11})^{-1}[-A_{21},\,D_2].
\end{aligned}
```

Here $A:U\to E$, $B:V\to F$, $C:F\to U$ and $D:E\to V$. Our $A$ denotes a lift. The global linear system will be denoted by $H$. The interface factors in (3.16) are exactly $CB$ and $DA$ in this notation. For any four such maps, let

```math
\begin{aligned} T(x,y)&=(ACy,BDx),\\[7pt] P&=\lVert CB\rVert\lVert DA\rVert . \end{aligned}
```

Take a nonzero eigenvalue $\lambda$ and an eigenvector $(x,y)$. Set $u=Cy$ and $v=Dx$. Then $\lambda u=CBv$ and $\lambda v=DAu$. Neither interface vector vanishes, since otherwise both retained components vanish. Multiply the two norm inequalities and cancel their positive norms. This gives

```math
|\lambda|^2\le P,\qquad
\rho(T)\le\sqrt{P}.
```

The zero eigenvalue satisfies the same bound. In finite dimensions $\rho(T^2)=\rho(T)^2$ by spectral mapping. Thus $P$ controls a pair of parallel steps. Either bound gives the same sufficient convergence test $P<1$. The rate per parallel step matters for predicting the iteration count.

## Count the solves before comparing rates

[Gander (2006), printed p. 702, (2.7)–(2.8)](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=5) defines the [classical Schwarz factor](https://epubs.siam.org/doi/10.1137/S0036142903425409) over two iterations. At frequency $k$ the factor $\exp(-2L\sqrt{k^2+\eta})$ uses two parallel exchanges across overlap $L$. The same count appears in a different problem where we can derive the trace map without Fourier analysis.

For the one-dimensional Poisson equation use $L$ for **total length**, with subdomains $[0,a]$ and $[b,L]$, where $0<b<a<L$. Take a continuous load and prescribed exterior values. Subtracting the global solution cancels the load, so the local errors are affine. Order the two incoming errors by their locations $(a,b)$. Evaluating the left error at $b$ and the right error at $a$ gives

```math
\begin{aligned} \alpha&=\frac{L-a}{L-b},\\[7pt] \beta&=\frac{b}{a},\\[7pt]
J&=\begin{pmatrix}0&\alpha\\ \beta&0\end{pmatrix},\\[7pt]
J^2&=\alpha\beta I. \end{aligned}
```

| What is counted | Effect on the error | Lean derivation |
|---|---|---|
| One parallel update | Both solves use the old pair. The trace error becomes $J e$. | [Affine difference](../DDM/Poisson.lean#L99) · [Exchange](../DDM/Parallel.lean#L19) |
| Two parallel updates | The old pair is scaled by $\alpha\beta$. | [Two rounds](../DDM/Parallel.lean#L26) · [Convergence](../DDM/Parallel.lean#L73) |
| One sequential sweep | The right solve uses the new left trace. The error at $a$ is scaled by $\alpha\beta$. | [Transfer](../DDM/Schwarz.lean#L43) · [Geometric law](../DDM/Schwarz.lean#L51) |

The characteristic polynomial is $\lambda^2-\alpha\beta$, so $\rho(J)=\sqrt{\alpha\beta}$. With unequal factors the worst one-step amplification in the maximum norm is $\max(\alpha,\beta)$. For example, $L=6$, $a=3$, $b=1$ give $\alpha=3/5$, $\beta=1/3$, a paired factor of $1/5$ and a single-step radius of $1/\sqrt{5}$. A bound on the spectral radius alone cannot replace a one-step norm bound in a stopping test. At $a=b$ the [parallel traces swap](../DDM/Parallel.lean#L35) and the [sequential trace stays fixed](../DDM/Schwarz.lean#L60).

### A check using the discrete residual

Take integer endpoints and unit spacing. Let $H$ have diagonal 2 and adjacent entries $-1$ on the interior sites. Set the exterior errors to zero. Restrict $He$ to the interiors of the two subdomains, solve the Dirichlet correction equations and subtract the corrections. Keep the left values through site $m$ and the right values thereafter, with $b\le m<a$. On either patch the corrected error has zero second difference. The artificial boundary values are the old errors. Consequently

```math
(Te)_j=
\begin{cases}
\frac{j}{a}e_a & 1\le j\le m,\\[0.75em] \frac{L-j}{L-b}e_b & m\lt j\lt L.
\end{cases}
```

Define $R e=(e_a,e_b)$ and let $K$ reconstruct the field from the two inputs by this formula. Then $T=KR$, $RK=J$, and $RT=JR$. If $Tv=\lambda v$ with $\lambda\ne0$, then $Rv\ne0$ and $J(Rv)=\lambda Rv$. Conversely, $Ju=\lambda u$ with $\lambda\ne0$ implies $Ku\ne0$ and $T(Ku)=\lambda Ku$. This proves equality of the nonzero eigenvalue sets for every such cut. For an arbitrary initial field the two-step scaling law need not hold. For example, an error supported at a single interior site other than $a$ or $b$ vanishes in one update even though the product is positive. After one update the field lies in the range of $K$, where the two-step law does hold. In operator form,

```math
T^3=KJ^2R=\alpha\beta T.
```

The [assembly](OptimalCut.lean#L287) and [cubic identity](OptimalCut.lean#L306) are verified in Lean. The comparison of the two nonzero eigenvalue sets above is a written argument. [Exact rational elimination](check_stencil.py) independently solves both tridiagonal systems on every coordinate vector for $3\le L\le12$ and every admissible $a,b,m$. It checks the transfer formula and cubic identity across 220 endpoint triples, 715 choices including the cut and 6,578 matrix columns. Run `python References/check_stencil.py`. The [Lean assembly check](PoissonFour.lean#L48) below covers the specific case $(L,a,b,m)=(5,4,1,2)$.

The [twelve-interval example](Figures/README.md#from-the-exchanged-traces-to-the-whole-field) shows the distinction point by point.

<p align="center">
  <a href="Figures/retained.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../docs/figures/retained-mobile.svg">
      <img src="Figures/retained.svg" width="1080" alt="The interface factor describes the field after one reconstruction.">
    </picture>
  </a>
</p><p><strong>Fig. 1.</strong> After two updates the error is 0.1 at sites 2 and 8 and 0.25 at site 5. The plot multiplies the later profile in each pair by ten.</p>

## Where to join the reconstructed fields

Keep the two solves and the exchange sites fixed. Only the choice of retained values changes. For $1\le b<a<L$ and $b\le m<a$, let $T_m$ denote the update above. Which cut minimizes the worst peak error after the first two parallel updates?

**Proposition.** Write $q=b(L-a)/(a(L-b))$. The induced maximum norm is

```math
\begin{aligned} G(m)&=\lVert T_m^2\rVert_\infty\\[7pt]
&=q\max\left\{\frac{m}{b},\frac{L-1-m}{L-a}\right\}. \end{aligned}
```

An optimal integer cut belongs to the two candidates immediately below and above the crossing, including the crossing itself if integral.

```math
\begin{aligned}
 x&=\frac{b(L-1)}{L-a+b},\\[8pt]
 \min_{b\le m\lt a}G(m)
 &=\min\bigl\{G(\lfloor x\rfloor),\\[4pt]
 &\qquad\quad G(\lceil x\rceil)\bigr\}.
\end{aligned}
```

**Proof.** The first update gives $(T_m e)_a=\alpha e_b$ and $(T_m e)_b=\beta e_a$. Substituting these two values into the reconstruction gives

```math
(T_m^2 e)_j =
\begin{cases}
q\frac{j}{b} e_b & 1\le j\le m,\\[0.75em] q\frac{L-j}{L-a} e_a & m\lt j\lt L.
\end{cases}
```

For unit maximum norm the largest possible absolute entries on the two sides occur at $m$ and $m+1$. Taking $e_a=e_b=1$ and zero elsewhere attains both bounds. The first term in the maximum increases and the second decreases. They agree at $x$. Both candidates are admissible since

```math
\begin{aligned} x-b&=\frac{b(a-b-1)}{L-a+b}\ge 0,\\[7pt]
a-1-x&=\frac{(L-a)(a-b-1)}{L-a+b}\ge 0. \end{aligned}
```

On either side, moving toward the crossing reduces the larger term. Comparing the two candidates proves the claim.

**Interpretation.** The cut affects the first pair of updates. Once the field has been reconstructed, $T_m^3=qT_m$ gives the same two-step scaling for every cut. The result concerns the maximum norm for this uniform one-dimensional stencil. It makes no timing prediction.

**Finite check.** For comparison, take the better central cut among the integers closest to $(a+b-1)/2$. Across all 220 triples with $3\le L\le12$, the best central cut is suboptimal in 60. The largest ratio of central to optimal gain is $9/5$. For example, at $(L,a,b)=(12,11,6)$ the central cut $m=8$ gives $3/11$, while $m=10$ gives $5/33$.

[Exact residual solves](check_stencil.py) recover each nonzero column of the squared update and sum the absolute entries in each row. The [independent check](Figures/check.py) compares those rational norms with the formula at all 715 cuts and tests both candidates against exhaustive minimization. The [table](Figures/cuts.csv) stores decimal values for plotting. The [Lean proof](OptimalCut.lean#L212) covers all admissible integer grids without the enumeration limit. We make no priority claim.

[Two worked examples](Figures/README.md#moving-the-cut-inside-the-overlap) show how to read the larger of the two peaks.

### Verification in Lean

The formalization uses real fields on the finite set of interior sites with Mathlib's supremum norm. The definition of `pair` composes the update with itself. Both local solves in an update use the same input field.

| Result | What Lean checks |
|---|---|
| [Local solve](OptimalCut.lean#L252) · [Existence](OptimalCut.lean#L271) | Exact residual corrections exist. With zero physical endpoint error, every such correction leaves the affine Dirichlet extension. |
| [Assembly](OptimalCut.lean#L287) | Retaining the specified rows of the two corrected fields gives `step`, with the right patch indexed from the physical endpoint. |
| [Left branch](OptimalCut.lean#L116) · [Right branch](OptimalCut.lean#L128) | Composing the updates gives the two coefficients used in the proof. |
| [Upper bound](OptimalCut.lean#L141) · [Witness](OptimalCut.lean#L168) · [Equality](OptimalCut.lean#L195) | The operator norm equals the larger peak. The Lean witness is one on the whole interior. It has the same two input traces as the sparse witness above. |
| [Legal neighbors](OptimalCut.lean#L56) · [Exclusion](OptimalCut.lean#L202) | The floor and ceiling are admissible. Every other cut has strictly larger gain than the better candidate. |
| [Minimum](OptimalCut.lean#L212) · [All minimizers](OptimalCut.lean#L230) | `IsLeast` gives attainment and a bound on every competitor. The equivalence handles one feasible cut, an integral crossing and a tie between two distinct cuts. |
| [Cubic identity](OptimalCut.lean#L306) | The third update is the first multiplied by $q$ on every field. |

[Proof diagram](Figures/cut_proof.svg) · [Blueprint](../docs/Blueprint/OptimalCut.md) · [Direct declaration references](cut_graph.csv)

After the [pinned build](../README.md#reproduce-the-results), run `lake env python References/check_parallel.py`. This compiles the source, checks each declaration's axiom dependencies, runs `leanchecker` and compares the exported type and proof references with the committed tables.

### A direct integer formula

Let $D=L-a+b$ and $y=bL/D$. The complete set of optimal cuts is

```math
\{m\in\mathbb N:m\le y\le m+1\}.
```

Write $bL=kD+r$ with integers $k,r$ and $0\le r<D$. If $r>0$, the unique minimizer is $k$. If $r=0$, the two minimizers are $k-1$ and $k$. The continuous crossing $x=b(L-1)/D$ equates the two branches at one point. The integer criterion instead compares the increasing branch at $m$ with the decreasing branch at $m+1$, which gives the threshold $y$.

**Proof.** Write $A_i=i/b$ and $B_i=(L-1-i)/(L-a)$. Since $b<y<a$, every integer satisfying $m\le y\le m+1$ is an admissible cut. For a competitor $n<m$, the inequality $mD\le bL$ gives $A_m\le B_{m-1}\le B_n$ and also $B_m<B_n$. For $n>m$, the inequality $bL\le(m+1)D$ gives $B_m\le A_{m+1}\le A_n$ and $A_m<A_n$. In either case $G(m)\le G(n)$. In particular $k=\lfloor y\rfloor$ is optimal.

Conversely, if $m>y$, then $A_m$ exceeds both $A_k$ and $B_k$ since $k\le y\le k+1$. If $m+1<y$, then $B_m$ exceeds both $A_k$ and $B_k$. Each excluded cut therefore gives strictly larger error than $k$.

**Check against the data.** All 220 grids in [the finite study](Figures/cuts.csv) give the same minimizers by division and exhaustive comparison. There are 39 ties. Even after excluding half-integer crossings, eight grids give a strictly suboptimal nearest integer to $x$.

The [checker](check_cut_example.py) extracts the Lean proofs in this section and the next, compiles them against a fresh copy of [OptimalCut.lean](OptimalCut.lean), audits their axioms and runs `leanchecker`. These two documented consequences are separate from the module inventory. Run `lake env python References/check_cut_example.py` to repeat both checks and the finite comparison.

<details>
<summary>Lean proof of the closed form and all equality cases</summary>

```lean
import OptimalCut

set_option autoImplicit false
set_option warningAsError true
open OptimalCut

theorem CutRule.optimal_iff {L a b : ℕ} (h : Grid L a b) :
    let y : ℝ := (b:ℝ) * L / (L - (a:ℝ) + b)
    (Legal a b ⌊y⌋₊ ∧ ‖pair h ⌊y⌋₊‖ = best L a b) ∧
    ∀ m : ℕ, (Legal a b m ∧ ‖pair h m‖ = best L a b) ↔
      (m:ℝ) ≤ y ∧ y ≤ (m:ℝ) + 1 := by
  intro y
  obtain ⟨hb,hba,ha⟩ := positive h
  have hp := sub_pos.mpr ha
  have hd := add_pos hp hb
  have hy : y * ((L:ℝ) - a + b) = (b:ℝ) * L := div_mul_cancel₀ _ hd.ne'
  have hby : (b:ℝ) < y := by
    apply (lt_div_iff₀ hd).mpr
    linarith only [mul_pos hb (sub_pos.mpr hba)]
  have hya : y < (a:ℝ) := by
    apply (div_lt_iff₀ hd).mpr
    linarith only [mul_pos hp (sub_pos.mpr hba)]
  have legal {m : ℕ} (low : (m:ℝ) ≤ y) (high : y ≤ (m:ℝ) + 1) :
      Legal a b m := by
    have h₁ : b < m + 1 := by exact_mod_cast hby.trans_le high
    have h₂ : m < a := by exact_mod_cast low.trans_lt hya
    exact ⟨Nat.le_of_lt_succ h₁,h₂⟩
  have suffices_for_optimum {m : ℕ} (low : (m:ℝ) ≤ y) (high : y ≤ (m:ℝ) + 1) :
      Legal a b m ∧ ‖pair h m‖ = best L a b := by
    have hm := legal low high
    refine ⟨hm, le_antisymm ?_ ((optimal h).2 ⟨m,hm,rfl⟩)⟩
    obtain ⟨n,hn,he⟩ := (optimal h).1
    rw [← he, exact_gain h hm, exact_gain h hn]
    apply mul_le_mul_of_nonneg_left _ (factor_pos h).le
    rcases lt_trichotomy m n with hl|heq|hr
    · have hmn : (m:ℝ) + 1 ≤ n := by exact_mod_cast hl
      apply le_trans _ (le_max_left _ _)
      apply max_le
      · exact div_le_div_of_nonneg_right (by linarith only [hmn]) hb.le
      · apply (div_le_div_iff₀ hp hb).mpr
        linarith only [hy, mul_le_mul_of_nonneg_right high hd.le,
          mul_le_mul_of_nonneg_right hmn hp.le]
    · rw [heq]
    · have hnm : (n:ℝ) + 1 ≤ m := by exact_mod_cast hr
      apply le_trans _ (le_max_right _ _)
      apply max_le
      · apply (div_le_div_iff₀ hb hp).mpr
        linarith only [hy, mul_le_mul_of_nonneg_right low hd.le,
          mul_le_mul_of_nonneg_right hnm hb.le]
      · exact div_le_div_of_nonneg_right (by linarith only [hnm]) hp.le
  let k := ⌊y⌋₊
  have hk : (k:ℝ) ≤ y := Nat.floor_le (hb.trans hby).le
  have hk' : y ≤ (k:ℝ) + 1 := (Nat.lt_floor_add_one y).le
  obtain ⟨hleg,heq⟩ := suffices_for_optimum hk hk'
  refine ⟨⟨hleg,heq⟩, fun m => ⟨?_, fun ⟨u,v⟩ => suffices_for_optimum u v⟩⟩
  rintro ⟨hm,he⟩
  rw [exact_gain h hm] at he
  rw [exact_gain h hleg] at heq
  have hmax := (mul_right_inj' (factor_pos h).ne').mp (heq.trans he.symm)
  constructor
  · by_contra! ht
    have hlt : max (left b k) (right L a k) < left b m := by
      apply max_lt
      · exact div_lt_div_of_pos_right (hk.trans_lt ht) hb
      · apply (div_lt_div_iff₀ hp hb).mpr
        linarith only [hy, mul_le_mul_of_nonneg_right hk' hb.le,
          mul_lt_mul_of_pos_right ht hp]
    exact (ne_of_lt (hlt.trans_le (le_max_left _ _))) hmax
  · by_contra! ht
    have hlt : max (left b k) (right L a k) < right L a m := by
      apply max_lt
      · apply (div_lt_div_iff₀ hb hp).mpr
        linarith only [hy, mul_le_mul_of_nonneg_right hk hp.le,
          mul_lt_mul_of_pos_right ht hb]
      · exact div_lt_div_of_pos_right (by linarith only [ht,hk']) hp
    exact (ne_of_lt (hlt.trans_le (le_max_right _ _))) hmax
```

</details>

### A counterexample to rounding

The crossing need not round to a minimizing cut. Take $(L,a,b)=(12,6,1)$. The real crossing is $11/7$, so the nearest integer is 2. Yet $G(1)=5/33$ and $G(2)=2/11$. The second value is 20% larger. Here the ascending peak grows six times as fast as the other peak falls.

The example below proves that 1 is the **unique** minimizer, including a comparison with every admissible cut. It applies the general theorem. The two examples in the [numerical figure](Figures/cuts.svg) instead exhibit ties.

<details>
<summary>Lean example for the asymmetric grid</summary>

```lean
import OptimalCut

set_option autoImplicit false
set_option warningAsError true
open OptimalCut

theorem CutRule.rounding_failure (h : Grid 12 6 1) :
    crossing 12 6 1 = 11/7 ∧
    ‖pair h 1‖ = 5/33 ∧ ‖pair h 2‖ = 2/11 ∧
    ∀ m, Legal 6 1 m → (‖pair h m‖ = best 12 6 1 ↔ m = 1) := by
  have hx : crossing 12 6 1 = 11/7 := by norm_num [crossing]
  have hf : ⌊crossing 12 6 1⌋₊ = 1 := by
    rw [hx, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hc : ⌈crossing 12 6 1⌉₊ = 2 := by
    rw [hx, Nat.ceil_eq_iff (by decide)]
    norm_num
  have g1 : gain 12 6 1 1 = 5/33 := by norm_num [gain, factor, left, right, max_def]
  have g2 : gain 12 6 1 2 = 2/11 := by norm_num [gain, factor, left, right, max_def]
  refine ⟨hx, (exact_gain h (m := 1) (by unfold Legal; omega)).trans g1,
    (exact_gain h (m := 2) (by unfold Legal; omega)).trans g2, ?_⟩
  intro m hm
  rw [minimizers h hm, hf, hc, g1, g2]
  constructor
  · rintro (⟨rfl,_⟩|⟨rfl,hu⟩)
    · rfl
    · rw [g2] at hu
      norm_num at hu
  · rintro rfl
    exact Or.inl ⟨rfl, by rw [g1]; norm_num⟩
```

</details>

## Four interior points with homogeneous end values

Let $H$ be the tridiagonal matrix with diagonal 2 and adjacent entries $-1$ on four interior unknowns. Use the overlapping triples $(1,2,3)$ and $(2,3,4)$ in (2.5), keep entries $(1,2)$ and $(3,4)$ as in (2.9), and take $D_1=D_2=0$. The local matrix $J$ has the same stencil on three sites. Its inverse has columns

```math
J^{-1}=\frac14
\begin{pmatrix}3&2&1\\2&4&2\\1&2&3\end{pmatrix}.
```

For the restricted residual $`(He)_{1:3}`$, subtracting the local solution from $`e_{1:3}`$ leaves $J^{-1}(0,0,e_4)^\top$. On the right it leaves $J^{-1}(e_1,0,0)^\top$. Retaining two entries from each gives

```math
Te=(e_4/4,e_4/2,e_1/2,e_1/4)^\top .
```

Here $C$ selects the last point of the right pair, $D$ the first point of the left pair. The lifts are $A=(1/4,1/2)^\top$ and $B=(1/2,1/4)^\top$. Both interface factors equal multiplication by $1/4$. Thus the product of their norms is $1/16$. Yet $T(1,2,2,1)^\top=(1,2,2,1)^\top/4$. The upper bound is attained, so

```math
\begin{aligned} \rho(T)&=1/4>1/16=P,\\[7pt] \rho(T^2)&=1/16. \end{aligned}
```

This rules out a general one-update bound by the product in (3.16). The estimate in the proof works for a pair of updates. The example makes no claim about the authors' intent, parameter selection or speedups elsewhere in the paper.

## Proof dependencies

[The one-step calculation](TwoPass.lean#L56) uses the nonzero eigenvector estimate. [The two-step calculation](TwoPass.lean#L104) directly bounds every eigenvalue of the square. For $T^2 z=\mu z$ and $z=(x,y)$, either $Cy$ or $Dx$ is a nonzero eigenvector of the appropriate compressed product, unless $\mu=0$. This avoids a choice of complex square root. The general Lean proofs start from the four maps. The identification with the displayed blocks is by substitution.

For the Poisson problem, [the inverse check](PoissonFour.lean#L20) verifies both orders of the three-site solve. [Assembly](PoissonFour.lean#L48) verifies the map from the full residual. [The mode](PoissonFour.lean#L67) verifies every power along one initial condition. [One update](PoissonFour.lean#L88) and [a pair](PoissonFour.lean#L92) compare the two actual spectral radii with the product. The [direct dependencies](parallel_graph.csv) record the two lower bounds separately.

The example is a check of the rate convention in this specific edition. We did not locate a publisher correction in a search by title, DOI and theorem number. That search cannot exclude an earlier discussion or another version.
