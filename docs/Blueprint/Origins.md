# From published formulas to the interface proofs

[Scientific review](../ScientificReview.md) · [Exact statements](../../Verification/Proofs.csv) · [Source notes](review.json) · [Kernel dependencies](../../Verification/dependency_graph.json)

The 76 statements classified as `core_background` in the [register](../../Verification/Proofs.csv) fix the relaxation convention, the number of local solves per iteration and the hypotheses for residual bounds. The tables link each statement to its Lean proof.

There are 7 comparisons with published formulas, 56 local derivations and 13 example statements. Several statements can concern the same example.

**Comparison** points to a formula in the cited passage for the indicated special case. **Derivation** records an argument in the repository, including auxiliary algebra and extensions. **Example** identifies a constructed witness. Neither of the latter labels implies a priority claim. The comparison with published notation is a mathematical reading of the sources. Lean checks the linked statements.

The last column lists direct references in proof terms to other source-located core theorems. A dash allows definitions, generated helpers and library references. Source comparisons and proof dependencies are independent. The [replay](#check-the-tables) checks the coverage and every displayed proof edge.

## One interval and two weight conventions

For two parts of a bar, take positive stiffnesses $D,N$ and load $f$. The exact trace $z$ satisfies $(D+N)z=f$. In a Dirichlet–Neumann sweep, the receiving subdomain returns $(f-Dx-b)/N$ for a proposed trace $x$ and an **additive reaction error** $b$. Give the returned value weight $\omega$. Subtract the equation at $z$ to obtain

```math
\begin{aligned} x^+-z&=q(x-z)-\frac{\omega b}{N},\\[7pt]
q&=1-\frac{\omega(D+N)}{N}. \end{aligned}
```

[Gander, *Seven things*, Section 2.2, manuscript pp. 11–13](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=11) considers a unit interval cut at $\alpha$. Take $D=1/\alpha$, $N=1/(1-\alpha)$ and $b=0$. His $\theta$ multiplies the **previous** trace, hence $\omega=1-\theta$. The signed multiplier is $1-\omega/\alpha$. His $`\theta_*=1-\alpha`$ gives $`\omega_*=\alpha`$. One update then produces the correct interface datum. The local fields just computed used the previous datum. A second sweep reconstructs the fields using the correct one. The Lean one-step statement ends at the trace.

[Dubois and Gander, Section 4, manuscript pp. 26–27](https://unige.ch/~gander/Preprints/DuboisGander_OSMDiscontCoeff.pdf#page=26) give $\theta$ to the **new** trace. In their DN orientation $D/N=F(k)$, the positive flux-symbol ratio for frequency $k$, so their factor is $|q|$ with $\omega=\theta$. Reversing the exchange inverts this ratio. Eliminating the subdomain unknowns gives the same scalar recurrence for each Fourier mode as for the finite bar. The [journal version](https://link.springer.com/article/10.1007/s11075-014-9884-2) lists Gander and Dubois in that order. It appeared online in 2014 and in volume 69 (2015).

**Numerical check.** At $\alpha=1/4$ one has $D=4$ and $N=4/3$. The new weight $1/4$ gives $q=0$. Using the old weight $3/4$ in the new-weight slot gives $q=-2$ instead. At $\omega=1/2$ the signed factor is $-1$. A nonzero error then oscillates. This explains the strict endpoint and the nonzero-initial-error hypothesis.

| Lean theorem | Origin and role | Direct theorem inputs |
| --- | --- | --- |
| [`FEMNO.clear`](../../DDM/Bar.lean#L23) | Derivation · Cancel a nonzero denominator in a field. | — |
| [`FEMNO.cancel`](../../DDM/Bar.lean#L26) | Derivation · Cancel a common nonzero right factor. | — |
| [`FEMNO.equilibrium`](../../DDM/Bar.lean#L35) | Derivation · Substitute the balanced trace for nonzero total stiffness. | [`clear`](../../DDM/Bar.lean#L23) |
| [`FEMNO.factor_eq`](../../DDM/Bar.lean#L40) | Derivation · Clear the receiving stiffness in the multiplier. | [`clear`](../../DDM/Bar.lean#L23) |
| [`FEMNO.increment`](../../DDM/Bar.lean#L46) | Derivation · The increment times N is minus the relaxed sum of the true residual and the bias. | [`clear`](../../DDM/Bar.lean#L23) |
| [`FEMNO.force_mix`](../../DDM/Bar.lean#L54) | Derivation · Mix forces using the old force implied by the same trace. The identity uses an affine receiving solve. | [`cancel`](../../DDM/Bar.lean#L26), [`clear`](../../DDM/Bar.lean#L23), [`increment`](../../DDM/Bar.lean#L46) |
| [`FEMNO.hybrid_error`](../../DDM/Bar.lean#L62) | Derivation · Retain the signed additive bias when subtracting equilibrium. | [`cancel`](../../DDM/Bar.lean#L26), [`clear`](../../DDM/Bar.lean#L23), [`factor_eq`](../../DDM/Bar.lean#L40), [`increment`](../../DDM/Bar.lean#L46) |
| [`FEMNO.exact_error`](../../DDM/Bar.lean#L72) | Comparison · The substitutions above give the same linear factor for Section 2.2 of Gander and Section 4 of Dubois and Gander. | [`hybrid_error`](../../DDM/Bar.lean#L62) |
| [`FEMNO.geometric`](../../DDM/Bar.lean#L81) | Derivation · Iterate the constant multiplier by induction. | [`exact_error`](../../DDM/Bar.lean#L72) |
| [`FEMNO.one_step`](../../DDM/Bar.lean#L87) | Comparison · Gander p. 13 gives the weight annihilating the interval trace error. | [`cancel`](../../DDM/Bar.lean#L26), [`clear`](../../DDM/Bar.lean#L23), [`exact_error`](../../DDM/Bar.lean#L72), [`factor_eq`](../../DDM/Bar.lean#L40) |
| [`FEMNO.square_iff`](../../DDM/Bar.lean#L112) | Derivation · Factor the difference between one and the squared multiplier. | — |
| [`FEMNO.relaxation_iff`](../../DDM/Bar.lean#L99) | Derivation · Solve the two strict inequalities with positive stiffnesses. | [`clear`](../../DDM/Bar.lean#L23), [`factor_eq`](../../DDM/Bar.lean#L40) |
| [`FEMNO.strict_decay`](../../DDM/Bar.lean#L134) | Derivation · A nonzero starting error permits division by its square. | [`exact_error`](../../DDM/Bar.lean#L72), [`relaxation_iff`](../../DDM/Bar.lean#L99), [`square_iff`](../../DDM/Bar.lean#L112) |
| [`FEMNO.decay_limit`](../../DDM/Bar.lean#L224) | Derivation · The Archimedean hypothesis excludes indefinitely many fixed positive decreases. | — |
| [`FEMNO.convergence_iff`](../../DDM/Bar.lean#L258) | Derivation · Apply the decay lemma and exclude squared multipliers of at least one. The initial error must be nonzero. | [`decay_limit`](../../DDM/Bar.lean#L224), [`exact_error`](../../DDM/Bar.lean#L72), [`relaxation_iff`](../../DDM/Bar.lean#L99), [`square_iff`](../../DDM/Bar.lean#L112) |
| [`FEMNO.bar_gate`](../../DDM/Bar.lean#L173) | Derivation · Divide the true residual interval by the total positive stiffness. | — |

## Overlap and the first perturbed trace

[Gander, Section 2.1, manuscript pp. 9–10, after (3)](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=9) uses cuts $\alpha<\beta$. Write $\alpha=b/\ell$ and $\beta=a/\ell$ with $0<b<a<\ell$. The left and right affine transfers are $u=b/a$ and $v=(\ell-a)/(\ell-b)$. The sequential sweep multiplies the error by $uv$. This identification uses the homogeneous one-dimensional equation.

If the first transfer acquires an additive displacement error with Lipschitz constant at most $L$, the largest possible slope magnitude after both transfers is $v(u+L)$. On a unit interval with $a=(1+\delta)/2$ and $b=(1-\delta)/2$, both gains equal $(1-\delta)/(1+\delta)$. Requiring $v(u+L)<1$ gives $L<4\delta/(1-\delta^2)$. This last inequality is a derivation for a specified perturbation class. A reaction error has different units.

| Lean theorem | Origin and role | Direct theorem inputs |
| --- | --- | --- |
| [`FEMNO.overlap_decay`](../../DDM/Bar.lean#L151) | Comparison · Gander p. 9 gives the product of the two trace factors. The strict cut ordering gives decay. | [`clear`](../../DDM/Bar.lean#L23) |
| [`DDM.Coupling.overlap_exact`](../../DDM/Coupling.lean#L45) | Comparison · Identify the zero-error composition with the same interval sweep. Geometry is needed for interpretation. | — |
| [`DDM.Coupling.symmetric_threshold`](../../DDM/Coupling.lean#L62) | Derivation · Specialize the first-transfer slope threshold to the symmetric cuts with 0 < δ < 1. | [`overlap_worst`](../../DDM/Coupling.lean#L49) |
| [`DDM.Robust.overlap_region`](../../DDM/Robust.lean#L107) | Derivation · Divide the positive-gain condition by the second transfer. | — |

## Independent modes and Robin transmission

For independent real modes $t\in[a,b]$, gain $g\ge0$ and additive errors of slope at most $L\ge0$ before multiplication by $g$, the worst slope is

```math
\begin{gathered} \max_{a\le t\le b}(|1-gt|+gL)\\[7pt]
=\max\{1-g(a-L),\,g(b+L)-1\}. \end{gathered}
```

For $L<a$ the decreasing and increasing lines meet at $`g_*=2/(a+b)`$. Setting $`L=0`$ recovers [Zhang, Remark 2.10, printed p. 44](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=47) for Richardson iteration on a positive spectrum. For the DN version of [Dubois and Gander, Theorem 11](https://unige.ch/~gander/Preprints/DuboisGander_OSMDiscontCoeff.pdf#page=27), let $`a,b`$ be the ordered values of $`1+F(k)`$ at the two band edges. The ratio inside the square root defining $`F`$ is fractional linear in $`k^2`$ with positive denominator and has constant derivative sign there. Thus the endpoints suffice and $`g_*=2/(2+F(k_1)+F(k_2))`$. The Lean minimization establishes the scalar optimum. It does not formalize their Fourier reduction or a uniqueness theorem.

For Robin transmission take $0<a\le b$ and minimize the envelope of a **single reflection** $(p-t)/(p+t)$ in absolute value over positive $p$. The endpoints have equal and opposite values at $p^2=ab$. Substitute $a=\sqrt{k_{\min}^2+\eta}$ and $b=\sqrt{k_{\max}^2+\eta}$ for the positive reaction–diffusion symbol. This gives the fourth root in [Gander, *Schwarz Methods over the Course of Time*, (5.5), manuscript p. 23](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=23). A round trip with two identical reflections squares the factor and preserves the minimizing parameter. Different symbols and positive overlap require separate analysis.

| Lean theorem | Origin and role | Direct theorem inputs |
| --- | --- | --- |
| [`DDM.Modes.modal_iff`](../../DDM/Modes.lean#L17) | Derivation · Take the maximum over the band and all admissible scalar defects. | [`sharp`](../../DDM/Robust.lean#L36) |
| [`DDM.Modes.admissible`](../../DDM/Modes.lean#L29) | Comparison · At L = 0 the positive-gain interval is the Richardson interval of Remark 2.10. Positive L changes both margins. | [`modal_iff`](../../DDM/Modes.lean#L17) |
| [`DDM.Modes.optimum`](../../DDM/Modes.lean#L42) | Comparison · The zero-error weight matches Remark 2.10 and Theorem 11 under the stated substitutions. The perturbation envelope gives a different minimum value. | — |
| [`DDM.Modes.antitone`](../../DDM/Modes.lean#L61) | Derivation · The signed reflection decreases with positive mode value. | — |
| [`DDM.Modes.monotone`](../../DDM/Modes.lean#L67) | Derivation · The signed reflection increases with positive parameter. | — |
| [`DDM.Modes.robin_iff`](../../DDM/Modes.lean#L73) | Derivation · Test both signs at the endpoints to control the absolute reflection on the full interval. | [`antitone`](../../DDM/Modes.lean#L61) |
| [`DDM.Modes.robin_optimum`](../../DDM/Modes.lean#L83) | Comparison · Equation (5.5) gives the corresponding symbol substitution. The Lean proof compares every positive competitor. | [`monotone`](../../DDM/Modes.lean#L67) |

## Approximation error and sensitivity

For the scalar map $T(x)=qx+c-gb(x)$, the sharp uniform Lipschitz envelope over all scalar errors with slope bound $L\ge0$ is $R=|q|+|g|L$. Compare $T(x)$ to $T(z)$ before comparing $T(z)$ to a fixed point $z$ of the unperturbed map. If $R<1$, the forcing $|g b(z)|$ can leave a nonzero limiting error bound. If $b(z)=0$, the geometric bound alone remains. Neither a small amplitude nor agreement at the root determines a slope bound.

In the vector version the quantifiers matter. For each vector $v$ the proof can choose an extremizing error depending on $v$. This suffices to disprove a proposed uniform factor whenever a single vector fails the test. It gives no claim about one trained network attaining all worst directions.

| Lean theorem | Origin and role | Direct theorem inputs |
| --- | --- | --- |
| [`DDM.Error.tube`](../../DDM/Error.lean#L19) | Derivation · Sum an affine one-step bound with nonnegative multiplier below one. | — |
| [`DDM.Error.fixed_bias`](../../DDM/Error.lean#L38) | Derivation · Solve the stationary scalar inequality by dividing by one minus the multiplier. | — |
| [`DDM.Error.alternating`](../../DDM/Error.lean#L44) | Example · Shifting the signs forces a putative limit to vanish, contradicting the constant absolute value. | — |
| [`DDM.Robust.linear_slope`](../../DDM/Robust.lean#L30) | Derivation · Evaluate a linear difference exactly. | — |
| [`DDM.Robust.upper`](../../DDM/Robust.lean#L21) | Derivation · Cancel the affine offset before applying the triangle inequality. | — |
| [`DDM.Robust.sharp`](../../DDM/Robust.lean#L36) | Derivation · Linear defects of opposite sign test both endpoints. | [`linear_slope`](../../DDM/Robust.lean#L30), [`upper`](../../DDM/Robust.lean#L21) |
| [`DDM.Robust.orbit_bound`](../../DDM/Robust.lean#L54) | Derivation · Apply the recurrence to a root of the exact map and keep its forcing term. | [`tube`](../../DDM/Error.lean#L19), [`upper`](../../DDM/Robust.lean#L21) |
| [`DDM.Robust.dn_region`](../../DDM/Robust.lean#L82) | Derivation · Solve the absolute-value criterion at positive gain. | — |
| [`DDM.Robust.dn_optimum`](../../DDM/Robust.lean#L93) | Derivation · At stiffness K > L ≥ 0 the minimizing nonnegative gain is 1/K with envelope L/K. | — |
| [`DDM.Coupling.dn_form`](../../DDM/Coupling.lean#L14) | Derivation · Identify the gain as ω/N and the intercept as ωf/N. | — |
| [`DDM.Coupling.dn_limit`](../../DDM/Coupling.lean#L29) | Derivation · Apply the uniform slope criterion with positive weight and a defect vanishing at the balanced trace. | [`dn_form`](../../DDM/Coupling.lean#L14), [`anchored`](../../DDM/Robust.lean#L71), [`dn_region`](../../DDM/Robust.lean#L82) |
| [`DDM.Vector.radial_lip`](../../DDM/Vector.lean#L23) | Derivation · Apply the reverse triangle inequality along a fixed unit direction. | — |
| [`DDM.Vector.extremizer`](../../DDM/Vector.lean#L31) | Derivation · Choose the direction opposing the image, treating a zero image separately. | [`radial_lip`](../../DDM/Vector.lean#L23) |
| [`DDM.Vector.sharp`](../../DDM/Vector.lean#L54) | Derivation · Quantify over the perturbation class and use the extremizer for each test vector. | [`extremizer`](../../DDM/Vector.lean#L31) |
| [`DDM.Sensitivity.invariant`](../../DDM/Sensitivity.lean#L27) | Derivation · A derivative bound throughout the closed ball and anchoring at zero give decay and prevent escape. | [`local_lip`](../../DDM/Sensitivity.lean#L20) |
| [`FEMNO.bias_example`](../../DDM/Bar.lean#L193) | Example · For the rational bar with D = 3, N = f = 1 and ω = 1/4, constant bias 1/5 gives trace 1/5 with residual −1/5. | — |
| [`FEMNO.slope_example`](../../DDM/Bar.lean#L202) | Example · With the same bar and bias 8(x−1/4), the exact trace is preserved but the error multiplies by −2. | — |
| [`DDM.Sensitivity.amplitude`](../../DDM/Sensitivity.lean#L80) | Example · A scaled sine has uniform amplitude at most ε for ε > 0. | — |
| [`DDM.Sensitivity.formula`](../../DDM/Sensitivity.lean#L84) | Example · The bar update cancels the exact linear term, leaving one quarter minus one quarter of the sine perturbation. | — |
| [`DDM.Sensitivity.fixed`](../../DDM/Sensitivity.lean#L89) | Example · The sine perturbation vanishes at 1/4. | [`formula`](../../DDM/Sensitivity.lean#L84) |
| [`DDM.Sensitivity.slope`](../../DDM/Sensitivity.lean#L93) | Example · The frequency 8/ε cancels the amplitude and gives update derivative −2 for every ε > 0. | [`formula`](../../DDM/Sensitivity.lean#L84) |
| [`DDM.Sensitivity.no_local_contraction`](../../DDM/Sensitivity.lean#L103) | Example · The derivative excludes every Lipschitz factor below one on any neighborhood of the root. | [`slope`](../../DDM/Sensitivity.lean#L93) |

## A stopping test on a finite list of coordinates

Write $F(z)=0$, $r=F(x)$, $e=x-z$ and assume $`\langle e,r\rangle\ge\alpha\|e\|^2`$ for $\alpha>0$. Expand $`\|r-\alpha e\|^2\ge0`$ to get $`\alpha^2\|e\|^2\le\|r\|^2`$. The Lean sums count every occurrence in a list of indices. Using the result for an ordinary Euclidean norm on all free degrees of freedom requires listing each one once. With omissions it can only control the listed coordinates. No theorem here supplies $\alpha$ for an arbitrary mesh.

In the two-coordinate example the exact stiffness has diagonal 4 and off-diagonal $-1$. The true load is $(1/5,7/10)$. The biased proposal uses the residual plus $(3/100,-3/100)$. At the biased fixed point the true squared residual equals $9/5000$, so leaving the point unchanged fails a required reduction by a factor of $1/16$. This calculation uses rational arithmetic and needs no trained model.

| Lean theorem | Origin and role | Direct theorem inputs |
| --- | --- | --- |
| [`FEMNO.Interface.young`](../../DDM/Guard.lean#L22) | Derivation · Sum the nonnegative coordinate squares. | — |
| [`FEMNO.Interface.residual_bound`](../../DDM/Guard.lean#L33) | Derivation · Insert the one-pair directional lower bound. | [`young`](../../DDM/Guard.lean#L22) |
| [`FEMNO.Interface.true_bound`](../../DDM/Guard.lean#L45) | Derivation · Apply strong monotonicity at the given root. | [`residual_bound`](../../DDM/Guard.lean#L33) |
| [`FEMNO.Interface.accept`](../../DDM/Guard.lean#L57) | Derivation · Test the true squared residual against the scaled squared tolerance. | [`true_bound`](../../DDM/Guard.lean#L45) |
| [`FEMNO.Interface.guard_step`](../../DDM/Guard.lean#L73) | Derivation · Either branch meets the merit threshold if the backup meets it. | — |
| [`FEMNO.Interface.guarded_run`](../../DDM/Guard.lean#L80) | Derivation · Iterate the selection bound for any nonnegative merit multiplier. | [`guard_step`](../../DDM/Guard.lean#L73) |
| [`FEMNO.Interface.guarded_error`](../../DDM/Guard.lean#L94) | Derivation · Transfer the resulting squared residual estimate to the listed coordinates. Decay requires a multiplier below one. | [`guarded_run`](../../DDM/Guard.lean#L80), [`true_bound`](../../DDM/Guard.lean#L45) |
| [`FEMNO.Pair.root`](../../DDM/Pair.lean#L20) | Example · The two rational coordinates 1/10 and 1/5 solve the exact system. | — |
| [`FEMNO.Pair.coercive`](../../DDM/Pair.lean#L23) | Example · The quadratic form minus three times the squared norm is a square. | — |
| [`FEMNO.Pair.backup_ratio`](../../DDM/Pair.lean#L30) | Example · The backup swaps and divides the residual components by four. | — |
| [`FEMNO.Pair.rejected_fixed_point`](../../DDM/Pair.lean#L35) | Example · At (47/500, 103/500) the proposal stalls. The test takes the backup. | — |
| [`FEMNO.Pair.certified`](../../DDM/Pair.lean#L48) | Example · The squared error times nine is bounded by the initial squared residual times (1/16)ⁿ for arbitrary proposals. | [`guarded_error`](../../DDM/Guard.lean#L94), [`backup_ratio`](../../DDM/Pair.lean#L30), [`coercive`](../../DDM/Pair.lean#L23), [`root`](../../DDM/Pair.lean#L20) |

## Energy decrease, assembly and reuse of reactions

Let $Q_A(y)=y^\top A y$, $A=N+D$, $N$ symmetric positive definite and $D$ positive semidefinite. Suppose $Q_A\le\Lambda Q_N$, $\Lambda\ge1$, $\eta\ge0$, $\omega>0$ and $\omega\Lambda<2(1-\eta)$. For the exact balanced solution $z$ let $e=x-z$, $v=N^{-1}(Ae+\delta)$ and $t=N^{-1}\delta$. The acceptance test $Q_N(t)\le\eta^2 Q_N(v)$ measures the defect against the **proposed** correction.

Since $Ae=N(v-t)$, the accepted step has $v^\top Ae\ge(1-\eta)Q_N(v)$ and $Q_A(e)\le (1+\eta)^2 Q_N(v)$. Expand the energy at $e-\omega v$ and apply the upper bound on $Q_A(v)$. This yields

```math
\begin{gathered} Q_A(e-\omega v)\\[7pt]
\le \left[1-\frac{\omega(2(1-\eta)-\omega\Lambda)}{(1+\eta)^2}\right] Q_A(e). \end{gathered}
```

The fallback sets $\delta=0$. Comparing with a cached response additionally requires a certified bound for the linear approximation and a valid reference reaction. The exact matrix equality in the Gram test is stronger than a successful floating-point factorization. Assembly assumes all contributions already use common coordinates.

| Lean theorem | Origin and role | Direct theorem inputs |
| --- | --- | --- |
| [`DDM.MatrixEnergy.scale`](../../DDM/MatrixEnergy.lean#L221) | Derivation · Pull both scalar factors out of the quadratic form. | — |
| [`DDM.MatrixEnergy.cross`](../../DDM/MatrixEnergy.lean#L23) | Derivation · Exchange arguments using symmetry. | — |
| [`DDM.MatrixEnergy.diff`](../../DDM/MatrixEnergy.lean#L34) | Derivation · Specialize the general expansion at unit step. | [`expand`](../../DDM/MatrixEnergy.lean#L28) |
| [`DDM.MatrixEnergy.proportional`](../../DDM/MatrixEnergy.lean#L227) | Derivation · Combine proportional matrix contributions algebraically. | — |
| [`DDM.MatrixEnergy.compare`](../../DDM/MatrixEnergy.lean#L64) | Derivation · Bound the energy of the error by the proposed correction energy. | [`cross`](../../DDM/MatrixEnergy.lean#L23), [`diff`](../../DDM/MatrixEnergy.lean#L34), [`reference_bound`](../../DDM/MatrixEnergy.lean#L53), [`relative`](../../DDM/MatrixEnergy.lean#L38) |
| [`DDM.MatrixEnergy.rate_range`](../../DDM/MatrixEnergy.lean#L73) | Derivation · The strict step margin gives the upper bound below one. Completing a square supplies nonnegativity. | — |
| [`DDM.MatrixEnergy.accepted_step`](../../DDM/MatrixEnergy.lean#L156) | Derivation · Apply the energy estimate to the actual accepted correction. | [`correction`](../../DDM/MatrixEnergy.lean#L149), [`energy_step`](../../DDM/MatrixEnergy.lean#L83) |
| [`DDM.MatrixEnergy.safe_accepts`](../../DDM/MatrixEnergy.lean#L185) | Derivation · The chosen defect passes even in the rejection branch. | [`fallback`](../../DDM/MatrixEnergy.lean#L144) |
| [`DDM.MatrixEnergy.closed_loop`](../../DDM/MatrixEnergy.lean#L199) | Derivation · Use the common energy bound for a sequence of state-dependent proposals. | [`balance_iff`](../../DDM/Interface.lean#L26), [`wellposed`](../../DDM/Interface.lean#L32), [`converge`](../../DDM/MatrixEnergy.lean#L166), [`safe_accepts`](../../DDM/MatrixEnergy.lean#L185) |
| [`DDM.Assembly.reactions`](../../DDM/Assembly.lean#L15) | Derivation · Distribute finite sums over matrix action and subtraction. | — |
| [`DDM.Assembly.assembled_limit`](../../DDM/Assembly.lean#L28) | Derivation · Apply the closed loop to the sum of positive semidefinite contributions under the joint upper bound. | [`reactions`](../../DDM/Assembly.lean#L15), [`closed_loop`](../../DDM/MatrixEnergy.lean#L199) |
| [`DDM.Refresh.gram_certified`](../../DDM/Refresh.lean#L152) | Derivation · An exact Gram identity implies the required block inequality. | [`block_certified`](../../DDM/Refresh.lean#L131) |
| [`DDM.Refresh.dominates`](../../DDM/Refresh.lean#L35) | Derivation · Split the new error into the observed discrepancy and the certified linear approximation error. | [`two_terms`](../../DDM/Refresh.lean#L17) |
| [`DDM.Refresh.transition`](../../DDM/Refresh.lean#L76) | Derivation · Reuse a valid reference on acceptance or compute a fresh exact reaction on rejection. | [`fallback`](../../DDM/MatrixEnergy.lean#L144), [`dominates`](../../DDM/Refresh.lean#L35), [`proposal_eq`](../../DDM/Refresh.lean#L56) |
| [`DDM.Refresh.cached_limit`](../../DDM/Refresh.lean#L101) | Derivation · Induct on reference validity and use the energy estimate on the selected sequence. | [`balance_iff`](../../DDM/Interface.lean#L26), [`wellposed`](../../DDM/Interface.lean#L32), [`converge`](../../DDM/MatrixEnergy.lean#L166), [`transition`](../../DDM/Refresh.lean#L76) |

## Check the weight convention with exact arithmetic

The following regression test uses 15 interior cuts. For a unit trace error, the left derivative is $1/\alpha$. Extending the matched derivative from the fixed right endpoint gives a returned trace of $-(1-\alpha)/\alpha$. The test compares that construction to the two-stiffness multiplier and checks both endpoints of the convergence interval. As a negative control it feeds the old-trace optimum into the new-trace slot. That mistake is invisible at the midpoint but misses one-step convergence at all 14 other cuts, with five cases failing even strict decay.

The second test uses 36 bands of positive flux-symbol ratios in both orientations. The third compares 36 Robin bands with exact square endpoints. These are finite regression tests of the substitutions. The universal statements are the Lean results linked above.

```python
from fractions import Fraction as Q

wrong, unstable = 0, 0
for i in range(1, 16):
    alpha = Q(i, 16)
    D, N = 1 / alpha, 1 / (1 - alpha)
    returned = -(1 - alpha) / alpha

    def update(w):
        return (1 - w) + w * returned

    theta = 1 - alpha
    assert alpha == N / (D + N) and update(1 - theta) == 0
    assert update(0) == 1 and update(2 * alpha) == -1
    for j in range(33):
        w = Q(j, 16)
        assert update(w) == 1 - w * (D + N) / N
        assert (abs(update(w)) < 1) == (0 < w < 2 * alpha)
    wrong += update(theta) != 0
    unstable += abs(update(theta)) >= 1
assert (wrong, unstable) == (14, 5)

bands = 0
for i in range(1, 9):
    for j in range(i, 9):
        bands += 1
        f, h = Q(i, 4), Q(j, 4)
        for lo, hi in [(f, h), (1 / h, 1 / f)]:
            a, b = 1 + lo, 1 + hi
            g = 2 / (a + b)
            assert g == 2 / (2 + lo + hi)
            assert 1 - g * a == g * b - 1 == (b - a) / (b + a)
        a, b, p = Q(i * i), Q(j * j), Q(i * j)
        assert p**2 == a * b
        assert (p - a) / (p + a) == (b - p) / (b + p)
assert bands == 36
print(wrong, unstable, bands)
```

## Check the tables

Run this block from the repository root with Python 3. It compares theorem identities, source locations and proof inputs with the checked exports. It cannot determine whether a paper has been interpreted correctly. For a fresh export see [verification](../../Verification/README.md).

```python
from pathlib import Path
from collections import Counter
import csv
import json


with Path("Verification/Proofs.csv").open(encoding="utf8", newline="") as f:
    core = {r["id"]: r for r in csv.DictReader(f) if r["source"].startswith("DDM/")}
graph = json.loads(Path("Verification/dependency_graph.json").read_bytes())
proofs = {k for k, r in core.items() if r["source_status"] == "core_background"}
seen, roles = set(), Counter()
edges = 0

def link(k, full):
    row = core[k]
    label = k if full else k.split(".")[-1]
    return f"[`{label}`](../{row['source']}#L{row['line']})"

page = Path("docs/Blueprint/Origins.md").read_text(encoding="utf8")
for line in page.splitlines():
    if not line.startswith("| [`"):
        continue
    theorem, role, inputs = line[2:-2].split(" | ")
    k = theorem.split("`")[1]
    assert k in proofs and k not in seen and theorem == link(k, True)
    seen.add(k)
    roles[role.split(" · ")[0]] += 1
    refs = sorted(e["source"] for e in graph["edges"]
                  if e["target"] == k and e["kind"] == "formal_proof"
                  and e["source"] in core and e["source"] != k)
    assert inputs == (", ".join(link(j, False) for j in refs) or "—"), k
    edges += len(refs)
assert seen == proofs and len(seen) == 76 and edges == 77
assert roles == {'Comparison': 7, 'Derivation': 56, 'Example': 13}
print(len(seen), dict(roles), edges)
```
