# Finite families and common trace coordinates

## Overlapping corrections

Let $I$ be a nonempty finite index set with $m$ elements. Assume orthogonal projections $P_i$ and a decomposition $x=\sum_i u_i$ with $u_i\in V_i$ and $`\sum_i\|u_i\|^2\le C\|x\|^2`$, $C\ge1$. Summing the local square estimates gives $`B(x)=\sum_i\|P_ix\|^2\ge\|x\|^2/C`$.

For $s=\sum_i f_i$, expand $`\sum_i\|s-mf_i\|^2\ge0`$ to obtain $`\|s\|^2\le m\sum_i\|f_i\|^2`$. Set $f_i=P_ix$ and use $`\langle x,f_i\rangle=\|f_i\|^2`$. The averaged additive step $x^+=x-\frac1m\sum_iP_ix$ has squared norm factor at most $1-1/(Cm)$.

For a sequential sweep use an ordered list of length $k$ covering the $m$ indices. Repetitions are allowed. The total drop $\Delta$ is the sum of the squared corrections at the steps where they occur. For every index, $`\|P_i x\|^2\le k\Delta`$. Prove this by induction on the list. Use the projection energy identity at its head. In the tail, nonexpansiveness gives a bound $p+q$ with $p$ the first projection length and $q$ the projection length on the remainder. If $q^2\le nR$ and $n>0$, expand $(np-q)^2\ge0$ to obtain $(p+q)^2\le(n+1)(p^2+R)$. Take $n=k-1$ and the tail drop $R$. Summing over all indices gives
```math
\|x^+\|^2\le(1-1/(Cmk))\|x\|^2.
```
[Many.lean](../../DDM/Many.lean) proves these sufficient bounds. The [exact-correction Xu–Zikatanov formula](XZ.md) gives a sharp characterization. Uniformity across meshes requires a further bound on the splitting cost.

## Nonoverlapping assembly

One reference subdomain has a positive definite condensed stiffness $N$. Other contributions $D_i$ are positive semidefinite in common coordinates, with loads $c_i$. Then $D=\sum_iD_i\succeq0$, $c=\sum_i c_i$ and $\sum_i(D_ix-c_i)=Dx-c$. Apply well-posedness and the [matrix criterion](MatrixEnergy.md) to this assembled pair. [Assembly.lean](../../DDM/Assembly.lean) assumes the coordinate maps have already been supplied. Floating subdomains may need extra nullspace constraints.
