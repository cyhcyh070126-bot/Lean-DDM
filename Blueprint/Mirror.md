# Vertex constraints on two reflected P1 meshes

Take two unit squares joined along a vertical side. Reflect the mesh through this side. Set zero values on the two far vertical sides and leave the horizontal sides free. Divide each square into $n^2$ squares and cut every small square into two right triangles. Local numbering starts at the common edge. Coefficients $a,b$ are positive constants on the respective halves.

Use four leg differences per square. The P1 energy on one right triangle is half the sum of its two squared differences. A common factor two in both forms cancels in preconditioning. Prove injectivity by following horizontal edges to the far boundary. The range of the difference map carries the Euclidean energy product.

Restrict the trace to the orthogonal complement of its kernel. Bijectivity gives harmonic extension and the minimum energy property. Repeat the construction with the two endpoint evaluations on harmonic fields. Their common kernel $D$ consists of corner-free modes. Its orthogonal complement provides the two coarse functions. Prove that the trace and endpoints are onto, including the existence of a nonzero mode in $D$ for $n\ge 2$.

Pair independent local harmonic fields with equal endpoints. A partial solve has one coarse component and two independent fine components. Test its variational equation against every admissible pair. For an averaging weight $t$, show that averaging this solution acts by one on the coarse space and by

```math
\gamma=(a+b)\left(\frac{t^2}{a}+\frac{(1-t)^2}{b}\right)
```

on the fine space. Prove both extrema are attained. The resulting spectral condition number is independent of $n$ for fixed $a,b,t$. This argument uses reflection and proportional local forms. Different triangulations, multi-edge subdomains and floating subdomains require separate estimates.
