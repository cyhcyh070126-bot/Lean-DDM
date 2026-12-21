# Reference fields without a DOI

[Reading guide](Classical.md) · [Identifier checks](Identifiers.md) · [Source snapshot](crossref.json) · [Formal results](ClassicIndex.md)

The 395 rows below are reference fields from 30 citing works. They may include repeated works or non-paper references. The snapshot retains selected structured fields. It omits unstructured citation text. Missing information here can still be present in the original article. No row creates a formal proof dependency or an inferred citation edge.

| Evidence in the snapshot | Fields | Next check |
|---|---:|---|
| Article or volume title | 151 | Match the title, author, date and edition to a primary source. |
| Partial metadata | 76 | Locate the entry in the bibliography of the citing work. |
| Position and source key only | 168 | Recover the original reference text from the cited edition of the source. |

The position is one-based within the Crossref reference array. Printed bibliography labels may differ. Within a section, the citing DOI and position identify one row. The title is transcribed from metadata and does not certify relevance.

## Reproduce the selection

Run in the repository root with Python 3.

```python
from collections import Counter
from pathlib import Path
import json
data = json.loads(Path("References/crossref.json").read_text(encoding="utf-8"))
rows = [r for r in data["citations"] if not r["cited"]]
def status(r):
    if r.get("article-title") or r.get("volume-title"):
        return "title"
    if any(r.get(k) for k in ("author", "year", "journal-title")):
        return "partial"
    return "position"
assert Counter(map(status, rows)) == {"title": 151, "partial": 76, "position": 168}
assert len({r["citing"] for r in rows}) == 30
assert len({(r["citing"], r["position"]) for r in rows}) == len(rows)
```

## By year of the citing work

<details>
<summary>1956 · Begründung des alternierenden Verfahrens durch Orthogonalprojektion (3)</summary>

[Citing work](<https://doi.org/10.1002/zamm.19560360711>) · `10.1002/zamm.19560360711`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | e_1_2_1_2_2 | Title | Schwarz H. A. | — | Über einen Grenzübergang durch alternierendes Verfahren · Vierteljahrsschr. Zürich |
| 2 | e_1_2_1_2_3 | Partial | — | — | Ges. Abh. |
| 4 | e_1_2_1_4_2 | Position | — | — | — |

</details>

<details>
<summary>1965 · Numerical analogs to the Schwarz alternating procedure (4)</summary>

[Citing work](<https://doi.org/10.1007/bf01397683>) · `10.1007/bf01397683`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 2 | CR2 | Partial | E. G. D'jakonov | 1962 | Dokl. Akad. Nauk SSSR |
| 4 | CR4 | Title | G. E. Forsythe | 1960 | Finite Difference Methods for Partial Differential Equations |
| 5 | CR5 | Title | L. V. Kantorovich | 1958 | Approximate Methods of Higher Analysis |
| 6 | CR6 | Position | — | — | — |

</details>

<details>
<summary>1985 · Inner/outer iterative methods and numerical Schwarz algorithms (11)</summary>

[Citing work](<https://doi.org/10.1016/0167-8191%2885%2990003-1>) · `10.1016/0167-8191(85)90003-1`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 3 | 10.1016/0167-8191(85)90003-1_BIB3 | Title | Concus | 1976 | A generalized conjugate gradient method for the numerical solution of elliptic partial differential equations |
| 4 | 10.1016/0167-8191(85)90003-1_BIB4 | Partial | Courant | 1962 | — |
| 5 | 10.1016/0167-8191(85)90003-1_BIB5 | Title | Golub | 1984 | The use of pre-conditioning over irregular regions |
| 6 | 10.1016/0167-8191(85)90003-1_BIB6 | Partial | Kartorovich | 1958 | — |
| 7 | 10.1016/0167-8191(85)90003-1_BIB7 | Title | Kang | 1981 | The Schwarz algorithm · Wuhan University Journal |
| 9 | 10.1016/0167-8191(85)90003-1_BIB9 | Title | Rodrigue | 1982 | An implicit solution of the two-dimensional diffusion equation and vectorization experiments |
| 10 | 10.1016/0167-8191(85)90003-1_BIB10 | Title | Rodrigue | 1984 | A generalization of the numerical Schwarz algorith |
| 11 | 10.1016/0167-8191(85)90003-1_BIB11 | Title | Rodrigue | 1984 | Jacobi splitting and the method of overlapping domains for solving elliptic P.D.E.'s |
| 12 | 10.1016/0167-8191(85)90003-1_BIB12 | Partial | Schwarz | 1890 | — |
| 14 | 10.1016/0167-8191(85)90003-1_BIB14 | Partial | Varga | 1962 | — |
| 15 | 10.1016/0167-8191(85)90003-1_BIB15 | Partial | Young | 1972 | — |

</details>

<details>
<summary>1986 · Iterative Methods for the Solution of Elliptic Problems on Regions Partitioned into Substructures (15)</summary>

[Citing work](<https://doi.org/10.1137/0723075>) · `10.1137/0723075`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | R1 | Position | — | — | — |
| 2 | R2 | Position | — | — | — |
| 5 | R5 | Position | — | — | — |
| 14 | R14 | Title | George J. Alan | 1981 | Computer solution of large sparse positive definite systems |
| 15 | R15 | Position | — | — | — |
| 16 | R16 | Title | Golub Gene H. | 1984 | Computing methods in applied sciences and engineering, VI (Versailles, 1983) |
| 17 | R17 | Title | Grisvard P. | 1985 | Elliptic problems in nonsmooth domains |
| 20 | R20 | Title | Lions J. L. | 1972 | Non-homogeneous boundary value problems and applications. Vol. I |
| 22 | R22 | Title | Luenberger D. G. | 1973 | Introduction to Linear and Nonlinear Programming |
| 23 | R23 | Partial | Nečas J. | 1964 | Rev. Roumaine Math. Pures Appl. |
| 29 | R29 | Title | Przemieniecki J. S. | 1968 | Theory of Matrix Structural Analysis |
| 31 | R31 | Title | Stein Elias M. | 1970 | Singular integrals and differentiability properties of functions |
| 33 | R33 | Title | Strang Gilbert | 1973 | An analysis of the finite element method |
| 34 | R34 | Title | Widlund Olof B. | 1984 | Computing methods in applied sciences and engineering, VI (Versailles, 1983) |
| 35 | R35 | Position | — | — | — |

</details>

<details>
<summary>1987 · Domain decomposition algorithms for spectral methods (14)</summary>

[Citing work](<https://doi.org/10.1007/bf02679107>) · `10.1007/bf02679107`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 2 | BF02679107_CR2 | Position | — | — | — |
| 3 | BF02679107_CR3 | Position | — | — | — |
| 6 | BF02679107_CR6 | Title | Hilbert Courant | 1962 | Methods of Mathematical Physics |
| 7 | BF02679107_CR7 | Title | Davis-Rabinovitz | 1975 | Methods of Numerical Integration |
| 8 | BF02679107_CR8 | Position | — | — | — |
| 9 | BF02679107_CR9 | Position | — | — | — |
| 12 | BF02679107_CR12 | Title | L. V. Kantarovich | 1958 | Approximate Methods of Higher Analysis |
| 13 | BF02679107_CR13 | Title | Y. A. Kuznetsov | 1972 | Solution of the Helmholtz Equation by the Method of Fictitious Domains, Computational method of linera algebra |
| 14 | BF02679107_CR14 | Position | — | — | — |
| 16 | BF02679107_CR16 | Position | — | — | — |
| 20 | BF02679107_CR20 | Title | H. A. Schwarz | 1980 | Gesammelte Mathematische Abhandhungen |
| 22 | BF02679107_CR22 | Position | — | — | — |
| 23 | BF02679107_CR23 | Title | Y. S. Wong | 1969 | Numerical Methods in Thermal Problem |
| 24 | BF02679107_CR24 | Partial | Y. S. Wong | 1980 | Linear Algebra Appl. |

</details>

<details>
<summary>1988 · The Schwarz Algorithm for Spectral Methods (12)</summary>

[Citing work](<https://doi.org/10.1137/0725003>) · `10.1137/0725003`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 3 | R3 | Title | Courant R. | 1962 | Methods of Mathematical Physics, Vol. 2 |
| 6 | R6 | Title | Davis Philip J. | 1975 | Methods of numerical integration |
| 7 | R7 | Position | — | — | — |
| 11 | R11 | Title | Jackson D. | 1930 | The Theory of Approximation |
| 12 | R12 | Partial | Kang Li Shan | 1981 | Wuhan Daxue Xuebao |
| 13 | R13 | Title | Kantorovich L. V. | 1958 | Approximate methods of higher analysis |
| 14 | R14 | Partial | Kuznetsov J. A. | 1972 | Akad. Nauk SSSR Novosibirsk |
| 16 | R16 | Position | — | — | — |
| 20 | R20 | Position | — | — | — |
| 22 | R22 | Title | Morchoisne Y. | 1984 | Spectral methods for partial differential equations (Hampton, Va., 1982) |
| 23 | R23 | Position | — | — | — |
| 27 | R27 | Title | Rodrigue Garry | 1984 | Computing methods in applied sciences and engineering, VI (Versailles, 1983) |

</details>

<details>
<summary>1988 · An Iterative Procedure with Interface Relaxation for Domain Decomposition Methods (3)</summary>

[Citing work](<https://doi.org/10.1137/0725069>) · `10.1137/0725069`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 5 | R5 | Title | Davis P. | 1984 | Methods of numerical integration |
| 8 | R8 | Title | Lions J. L. | 1972 | Nonhomogeneous Boundary-Value Problems and Applications, Vol. I |
| 11 | R11 | Position | — | — | — |

</details>

<details>
<summary>1989 · To Overlap or Not to Overlap: A Note on a Domain Decomposition Method for Elliptic Problems (14)</summary>

[Citing work](<https://doi.org/10.1137/0910063>) · `10.1137/0910063`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | R1 | Title | Bjørstad Petter E. | 1989 | Domain decomposition methods (Los Angeles, CA, 1988) |
| 2 | R2 | Position | — | — | — |
| 9 | R9 | Title | Chan T. | 1989 | Domain decomposition methods |
| 10 | R10 | Position | — | — | — |
| 14 | R14 | Title | Dryja Maksymilian | 1989 | Domain decomposition methods (Los Angeles, CA, 1988) |
| 15 | R15 | Position | — | — | — |
| 16 | R16 | Title | Dryja M. | 1986 | Optimal Algorithms |
| 17 | R17 | Position | — | — | — |
| 18 | R18 | Title | Glowinski R. | 1988 | First International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 19 | R19 | Title | Lions P. L. | 1988 | First International Symposium on Domain Decomposition Methods for Partial Differential Equations (Paris, 1987) |
| 20 | R20 | Title | Lions P. L. | 1989 | Domain Decomposition Methods |
| 22 | R22 | Partial | Sobolev S. L. | 1936 | Dokl. Akad. Nauk, USSR |
| 24 | R24 | Title | Widlund Olof B. | 1984 | Computing methods in applied sciences and engineering, VI (Versailles, 1983) |
| 25 | R25 | Position | — | — | — |

</details>

<details>
<summary>1991 · A method of finite element tearing and interconnecting and its parallel solution algorithm (10)</summary>

[Citing work](<https://doi.org/10.1002/nme.1620320604>) · `10.1002/nme.1620320604`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 2 | e_1_2_1_3_2 | Title | Nour‐Omid B. | 1987 | Parallel Computations and Their Impact on Mechanics |
| 4 | e_1_2_1_5_2 | Position | — | — | — |
| 6 | e_1_2_1_7_2 | Title | Roux F. X. | 1989 | Proc. Second Int. Conf. on Domain Decomposition Methods |
| 8 | e_1_2_1_9_2 | Title | Pian T. H. H. | 1972 | The Mathematical Foundation of the Finite Element Method with Applications to Partial Differential Equations, Part II |
| 9 | e_1_2_1_10_2 | Title | Dihn Q. V. | 1984 | Elliptic Problem Solvers II |
| 10 | e_1_2_1_11_2 | Position | — | — | — |
| 11 | e_1_2_1_12_2 | Title | Fletcher R. | 1981 | Constrained Optimization |
| 12 | e_1_2_1_13_2 | Title | Gill P. E. | 1974 | Numerical Methods for Constrained Optimization |
| 16 | e_1_2_1_17_2 | Title | Farhat C. | — | Computational Structural Mechanics and Multidisciplinary Optimization |
| 18 | e_1_2_1_19_2 | Position | — | — | — |

</details>

<details>
<summary>1992 · Iterative Methods by Space Decomposition and Subspace Correction (25)</summary>

[Citing work](<https://doi.org/10.1137/1034116>) · `10.1137/1034116`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 3 | R3 | Partial | Bakhvalov N. | 1966 | Zh. Vychisl. Mat. i Mat. Fiz. |
| 4 | R4 | Position | — | — | — |
| 17 | R17 | Partial | Bramble J. | 1991 | Math. Comp. |
| 18 | R18 | Position | — | — | — |
| 22 | R22 | Position | — | — | — |
| 24 | R24 | Title | Dryja M. | 1990 | Third International Symposium on Domain Decomposition Methods for Partial Differential Equations (Houston, TX, 1989) |
| 25 | R25 | Position | — | — | — |
| 27 | R27 | Title | Golub G. | 1983 | Matrix computations |
| 30 | R30 | Title | Hageman L. | 1981 | Applied iterative methods |
| 33 | R33 | Position | — | — | — |
| 35 | R35 | Position | — | — | — |
| 36 | R36 | Partial | Matsokin A. M. | 1985 | Soviet Math. |
| 40 | R40 | Position | — | — | — |
| 41 | R41 | Position | — | — | — |
| 43 | R43 | Position | — | — | — |
| 45 | R45 | Position | — | — | — |
| 46 | R46 | Title | Tong C. | 1990 | Multilevel filtering elliptic preconditioners: extensions to more general elliptic problems |
| 47 | R47 | Title | Varga R. | 1962 | Matrix iterative analysis |
| 48 | R48 | Position | — | — | — |
| 49 | R49 | Position | — | — | — |
| 50 | R50 | Partial | Xu Jinchao | 1991 | Math. Comp. |
| 51 | R51 | Position | — | — | — |
| 53 | R53 | Position | — | — | — |
| 55 | R55 | Position | — | — | — |
| 58 | R58 | Position | — | — | — |

</details>

<details>
<summary>1997 · Schwarz Methods: To Symmetrize or Not to Symmetrize (8)</summary>

[Citing work](<https://doi.org/10.1137/s0036142994275743>) · `10.1137/s0036142994275743`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | R1 | Position | — | — | — |
| 9 | R9 | Position | — | — | — |
| 14 | R14 | Position | — | — | — |
| 15 | R15 | Position | — | — | — |
| 16 | R16 | Position | — | — | — |
| 18 | R18 | Title | Kreyszig Erwin | 1989 | Introductory functional analysis with applications |
| 20 | R20 | Position | — | — | — |
| 22 | R22 | Position | — | — | — |

</details>

<details>
<summary>1998 · A Schwarz auditive method with high order interface conditions and nonoverlapping subdomains (10)</summary>

[Citing work](<https://doi.org/10.1051/m2an/1998320101071>) · `10.1051/m2an/1998320101071`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | R1 | Position | — | — | — |
| 2 | R2 | Position | — | — | — |
| 3 | R3 | Position | — | — | — |
| 4 | R4 | Position | — | — | — |
| 5 | R5 | Position | — | — | — |
| 6 | R6 | Position | — | — | — |
| 7 | R7 | Position | — | — | — |
| 8 | R8 | Position | — | — | — |
| 9 | R9 | Position | — | — | — |
| 10 | R10 | Position | — | — | — |

</details>

<details>
<summary>1999 · A Restricted Additive Schwarz Preconditioner for General Sparse Linear Systems (6)</summary>

[Citing work](<https://doi.org/10.1137/s106482759732678x>) · `10.1137/s106482759732678x`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | R1 | Position | — | — | — |
| 4 | R4 | Position | — | — | — |
| 11 | R11 | Position | — | — | — |
| 13 | R13 | Position | — | — | — |
| 14 | R14 | Position | — | — | — |
| 16 | R16 | Position | — | — | — |

</details>

<details>
<summary>2002 · The method of alternating projections and the method of subspace corrections in Hilbert space (21)</summary>

[Citing work](<https://doi.org/10.1090/s0894-0347-02-00398-3>) · `10.1090/s0894-0347-02-00398-3`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | 1 | Title | Hebroni, P. | 1939 | Sur les inverses des éléments dérivables dans un anneau abstrait · C. R. Acad. Sci. Paris |
| 2 | 2 | Title | Babuška, Ivo | 1972 | Survey lectures on the mathematical foundations of the finite element method |
| 4 | 4 | Position | — | — | — |
| 8 | 8 | Title | Bramble, James H. | 1993 | Multigrid methods |
| 13 | 13 | Title | Bramble, James H. | 2000 | The analysis of multigrid methods |
| 14 | 14 | Title | Brezzi, F. | 1974 | On the existence, uniqueness and approximation of saddle-point problems arising from Lagrangian multipliers · Rev. Française Automat. Informat. Recherche Opérationnelle Sér. Rouge · [NUMDAM, pp. 129–151](https://www.numdam.org/item/M2AN_1974__8_2_129_0/) |
| 15 | 15 | Title | Deutsch, Frank | 1983 | Applications of von Neumann’s alternating projections algorithm |
| 16 | 16 | Title | Deutsch, Frank | 1983 | von Neumann’s alternating method: the rate of convergence |
| 17 | 17 | Title | Deutsch, Frank | 1985 | Rate of convergence of the method of alternating projections |
| 18 | 18 | Title | Deutsch, Frank | 1992 | The method of alternating orthogonal projections |
| 19 | 19 | Title | Dryja, Maksymilian | 1990 | Towards a unified theory of domain decomposition algorithms for elliptic problems |
| 20 | 20 | Title | Dryja, Maksymilian | 1991 | Multilevel additive methods for elliptic finite element problems |
| 21 | 21 | Title | Gilbert, J. | 1987 | Multigrid methods and the alternating algorithm |
| 26 | 26 | Title | Halperin, Israel | 1962 | The product of projection operators · Acta Sci. Math. (Szeged) |
| 28 | 28 | Position | — | — | — |
| 29 | 29 | Title | Smith, Barry F. | 1996 | Domain decomposition |
| 30 | 30 | Title | Trottenberg, U. | 2001 | Multigrid |
| 33 | 33 | Title | Widlund, Olof B. | 1992 | Some Schwarz methods for symmetric and nonsymmetric elliptic problems |
| 34 | 34 | Position | — | — | — |
| 36 | 36 | Title | Xu, Jinchao | 1997 | An introduction to multilevel methods |
| 37 | 37 | Position | — | — | — |

</details>

<details>
<summary>2003 · An Optimal Parallel Nonoverlapping Domain Decomposition Iterative Procedure (10)</summary>

[Citing work](<https://doi.org/10.1137/s0036142902401281>) · `10.1137/s0036142902401281`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | R1 | Position | — | — | — |
| 6 | R6 | Partial | Crouzeix M. | 1973 | Rev. Française Automat. Informat. Recherche Opérationnelle Sér. Rouge |
| 8 | R8 | Position | — | — | — |
| 10 | R10 | Position | — | — | — |
| 14 | R14 | Position | — | — | — |
| 15 | R15 | Title | Grisvard P. | 1992 | Singularities in boundary value problems |
| 16 | R16 | Partial | Han Hou | 1984 | J. Comput. Math. |
| 18 | R18 | Position | — | — | — |
| 19 | R19 | Position | — | — | — |
| 21 | R21 | Position | — | — | — |

</details>

<details>
<summary>2003 · A Preconditioner for Substructuring Based on Constrained Energy Minimization (10)</summary>

[Citing work](<https://doi.org/10.1137/s1064827502412887>) · `10.1137/s1064827502412887`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | R1 | Title | Przemieniecki J. | 1985 | Theory of matrix structural analysis |
| 3 | R3 | Position | — | — | — |
| 8 | R8 | Title | Smith Barry | 1996 | Domain decomposition |
| 9 | R9 | Position | — | — | — |
| 10 | R10 | Position | — | — | — |
| 11 | R10 | Position | — | — | — |
| 12 | R11 | Position | — | — | — |
| 14 | R13 | Title | Golub Gene | 1989 | Matrix computations |
| 15 | R14 | Position | — | — | — |
| 16 | R14 | Position | — | — | — |

</details>

<details>
<summary>2004 · Projection and proximal point methods: convergence results and counterexamples (28)</summary>

[Citing work](<https://doi.org/10.1016/j.na.2003.10.010>) · `10.1016/j.na.2003.10.010`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 2 | 10.1016/j.na.2003.10.010_BIB2 | Position | — | — | — |
| 3 | 10.1016/j.na.2003.10.010_BIB3 | Title | Baillon | 1978 | On the asymptotic behavior of nonexpansive mappings and semigroups in Banach spaces · Houston J. Math. |
| 4 | 10.1016/j.na.2003.10.010_BIB4 | Position | — | — | — |
| 5 | 10.1016/j.na.2003.10.010_BIB5 | Title | Bauschke | 2001 | Projection algorithms: results and open problems |
| 9 | 10.1016/j.na.2003.10.010_BIB9 | Title | Bauschke | 1997 | The method of cyclic projections for closed convex sets in Hilbert space |
| 10 | 10.1016/j.na.2003.10.010_BIB10 | Position | — | — | — |
| 12 | 10.1016/j.na.2003.10.010_BIB12 | Title | Bauschke | 2000 | Fejér monotonicity and weak convergence of an accelerated method of projections |
| 15 | 10.1016/j.na.2003.10.010_BIB15 | Title | Bregman | 1965 | The method of successive projection for finding a common point of convex sets · Sov. Math. Dokl. |
| 16 | 10.1016/j.na.2003.10.010_BIB16 | Partial | Brézis | 1973 | — |
| 18 | 10.1016/j.na.2003.10.010_BIB18 | Title | Bruck | 1977 | Nonexpansive projections and resolvents of accretive operators in Banach spaces · Houston J. Math. |
| 19 | 10.1016/j.na.2003.10.010_BIB19 | Position | — | — | — |
| 20 | 10.1016/j.na.2003.10.010_BIB20 | Title | Censor | 2001 | On sequential and parallel projection algorithms for feasibility and optimization |
| 21 | 10.1016/j.na.2003.10.010_BIB21 | Title | Censor | 2001 | Averaging strings of sequential iterations for convex feasibility problems |
| 23 | 10.1016/j.na.2003.10.010_BIB23 | Partial | Censor | 1997 | — |
| 24 | 10.1016/j.na.2003.10.010_BIB24 | Position | — | — | — |
| 26 | 10.1016/j.na.2003.10.010_BIB26 | Title | Crombez | 2002 | Finding common fixed points of strict paracontractions by averaging strings of sequential iterations · J. Nonlinear and Convex Anal. |
| 27 | 10.1016/j.na.2003.10.010_BIB27 | Partial | Deutsch | 2001 | — |
| 30 | 10.1016/j.na.2003.10.010_BIB30 | Partial | Goebel | 1990 | — |
| 31 | 10.1016/j.na.2003.10.010_BIB31 | Partial | Goebel | 1984 | — |
| 34 | 10.1016/j.na.2003.10.010_BIB34 | Position | — | — | — |
| 36 | 10.1016/j.na.2003.10.010_BIB36 | Title | Kuczumow | 2001 | Fixed points of holomorphic mappings: a metric approach |
| 37 | 10.1016/j.na.2003.10.010_BIB37 | Title | Kuzcumow | 1988 | Extensions of nonexpansive mappings in the Hilbert ball with the hyperbolic metric II · Commentat. Math. Univ. Carolin. |
| 38 | 10.1016/j.na.2003.10.010_BIB38 | Title | Martinet | 1970 | Régularisation d'inéquations variationnelles par approximations successives · Rev. Fr. d'Informatique Recherche Opér. |
| 47 | 10.1016/j.na.2003.10.010_BIB47 | Title | Reich | 1993 | The alternating algorithm of von Neumann in the Hilbert ball · Dynamic Systems Appl. |
| 51 | 10.1016/j.na.2003.10.010_BIB51 | Partial | von Neumann | 1950 | — |
| 53 | 10.1016/j.na.2003.10.010_BIB53 | Title | Yamada | 2001 | The hybrid steepest descent method for the variational inequality problem over the intersection of fixed points sets of nonexpansive mappings |
| 54 | 10.1016/j.na.2003.10.010_BIB54 | Partial | Zălinescu | 2002 | — |
| 55 | 10.1016/j.na.2003.10.010_BIB55 | Title | Zarantonello | 1971 | Projections on convex sets in Hilbert space and spectral theory |

</details>

<details>
<summary>2006 · Optimized Schwarz Methods (19)</summary>

[Citing work](<https://doi.org/10.1137/s0036142903425409>) · `10.1137/s0036142903425409`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 2 | R2 | Position | — | — | — |
| 5 | R5 | Partial | Charton Philippe | 1991 | C. R. Acad. Sci. Paris Sér. I Math. |
| 8 | R8 | Partial | Després Bruno | 1990 | C. R. Acad. Sci. Paris Sér. I Math. |
| 9 | R9 | Position | — | — | — |
| 12 | R12 | Position | — | — | — |
| 14 | R14 | Position | — | — | — |
| 15 | R15 | Position | — | — | — |
| 18 | R18 | Position | — | — | — |
| 19 | R19 | Position | — | — | — |
| 21 | R21 | Position | — | — | — |
| 25 | R25 | Position | — | — | — |
| 26 | R26 | Position | — | — | — |
| 27 | R27 | Position | — | — | — |
| 29 | R29 | Position | — | — | — |
| 30 | R30 | Position | — | — | — |
| 31 | R31 | Position | — | — | — |
| 34 | R34 | Position | — | — | — |
| 36 | R36 | Partial | Schwarz H. A. | 1870 | Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich |
| 37 | R37 | Position | — | — | — |

</details>

<details>
<summary>2008 · Fixed-point fluid–structure interaction solvers with dynamic relaxation (10)</summary>

[Citing work](<https://doi.org/10.1007/s00466-008-0255-5>) · `10.1007/s00466-008-0255-5`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 4 | 255_CR4 | Partial | J Chung | 1993 | J Appl Math |
| 5 | 255_CR5 | Position | — | — | — |
| 8 | 255_CR8 | Title | C Farhat | 2004 | Encyclopedia of Computational mechanics, vol 3, chap. 13 |
| 11 | 255_CR11 | Position | — | — | — |
| 17 | 255_CR17 | Title | GH Golub | 1996 | Matrix computations |
| 27 | 255_CR27 | Position | — | — | — |
| 37 | 255_CR37 | Partial | J Vierendeels | 2005 | AIAA Fluid Dyn Conf Exhib |
| 38 | 255_CR38 | Position | — | — | — |
| 39 | 255_CR39 | Title | WA Wall | 2006 | Fluid–structure interaction: modelling, simulation, optimisation, LNCSE |
| 40 | 255_CR40 | Position | — | — | — |

</details>

<details>
<summary>2009 · The Quasi-Newton Least Squares Method: A New and Fast Secant Method Analyzed for Linear Systems (7)</summary>

[Citing work](<https://doi.org/10.1137/070710469>) · `10.1137/070710469`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 7 | R7 | Position | — | — | — |
| 9 | R9 | Position | — | — | — |
| 10 | R10 | Position | — | — | — |
| 19 | R19 | Partial | Martinez J.M. | 1993 | Comput. Appl. Math. |
| 21 | R21 | Position | — | — | — |
| 26 | R26 | Position | — | — | — |
| 27 | R27 | Position | — | — | — |

</details>

<details>
<summary>2010 · Performance of partitioned procedures in fluid–structure interaction (9)</summary>

[Citing work](<https://doi.org/10.1016/j.compstruc.2009.12.006>) · `10.1016/j.compstruc.2009.12.006`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 3 | 10.1016/j.compstruc.2009.12.006_bib3 | Position | — | — | — |
| 6 | 10.1016/j.compstruc.2009.12.006_bib6 | Position | — | — | — |
| 9 | 10.1016/j.compstruc.2009.12.006_bib9 | Position | — | — | — |
| 20 | 10.1016/j.compstruc.2009.12.006_bib20 | Title | Hron | 2006 | A monolithic FEM/Multigrid Solver for ALE formulation of fluid–structure interaction with application in biomechanics |
| 28 | 10.1016/j.compstruc.2009.12.006_bib28 | Position | — | — | — |
| 36 | 10.1016/j.compstruc.2009.12.006_bib36 | Title | Vierendeels | 2006 | Implicit coupling of partitioned fluid–structure interaction solvers using reduced-order models |
| 41 | 10.1016/j.compstruc.2009.12.006_bib41 | Title | Turek | 2006 | Proposal for numerical benchmarking of fluid–structure interaction between an elastic object and laminar incompressible flow |
| 47 | 10.1016/j.compstruc.2009.12.006_bib47 | Partial | Golub | 1996 | — |
| 52 | 10.1016/j.compstruc.2009.12.006_bib52 | Position | — | — | — |

</details>

<details>
<summary>2010 · On the Similarities Between the Quasi-Newton Inverse Least Squares Method and GMRes (5)</summary>

[Citing work](<https://doi.org/10.1137/090750354>) · `10.1137/090750354`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 2 | R2 | Position | — | — | — |
| 7 | R7 | Position | — | — | — |
| 10 | R10 | Position | — | — | — |
| 11 | R11 | Position | — | — | — |
| 12 | R12 | Position | — | — | — |

</details>

<details>
<summary>2014 · The Origins of the Alternating Schwarz Method (17)</summary>

[Citing work](<https://doi.org/10.1007/978-3-319-05789-7_46>) · `10.1007/978-3-319-05789-7_46`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | 46_CR1 | Position | — | — | — |
| 2 | 46_CR2 | Position | — | — | — |
| 3 | 46_CR3 | Position | — | — | — |
| 4 | 46_CR4 | Partial | M.J. Gander | 2008 | ETNA |
| 5 | 46_CR5 | Partial | M.J. Gander | 2012 | Galerkin to modern computing. SIAM Rev. |
| 7 | 46_CR7 | Partial | D. Hilbert | 1904 | Über das Dirichletsche Prinzip. Math. Ann. |
| 8 | 46_CR8 | Position | — | — | — |
| 9 | 46_CR9 | Position | — | — | — |
| 10 | 46_CR10 | Title | P.-L. Lions | 1988 | First International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 11 | 46_CR11 | Title | P.-L. Lions | 1989 | Domain Decomposition Methods |
| 12 | 46_CR12 | Title | P.-L. Lions | 1990 | Third International Symposium on Domain Decomposition Methods for Partial Differential Equations, Houston, TX, 20–22 March 1989 |
| 13 | 46_CR13 | Partial | S.G. Mikhlin | 1951 | Dokl. Akad. Nauk SSSR |
| 16 | 46_CR16 | Title | R. Remmert | 1991 | Funktionentheorie |
| 17 | 46_CR17 | Position | — | — | — |
| 18 | 46_CR18 | Partial | H.A. Schwarz | 1870 | Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich |
| 19 | 46_CR19 | Position | — | — | — |
| 20 | 46_CR20 | Partial | G. Wanner | 2010 | Newton and numerical analysis. Acta Numer. |

</details>

<details>
<summary>2017 · Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains: Part I (5)</summary>

[Citing work](<https://doi.org/10.1137/16m1065215>) · `10.1137/16m1065215`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 5 | atypb5 | Title | Deo N. | 1974 | Graph Theory with Applications to Engineering and Computer Science |
| 8 | atypb8 | Partial | Gander M. J. | 2008 | Electron. Trans. Numer. Anal. |
| 11 | atypb11 | Title | Gantmacher F. | 1959 | The Theory of Matrices |
| 19 | atypb19 | Title | Lions P.-L. | 1987 | Proceedings of the First International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 23 | atypb23 | Title | Petersen K. B. | 2012 | The Matrix Cookbook |

</details>

<details>
<summary>2018 · Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-sized Subdomains: Part II (9)</summary>

[Citing work](<https://doi.org/10.1137/17m1115885>) · `10.1137/17m1115885`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | atypb1 | Title | Armitage D. | 2000 | Classical Potential Theory |
| 9 | atypb9 | Title | Evans L. C. | 2002 | Grad. Stud. Math. |
| 14 | atypb14 | Title | Gander M. J. | 2016 | Analysis of Schwarz Methods for a Hybridizable Discontinuous Galerkin Discretization: The Many Subdomain Case, preprint, arXiv:1603.04073 |
| 20 | atypb20 | Title | Gilbarg D. | 1983 | Grundlehren Math. Wiss. |
| 22 | atypb22 | Title | Henrici P. | 1988 | Applied and Computational Complex Analysis, Volume 1: Power Series Integration Conformal Mapping Location of Zero |
| 25 | atypb25 | Title | Lions P.-L. | 1988 | Proceedings of the First International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 26 | atypb26 | Title | Lions P.-L. | 1989 | Proceedings of the Second International Conference on Domain Decomposition Methods |
| 30 | atypb30 | Title | Olver P. J. | 2016 | Lecture notes |
| 31 | atypb31 | Title | Peloso M. M. | 2012 | Appunti per il corso di Argomenti Avanzati di Analisi Complessa |

</details>

<details>
<summary>2020 · A multi-vector interface quasi-Newton method with linear complexity for partitioned fluid–structure interaction (20)</summary>

[Citing work](<https://doi.org/10.1016/j.cma.2019.112810>) · `10.1016/j.cma.2019.112810`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | 10.1016/j.cma.2019.112810_b1 | Partial | Förster | 2007 | — |
| 5 | 10.1016/j.cma.2019.112810_b5 | Partial | Gatzhammer | 2014 | — |
| 9 | 10.1016/j.cma.2019.112810_b9 | Partial | Van Brummelen | 2005 | — |
| 12 | 10.1016/j.cma.2019.112810_b12 | Position | — | — | — |
| 16 | 10.1016/j.cma.2019.112810_b16 | Partial | Yibin | 2001 | — |
| 17 | 10.1016/j.cma.2019.112810_b17 | Partial | Bathe | 1996 | — |
| 18 | 10.1016/j.cma.2019.112810_b18 | Partial | Hosters | 2018 | — |
| 19 | 10.1016/j.cma.2019.112810_b19 | Partial | Braun | 2007 | — |
| 21 | 10.1016/j.cma.2019.112810_b21 | Partial | Pauli | 2016 | — |
| 22 | 10.1016/j.cma.2019.112810_b22 | Partial | Donea | 2003 | — |
| 27 | 10.1016/j.cma.2019.112810_b27 | Partial | Cottrell | 2009 | — |
| 31 | 10.1016/j.cma.2019.112810_b31 | Partial | Piegl | 2012 | — |
| 33 | 10.1016/j.cma.2019.112810_b33 | Partial | Dornisch | 2015 | — |
| 39 | 10.1016/j.cma.2019.112810_b39 | Partial | Uekermann | 2016 | — |
| 40 | 10.1016/j.cma.2019.112810_b40 | Title | Bogaers | 2012 | Strongly coupled partitioned FSI using proper orthogonal decomposition |
| 41 | 10.1016/j.cma.2019.112810_b41 | Partial | Golub | 2012 | — |
| 42 | 10.1016/j.cma.2019.112810_b42 | Partial | Scheufele | 2018 | — |
| 43 | 10.1016/j.cma.2019.112810_b43 | Title | Farmaga | 2011 | Evaluation of computational complexity of finite element analysis |
| 44 | 10.1016/j.cma.2019.112810_b44 | Title | Graham | 2006 | A nodal Jacobian inverse solver for reduced complexity EIT reconstructions · Int. J. Inf. Syst. Sci. |
| 45 | 10.1016/j.cma.2019.112810_b45 | Title | Zhou | 2013 | A linear complexity direct finite element solver for large-scale 3-d electromagnetic analysis |

</details>

<details>
<summary>2022 · Cross-points in the Dirichlet-Neumann method I: well-posedness and convergence issues (17)</summary>

[Citing work](<https://doi.org/10.1007/s11075-022-01445-1>) · `10.1007/s11075-022-01445-1`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | 1445_CR1 | Partial | HA Schwarz | 1870 | Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich |
| 3 | 1445_CR3 | Position | — | — | — |
| 6 | 1445_CR6 | Title | W Hackbusch | 1976 | Ein iteratives Verfahren zur schnellen Auflösung elliptischer randwertprobleme, rep. 76-12 Technical Report 76–12 |
| 9 | 1445_CR9 | Position | — | — | — |
| 11 | 1445_CR11 | Partial | MJ Gander | 2008 | Electron. Trans. Numer. Anal |
| 12 | 1445_CR12 | Title | B Després | 1991 | Méthodes de décomposition de domaine pour les problèmes de propagation d’ondes en régimes harmoniques |
| 13 | 1445_CR13 | Position | — | — | — |
| 18 | 1445_CR18 | Partial | MJ Gander | 2016 | ETNA |
| 25 | 1445_CR25 | Position | — | — | — |
| 27 | 1445_CR27 | Position | — | — | — |
| 28 | 1445_CR28 | Position | — | — | — |
| 33 | 1445_CR33 | Position | — | — | — |
| 34 | 1445_CR34 | Position | — | — | — |
| 35 | 1445_CR35 | Title | É Parolin | 2020 | Non-overlapping Domain Decomposition Methods with Non-local Transmissionoperators for Harmonic Wave Propagation Problems |
| 36 | 1445_CR36 | Position | — | — | — |
| 38 | 1445_CR38 | Position | — | — | — |
| 39 | 1445_CR39 | Position | — | — | — |

</details>

<details>
<summary>2022 · Schwarz methods by domain truncation (35)</summary>

[Citing work](<https://doi.org/10.1017/s0962492922000034>) · `10.1017/s0962492922000034`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | S0962492922000034_r109 | Position | — | — | — |
| 4 | S0962492922000034_r4 | Title | Bendali | 2006 | Non-overlapping domain decomposition method for a nodal finite element method, Numer · Math. |
| 13 | S0962492922000034_r69 | Title | Gander | 1999 | 11th International Conference on Domain Decomposition Methods |
| 16 | S0962492922000034_r58 | Title | Gander | 2016 | Cross-points in domain decomposition methods with a finite element discretization, Electron · Trans. Numer. Anal. |
| 19 | S0962492922000034_r90 | Title | Japhet | 1998 | 9th International Conference on Domain Decomposition Methods |
| 24 | S0962492922000034_r127 | Position | — | — | — |
| 28 | S0962492922000034_r144 | Position | — | — | — |
| 29 | S0962492922000034_r44 | Title | Engquist | 2011a | Sweeping preconditioner for the Helmholtz equation: Hierarchical matrix representation, Commun · Pure Appl. Anal. |
| 33 | S0962492922000034_r38 | Title | Dolean | 2022 | Domain Decomposition Methods in Science and Engineering XXVI |
| 36 | S0962492922000034_r96 | Position | — | — | — |
| 42 | S0962492922000034_r35 | Title | Després | 1991 | Méthodes de décomposition de domaine pour les problèmes de propagation d’ondes en régime harmonique |
| 44 | S0962492922000034_r24 | Position | — | — | — |
| 49 | S0962492922000034_r45 | Title | Engquist | 2011b | Sweeping preconditioner for the Helmholtz equation: Moving perfectly matched layers, Multiscale Model · Simul. |
| 52 | S0962492922000034_r116 | Position | — | — | — |
| 55 | S0962492922000034_r97 | Position | — | — | — |
| 56 | S0962492922000034_r101 | Title | Lions | 1988 | First International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 57 | S0962492922000034_r77 | Title | Graham | 2017 | Modern Solvers for Helmholtz Problems |
| 59 | S0962492922000034_r37 | Position | — | — | — |
| 62 | S0962492922000034_r122 | Position | — | — | — |
| 64 | S0962492922000034_r94 | Position | — | — | — |
| 66 | S0962492922000034_r51 | Title | Gander | 2008 | Schwarz methods over the course of time, Electron · Trans. Numer. Anal. |
| 69 | S0962492922000034_r118 | Title | Nier | 1998 | Remarques sur les algorithmes de décomposition de domaines · Séminaire Équations aux Dérivées Partielles (Polytechnique) |
| 70 | S0962492922000034_r126 | Position | — | — | — |
| 72 | S0962492922000034_r39 | Position | — | — | — |
| 78 | S0962492922000034_r34 | Title | Després | 1990 | Décomposition de domaine et problème de Helmholtz · C. R. Math. Acad. Sci. Paris |
| 79 | S0962492922000034_r31 | Position | — | — | — |
| 81 | S0962492922000034_r10 | Title | Bootland | 2022 | Analysis of parallel Schwarz algorithms for time-harmonic problems using block Toeplitz matrices, Electron · Trans. Numer. Anal. |
| 91 | S0962492922000034_r114 | Position | — | — | — |
| 94 | S0962492922000034_r119 | Position | — | — | — |
| 99 | S0962492922000034_r23 | Title | Ciaramella | 2018 | Analysis of the parallel Schwarz method for growing chains of fixed-sized subdomains: Part III, Electron · Trans. Numer. Anal. |
| 109 | S0962492922000034_r138 | Title | Toselli | 1999 | 11th International Conference on Domain Decomposition Methods |
| 122 | S0962492922000034_r102 | Title | Lions | 1989 | Second International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 135 | S0962492922000034_r70 | Title | Gander | 2001 | 12th International Conference on Domain Decomposition Methods |
| 142 | S0962492922000034_r103 | Title | Lions | 1990 | Third International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 148 | S0962492922000034_r131 | Title | Schwarz | 1870 | Über einen Grenzübergang durch alternierendes Verfahren · Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich |

</details>

<details>
<summary>2026 · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition (14)</summary>

[Citing work](<https://doi.org/10.1007/978-3-032-17810-7_5>) · `10.1007/978-3-032-17810-7_5`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | 5_CR1 | Partial | Y Achdou | 2003 | Numer. Lin. Alg. Appl. |
| 6 | 5_CR6 | Partial | Bourgat, J.-F., Glowinski, R., Le Tallec, P., Vidrascu, M.: Variational formulation and algorithm for trace operator in domain decomposition calculations. In: Chan, T., Glowinski, R., Périaux, J., Widlund, O. (eds.). Domain Decomposition Methods. Second International Symposium on Domain Decomposition Methods, pp. 3–16. SIAM, Philadelphia | 1989 | California, January |
| 24 | 5_CR24 | Position | — | — | — |
| 28 | 5_CR28 | Position | — | — | — |
| 34 | 5_CR34 | Partial | MJ Gander | 2008 | ETNA |
| 39 | 5_CR39 | Position | — | — | — |
| 44 | 5_CR44 | Position | — | — | — |
| 49 | 5_CR49 | Partial | MJ Gander | 2016 | ETNA |
| 63 | 5_CR63 | Title | P-L Lions | 1988 | First International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 64 | 5_CR64 | Title | P-L Lions | 1990 | Third International Symposium on Domain Decomposition Methods for Partial Differential Equations |
| 65 | 5_CR65 | Position | — | — | — |
| 66 | 5_CR66 | Title | F Nataf | 1995 | Navier-Stokes Equations and Related Nonlinear Analysis |
| 70 | 5_CR70 | Partial | HA Schwarz | 1870 | Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich |
| 71 | 5_CR71 | Title | BF Smith | 1996 | Domain Decomposition: Parallel Multilevel Methods for Elliptic Partial Differential Equations |

</details>

<details>
<summary>2027 · A non-overlapping Schwarz hybrid finite element–neural operator framework for solid mechanics on irregular domains (24)</summary>

[Citing work](<https://doi.org/10.1016/j.cma.2026.119365>) · `10.1016/j.cma.2026.119365`

| Position | Key | Evidence | Author | Year | Title or journal |
|---:|---|---|---|---|---|
| 1 | 10.1016/j.cma.2026.119365_b1 | Partial | Rabczuk | 2026 | — |
| 3 | 10.1016/j.cma.2026.119365_b3 | Partial | Li | 2021 | — |
| 5 | 10.1016/j.cma.2026.119365_b5 | Position | — | — | — |
| 10 | 10.1016/j.cma.2026.119365_b10 | Title | Koh | 2025 | Recent progress in scientific machine learning for numerical solutions of partial differential equations · JMST Adv. |
| 12 | 10.1016/j.cma.2026.119365_b12 | Title | Goswami | 2023 | Physics-informed deep neural operator networks |
| 15 | 10.1016/j.cma.2026.119365_b15 | Partial | Kota | 2026 | — |
| 16 | 10.1016/j.cma.2026.119365_b16 | Partial | Garg | 2026 | — |
| 18 | 10.1016/j.cma.2026.119365_b18 | Title | Sarkar | 2026 | Learning hidden physics and system parameters with deep operator networks · Comput. Methods Appl. Mech. Engrg. |
| 20 | 10.1016/j.cma.2026.119365_b20 | Partial | Pantidis | 2025 | — |
| 21 | 10.1016/j.cma.2026.119365_b21 | Partial | Actor | 2023 | — |
| 23 | 10.1016/j.cma.2026.119365_b23 | Partial | Chung | 2026 | — |
| 25 | 10.1016/j.cma.2026.119365_b25 | Partial | Puthli | 2026 | — |
| 26 | 10.1016/j.cma.2026.119365_b26 | Partial | Roy | 2025 | — |
| 29 | 10.1016/j.cma.2026.119365_b29 | Title | Lions | 1988 | On the Schwarz alternating method. I |
| 31 | 10.1016/j.cma.2026.119365_b31 | Position | — | — | — |
| 32 | 10.1016/j.cma.2026.119365_b32 | Partial | Park | 2024 | — |
| 34 | 10.1016/j.cma.2026.119365_b34 | Partial | Bradbury | 2018 | — |
| 35 | 10.1016/j.cma.2026.119365_b35 | Partial | Baratta | 2023 | — |
| 37 | 10.1016/j.cma.2026.119365_b37 | Partial | Balay | 2024 | — |
| 39 | 10.1016/j.cma.2026.119365_b39 | Title | Destrade | 2025 | Deformations |
| 40 | 10.1016/j.cma.2026.119365_b40 | Partial | Kingma | 2014 | — |
| 41 | 10.1016/j.cma.2026.119365_b41 | Title | Lanthaler | 2022 | Error estimates for deeponets: A deep learning framework in infinite dimensions · Trans. Math. Appl. |
| 42 | 10.1016/j.cma.2026.119365_b42 | Title | Kovachki | 2021 | On universal approximation and error bounds for Fourier neural operators · J. Mach. Learn. Res. |
| 44 | 10.1016/j.cma.2026.119365_b44 | Title | Michałowska | 2024 | Neural operator learning for long-time integration in dynamical systems with recurrent neural networks |

</details>
