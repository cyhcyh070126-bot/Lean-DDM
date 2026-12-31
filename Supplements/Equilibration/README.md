# Equilibrated forces and displacement jumps

[Lean-DDM](../../README.md) · [Theory](#error-bounds-for-the-two-fields) · [Finite elements](#three-vector-elasticity-tests) · [Convergence](#a-computable-convergence-condition) · [Replay](#reproduce-the-checks) · [Lean source](#lean-source)

Given a continuous displacement $w$ and a locally equilibrated field $z$, their squared energy distance bounds both errors without a monolithic solve. A floating subdomain can still undergo a large rigid displacement at small energy cost.

<p align="center"><a href="elasticity.svg"><picture><source media="(max-width: 680px)" srcset="elasticity-mobile.svg"><img src="elasticity.svg" width="1080" alt="Horizontal displacements in monolithic and repaired layered plane strain, their signed difference and three convergence histories with energy brackets"></picture></a></p>

**Fig. 1.** The two displacement panels share one scale. Dark dashed lines locate the interfaces. Panel (c) subtracts (a) from (b) on the original mesh. At dual step $k$, the bottom panels bound the energy error of the *equilibrated* field, before the nearest-point repair used in (b). Shading marks the interval between the two computable bounds at the sampled steps. The layered 2D example has a visibly wider upper bound. All six panels use exact nodal calculations rounded only when plotting. See [the experiment](#three-vector-elasticity-tests). The coordinates $x$ and $y$ refer to the undeformed mesh. [Figure scripts](../../docs/FIGURES.md#supplementary-plots)

## Error bounds for the two fields

Work in finite real coordinates. $K=K^T\succeq0$ acts on all broken displacement degrees of freedom, $B$ measures oriented jumps, $f$ is the broken load and $g$ prescribes the jumps. Write $Q(x)=x^TKx$ without a factor of one half. The physical discrete equilibrium satisfies

```math
Ku+B^T\lambda=f,\qquad Bu=g.
```

### Existence and the two repairs

The saddle system is solvable exactly when $g$ lies in the range of $B$ and $f$ annihilates $\ker K\cap\ker B$. To see this, test the homogeneous first equation by the displacement. Its energy vanishes, hence it lies in $\ker K$. What remains of the multiplier lies in $\ker B^T$. The symmetric block matrix has range equal to the orthogonal complement of this kernel. This proves both directions of `saddle_iff`. Only the common displacement kernel matters for uniqueness of the displacement. Redundant rows can prevent uniqueness of the multiplier.

* **Repair a displacement.** For a candidate $v$, solve $BB^T t=Bv-g$ and put $w=v-B^Tt$. Feasibility makes this consistent even if rows repeat. The correction is orthogonal to every allowed displacement difference. For each feasible $x$,
  $`\|v-x\|_2^2=\|v-w\|_2^2+\|w-x\|_2^2`$.
  Thus the repair is unique and is invariant under every representation of the same affine feasible set. The Euclidean metric on displacement coordinates stays fixed.
* **Repair a force.** Let the columns of $Z$ span exactly $\ker K$ and put $C=BZ$. A field $z$ with $Kz+B^T\mu=f$ exists exactly when $C^T\mu=Z^Tf$. Apply the first repair with operator $C^T$ and target $Z^Tf$ to any multiplier guess. The load test above is precisely feasibility of this coarse constraint. Local Neumann solves then produce $z$, up to null modes. Neither repair needs full rank. The chosen nearest multiplier does depend on the multiplier metric.

These are `repair_solve`, `repair_pythagoras`, `repair_invariant`, `balance_iff`, `coarse_iff` and `rebalance`. The range lemmas reuse [the singular Schur analysis](../Schur/README.md#substructures-source).

### A discrete hypercircle

Take **any** $w$ satisfying $Bw=g$ and **any** $z,\mu$ satisfying $Kz+B^T\mu=f$. Subtract equilibrium and test with $w-u$. The multiplier term vanishes because $B(w-u)=0$. Hence $(w-u)^TK(z-u)=0$, which gives

```math
G=Q(w-z)=\underbrace{Q(w-u)}_{E_p}+\underbrace{Q(z-u)}_{E_d}.
```

The upper bound on $E_p$ is sharp exactly when $Kz=Ku$ (`gap_sharp`). One can also test a third field $v$, even a discontinuous prediction. Put $A=Q((v-w)+(v-z))$. The sum $(w-u)+(z-u)$ has energy $G$ by the same orthogonality. Add it to the vector defining $A$ and apply Cauchy–Schwarz in the semidefinite form. The result (`two_sided`) is

```math
\frac{(\sqrt A-\sqrt G)^2}{4}\le Q(v-u)\le\frac{(\sqrt A+\sqrt G)^2}{4}.
```

Choose $w$ as the nearest feasible field to $v$. Add $`\beta\|v-w\|_2^2`$ to all three expressions with a fixed $\beta>0$ in consistent stiffness units. The middle quantity vanishes exactly when $v-u\in\ker K\cap\ker B$. Thus it detects every displacement error exactly when the common kernel is trivial (`separates_iff`). An upper bound on this quantity is a sufficient stopping test. A large upper bound alone cannot prove failure.

**Negative control.** Translate a floating strip by one unit along $x$ starting from equilibrium. This preserves its force equations and gives zero energy error. In each 2D mesh below $`\|Bv\|_2^2=3`$. Replacing $B$ by the stack of $B$ and $2B$ raises this value to $15$ while the squared nearest displacement correction stays $3/2$. In 3D the three corresponding values are $4,20,2$. The general witness is `rigid_witness`. If the structure is globally unanchored, a common rigid motion is intrinsically undetectable by this test.

## Zero projected jump

Project $Bz-g$ orthogonally onto $\ker C^T$, obtaining $d$. Then $`d^T(Bz-g)=\|d\|_2^2`$. Adding any local rigid mode leaves $d$ unchanged. The part removed is $Ct$, so subtract $Zt$ from $z$ to leave precisely the jump $d$. For balanced $z$ and a solution $u$,

```math
\begin{gathered} d=0\\[7pt] \Longleftrightarrow\quad \exists x\in\ker K:\\[7pt]
z-x\text{ solves the saddle problem}\\[7pt] \Longleftrightarrow\quad Q(z-u)=0 . \end{gathered}
```

This is `projected_stop` and `projected_exact`. Report the rigid correction before exporting positions. A local Neumann representative may have a large raw jump at projected convergence.

## Two improvements from one residual check

Take a primal direction $x$ with $Bx=0$ and a dual direction $d$ with response $Ky=B^Td$. The projected direction above always admits such a response. The works and gains are

```math
\begin{aligned} p&=x^T(Kw-f),\quad r=d^T(Bz-g),\\[7pt]
P&=\frac{p^2}{Q(x)},\\[7pt] D&=\frac{r^2}{Q(y)} . \end{aligned}
```

Set the step and gain to zero for a zero curvature. In this case the corresponding work must vanish by the two pairing identities. The code uses Lean's total real division. For the projected direction, nonzero $d$ forces positive curvature by `projected_pos`.

Expand the energy on each line. For the primal direction,
$Q(w-u-a x)=E_p-P+Q(x)b^2$ with $b=a-p/Q(x)$ for $Q(x)>0$. At zero curvature take $b=a$.
The dual expression uses $E_d,D,y,r$ instead. Nonnegativity and $E_p+E_d=G$ give simultaneous brackets (`simultaneous_bounds`)

```math
P\le E_p\le G-D,\qquad D\le E_d\le G-P.
```

For real damping factors $s,t$, use $a=sp/Q(x)$ and $b=tr/Q(y)$. Update $w'=w-ax$, $z'=z-by$, $\mu'=\mu+bd$. The constraints persist. The two improvements add exactly (`gap_descent`)

```math
G'=G-s(2-s)P-t(2-t)D.
```

If the measured improvement is at least $\rho G$ with $0<\rho\le1$, the new gap is at most $(1-\rho)G$. This check can reject an overambitious step even if its proposed direction looks promising. The identity requires the displayed force equations. An unverified learned response or an inexact local solve does not establish them.

## A computable convergence condition

Take a nonempty list of $m$ pairs $(x_i,y_i)$ with $Bx_i=0$ and $Ky_i=B^Td_i$. Allow a zero member. At each step choose a pair with largest $P_i+D_i$ and apply the two exact line minima. The pair need not be unique. `pair_exists` and `pair_preserves` give a possible update and its invariants.

The stability hypothesis is a decomposition of every $e$ modulo $\ker K$,

```math
\begin{gathered} Ke=K\sum_i(a_i x_i+b_i y_i),\\[7pt]
\sum_i(a_i^2 Q(x_i)+b_i^2 Q(y_i))\le C_s Q(e),\\[7pt] C_s\ge1 . \end{gathered}
```

Use $e=w-z$. Its works against $Kx_i,Ky_i$ are $p_i,-r_i$. Apply $2C_s a p\le a^2 k + C_s^2 p^2/k$ to each work with its signed coefficient and curvature. Summation gives $Q(e)\le C_s\sum_i(P_i+D_i)$. The maximum dominates the average, so `pair_convergence` proves

```math
\begin{gathered} G_n\le\left(1-\frac{1}{m C_s}\right)^nG_0,\\[7pt]
E_{p,n}\to0,\quad E_{d,n}\to0 . \end{gathered}
```

These are energy limits. The dual representatives still require the rigid adjustment described above. Searching the whole list may cost more than one update.

**How to supply the constant.** Check the following finite matrix equality using trial columns $a_i^\star,b_i^\star$. It implies the stability hypothesis for every $e$, without running the iteration.

```math
\begin{gathered} K=\sum_i\left[(Kx_i)(Ka_i^\star)^T+(Ky_i)(Kb_i^\star)^T\right],\\[7pt]
C_s=\max\left\{1,\sum_i\left[\begin{gathered} Q(a_i^\star)Q(x_i)\\[3pt]{}+Q(b_i^\star)Q(y_i)\end{gathered}\right]\right\}.
\end{gathered}
```

Indeed, multiply by $e$ and choose its pairings with the two starred columns as coefficients. Cauchy–Schwarz bounds each squared coefficient, proving `frame_bound`. The combined result is `frame_convergence`. This sufficient constant can be very conservative. It need not be independent of the mesh or the material contrast.

## Three vector elasticity tests

Each body has three strips of unit width. The plane strain rectangle is $[0,3]\times[0,2]$ with 12 linear triangles. The solid is $[0,3]\times[0,1]^2$ with 18 linear tetrahedra. Split each unit cell along the coordinate permutations. Clamp $x=0$, apply constant traction $(1,1/3)$ or $(1,1/3,-1/5)$ at $x=3$ and leave the remaining faces free. Coordinates and loads use dimensionless units. In each strip both Lamé coefficients equal the listed modulus. The element bilinear form is the volume times

```math
\begin{gathered} m_j\big[\mathrm{tr}\,\varepsilon(v)\mathrm{tr}\,\varepsilon(w)
       +2\varepsilon(v):\varepsilon(w)\big],\\[7pt]
\varepsilon(v)=(\nabla v+\nabla v^T)/2 . \end{gathered}
```

The program assembles the whole mesh and the three independent pieces separately using the same element routine. It checks $R^TKR=A$, $R^Tf=b$, $BR=0$, positive pivots in the global factorization and the equilibrium of the lifted reference $u=RA^{-1}b$. The two floating strips supply 6 rigid degrees of freedom in 2D and 12 in 3D. The assembled and broken dimensions are 18 and 30 in 2D, 36 and 60 in 3D. For these meshes $B$ has independent rows and $C=BZ$ has independent columns. The program uses ordinary inverses only for invertible matrices. The theory permits rank deficiencies.

**Projected dual steps.** Start at the least-norm balanced multiplier. On compatible loads use $N=(K+ZZ^T)^{-1}$. Remove the rigid component of the raw jump, repair the remaining projected jump by the least Euclidean correction and use this $w$ to compute $G$. The dual update uses projected steepest descent with the exact line minimum. The figure's lower curve is $D$ and its upper curve is $G$. The middle curve uses the independent monolithic solution solely for checking. Values below are normalized by $Q(u)$ and rounded for display.

| Strip moduli | Step | $E_d/Q(u)$ | $G/Q(u)$ | Raw squared jump | Projected squared jump |
|---|---:|---:|---:|---:|---:|
| 2D · 1, 1, 1 | 6 | 1.22401e−5 | 1.60586e−5 | 4.38185 | 2.43163e−5 |
| 2D · 1, 50, 2 | 6 | 5.67691e−6 | 7.82099e−5 | 1.85990 | 3.63933e−6 |
| 3D · 1, 5, 2 | 6 | 1.79363e−6 | 3.03237e−6 | 7.51530 | 2.48222e−6 |

At a relative **energy** tolerance of $10^{-5}$, the 3D upper bound accepts step 6. The layered 2D upper bound is about 13.8 times the observed error. It cannot accept that step despite its small true error. In general accept if the upper bound is at most the tolerance, reject if the lower bound exceeds it, and otherwise refine the test or continue. A relative energy norm tolerance must be squared. The reference energy used for this plot is unavailable to an online solver unless independently supplied. Use an absolute threshold or a certified positive lower bound on the normalization for acceptance.

**Paired greedy steps.** A separate run starts with $w=0$ and the same balanced initialization. Use columns of $R$ as primal directions. If $D_0$ is a basis matrix for $\ker C^T$, take $Y=NB^TD_0$. For $F=[R,Y]$ compute the starred columns as $F(F^TKF)^{-1}$ and check the reconstruction identity exactly. Pad the shorter family by zeros. The proof applies to this second iteration. It does not give the rate of the projected steepest descent in the figure.

| Strip moduli | Pairs | $C_s$ | Guaranteed factor | $G_0/Q(u)$ | $G_{12}/Q(u)$ |
|---|---:|---:|---:|---:|---:|
| 2D · 1, 1, 1 | 18 | 113.961 | 0.999513 | 1.10565 | 0.759660 |
| 2D · 1, 50, 2 | 18 | 1042.64 | 0.999947 | 1.19202 | 0.825350 |
| 3D · 1, 5, 2 | 36 | 695.064 | 0.999960 | 1.14399 | 0.932461 |

The experiment checks the gap identity, each gain, both bounds, the reconstruction and the contraction inequality in exact rational arithmetic. It also tests a third broken field using $(4Q(v-u)-A-G)^2\le4AG$. There is no random seed, fitted parameter, trained network or floating-point stopping decision. These dense calculations test the finite-dimensional mathematics. The FE assembly and the Python interpreter are outside Lean's proof.

## Literature and scope

| Source | What it contributes |
|---|---|
| [Prager and Synge, 1947](https://doi.org/10.1090/qam/25902) | The elasticity hypercircle principle. Here two displacement fields represent the kinematic and static sides of a discrete problem. |
| [Farhat and Roux, 1991](https://doi.org/10.1002/nme.1620320604) and [Gosselet and Rey, 2006, Eq. (53) and Algorithm 3.2](https://arxiv.org/pdf/1208.4209#page=21) | Floating substructures, interface multipliers and the coarse projector. We use the Euclidean projector and a steepest line test, without assuming conjugacy. |
| [Xu, 1992, §§3–4](https://doi.org/10.1137/1034116) and [Griebel and Oswald, 2012](https://doi.org/10.1016/j.laa.2012.04.052) | Stable space decompositions and greedy Schwarz selection. The finite paired estimate above is derived here with its own hypotheses. |
| [Parret-Fréaud et al., Eq. (3) and the following hypercircle discussion](https://arxiv.org/pdf/1208.6385#page=5) and [Rey, Rey and Gosselet, Theorem 1 and Lemmas 1–2](https://arxiv.org/pdf/1312.4505#page=10) | Admissibility and error separation in domain decomposition. Their continuum estimators require further reconstruction. These proofs compare iterates to a fixed discrete solution only. |

The named declarations give discrete output bounds under local equilibrium and the stated splitting estimates. Applying them to a learned response requires the same equilibrium checks and an independent bound on arithmetic error. The cited articles provide context for the estimates.

## Proof dependencies

Here an arrow points **from a theorem to a declaration its proof invokes directly**. The diagram shows a selection. The replay below checks every arrow against Lean's proof bodies and writes all local and project references to a separate file.

<p id="chapter-route-09" align="center"><a href="../../Visualization/routes/chapter-route-09.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-09-mobile.svg"><img src="../../Visualization/routes/chapter-route-09.svg" width="1080" alt="Equilibration and the hypercircle estimate"></picture></a></p><p><strong>Fig. A1.</strong> Equilibration and the hypercircle estimate.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    frame_convergence --> frame_bound --> q_cauchy
    frame_convergence --> pair_convergence --> pair_contracts --> greedy_bound
    greedy_bound --> score_bound --> splitting_bound --> work_young
    pair_contracts --> gap_descent --> hypercircle --> orthogonal
    simultaneous_bounds --> hypercircle
    simultaneous_bounds --> minorant
    two_sided --> center_sphere
    two_sided --> q_interval
    projected_exact --> projected_stop --> projected_shift
    projected_stop --> projected_work
    separates_iff --> measure_zero --> repair_exact
    rigid_witness --> repair_exact
    rebalance --> balance_iff --> span_work
    rebalance --> repair_exists --> repair_solve
```</pre></details>

## Reproduce the checks

Use the pinned Lean 4.36.0 toolchain and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root, build the imports and save the Python block below as `check12_full.py`. Run without Python optimization.

```sh
lake build DDM.Assembly
lake env python check12_full.py
```

The script reads this chapter and the [Schur chapter](../Schur/README.md). It writes the extracted sources, independent Lean builds, kernel audit JSON and edge lists in a new temporary directory. It uses Lean with automatic implicit parameters disabled and warnings as errors, replays each module with `leanchecker`, invokes `#print axioms` for every named declaration and checks the project's axiom allowlist. The supplemental modules are embedded here. The default library target alone does not check them.

| Module | Named theorems | Explicitly named declarations | Including generated declarations | Direct edges |
|---|---:|---:|---:|---:|
| Substructures, reused | 74 | 115 | 210 | 1,065 |
| Equilibration, this chapter | 82 | 102 | 118 | 407 |

The counts cover direct references from declaration types and bodies to local or project declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The script checks SHA-256 digests for both sources and their sorted edge files.

In the printed artifacts directory, run `python examples.py` for the rational tests or `python fields.py` for the tests plus `elasticity.svg` and a 600 dpi PNG. The examples use SymPy 1.14.0. The plot additionally uses NumPy and Matplotlib 3.10.6. Times New Roman is preferred, with serif fallbacks. The script sets regular 9 pt lowercase panel titles, a common displacement scale, a separate signed color scale and a shared lower legend. Typesetting may vary by platform.

<details>
<summary>Replay both modules and export the graph</summary>

```python check12_full.py
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path.cwd()
main = (root/"docs/Proofs.md").read_text(encoding="utf8")
chapter = (root/"Supplements/Equilibration/README.md").read_text(encoding="utf8")
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-balance-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter,re.S|re.M)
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
audit("Equilibration","DDM.Equilibration",chapter.split("## Proof dependencies\n",1)[1],
      "019b27fdb4f49aa9d89fb718897fee6f1aaeb977d8816ef71f10bd8658ecd713",(82,102,118,407),
      "0b11c7e2678047ab357bb701582d992efa86db2c7d5df064f8814ae450730661")
for fname in ["examples.py","fields.py"]:
    parts = re.findall(r"^```python "+re.escape(fname)+r"\n(.*?)^```$",chapter,re.S|re.M)
    assert len(parts)==1
    Path(fname).write_bytes(parts[0].encode())
print("Replay complete. Run python fields.py in the artifacts directory for the FE tests and figure.")
```

</details>

## Lean source

<details>
<summary>Equilibration.lean · full source</summary>

```lean4 Equilibration
module
public import Substructures

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Substructure
namespace DDM.Equilibration

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}


def L2 (v : V → ℝ) : ℝ := v ⬝ᵥ v

theorem l2_nn (v : V → ℝ) : 0 ≤ L2 v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem l2_zero (v : V → ℝ) : L2 v = 0 ↔ v = 0 :=
  dotProduct_self_eq_zero

theorem gram_zero (B : Matrix J V ℝ) (v : V → ℝ) :
    (Bᴴ * B) *ᵥ v = 0 ↔ B *ᵥ v = 0 := by
  rw [← q_zero (posSemidef_conjTranspose_mul_self B), Q, ← mulVec_mulVec, scatter,
    dotProduct_self_eq_zero]

theorem normal_range (B : Matrix J V ℝ) (f : V → ℝ) :
    (∃ y, Bᴴ *ᵥ y = f) ↔ ∀ x, B *ᵥ x = 0 → x ⬝ᵥ f = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ x hx
    rw [scatter, hx, zero_dotProduct]
  · intro h
    obtain ⟨x,hx⟩ := (work_iff (posSemidef_conjTranspose_mul_self B) f).mpr
      (fun v hv => h v ((gram_zero B v).mp hv))
    exact ⟨B *ᵥ x, by rw [mulVec_mulVec,hx]⟩

theorem range_iff (B : Matrix J V ℝ) (g : J → ℝ) :
    (∃ v, B *ᵥ v = g) ↔ ∀ d, Bᴴ *ᵥ d = 0 → d ⬝ᵥ g = 0 := by
  simpa only [conjTranspose_conjTranspose] using normal_range Bᴴ g

def Repair (B : Matrix J V ℝ) (g : J → ℝ) (v w : V → ℝ) : Prop :=
  B *ᵥ w = g ∧ ∃ d, Bᴴ *ᵥ d = v - w

theorem repair_solve (h : ∃ u, B *ᵥ u = g) (v : V → ℝ) :
    ∃ d, (B * Bᴴ) *ᵥ d = B *ᵥ v - g := by
  apply (work_iff (posSemidef_self_mul_conjTranspose B) _).mpr
  intro z hz
  have he : Bᴴ *ᵥ z = 0 := (gram_zero Bᴴ z).mp (by simpa using hz)
  rw [dotProduct_sub,(range_iff B g).mp h z he,
    (range_iff B (B *ᵥ v)).mp ⟨v,rfl⟩ z he,sub_self]

theorem repair_of_solve (h : (B * Bᴴ) *ᵥ d = B *ᵥ v - g) :
    Repair B g v (v - Bᴴ *ᵥ d) := by
  exact ⟨by rw [mulVec_sub,mulVec_mulVec,h,sub_sub_cancel],d,by abel⟩

theorem repair_exists (h : ∃ u, B *ᵥ u = g) (v : V → ℝ) : ∃ w, Repair B g v w := by
  obtain ⟨d,hd⟩ := repair_solve h v
  exact ⟨_, repair_of_solve hd⟩

theorem repair_pythagoras (h : Repair B g v w) (hu : B *ᵥ u = g) :
    L2 (v-u) = L2 (v-w) + L2 (w-u) := by
  obtain ⟨hw,d,hd⟩ := h
  have hp : (w-u) ⬝ᵥ (v-w) = 0 := by
    rw [← hd,scatter,mulVec_sub,hw,hu,sub_self,zero_dotProduct]
  rw [show v-u = (v-w)+(w-u) by abel]
  simp only [L2,add_dotProduct,dotProduct_add,dotProduct_comm (v-w) (w-u),hp]
  ring

theorem repair_min (h : Repair B g v w) (hu : B *ᵥ u = g) :
    L2 (v-w) ≤ L2 (v-u) := by
  rw [repair_pythagoras h hu]
  exact le_add_of_nonneg_right (l2_nn _)

theorem repair_equal (h : Repair B g v w) (hu : B *ᵥ u = g) :
    L2 (v-w) = L2 (v-u) ↔ w = u := by
  rw [repair_pythagoras h hu,eq_comm,add_eq_left,l2_zero,sub_eq_zero]

theorem repair_invariant {I : Type} [Fintype I] {A : Matrix I V ℝ} {b : I → ℝ}
    (same : ∀ x, B *ᵥ x = g ↔ A *ᵥ x = b)
    (h : Repair B g v w) (h' : Repair A b v u) : w = u := by
  have hu := (same u).mpr h'.1
  exact (repair_equal h hu).mp (le_antisymm (repair_min h hu) (repair_min h' ((same w).mp h.1)))

theorem repair_unique (h : Repair B g v w) (h' : Repair B g v u) : w = u :=
  repair_invariant (fun _ => Iff.rfl) h h'

theorem repair_exact (h : Repair B g v w) : L2 (v-w) = 0 ↔ B *ᵥ v = g := by
  rw [l2_zero,sub_eq_zero]
  constructor
  · rintro rfl
    exact h.1
  · intro hv
    exact repair_unique ⟨hv,0,by simp⟩ h

def Spans (K : Matrix V V ℝ) (Z : Matrix V R ℝ) : Prop :=
  ∀ x, K *ᵥ x = 0 ↔ ∃ t, Z *ᵥ t = x

def Compatible (K : Matrix V V ℝ) (B : Matrix J V ℝ) (f : V → ℝ) : Prop :=
  ∀ x, K *ᵥ x = 0 → B *ᵥ x = 0 → x ⬝ᵥ f = 0

def Balance (K : Matrix V V ℝ) (B : Matrix J V ℝ)
    (f z : V → ℝ) (μ : J → ℝ) : Prop := K *ᵥ z + Bᴴ *ᵥ μ = f

def Solution (K : Matrix V V ℝ) (B : Matrix J V ℝ)
    (f : V → ℝ) (g : J → ℝ) (u : V → ℝ) : Prop :=
  B *ᵥ u = g ∧ ∃ μ, Balance K B f u μ

theorem span_work (hk : K.PosSemidef) (hs : Spans K Z) (f : V → ℝ) :
    (∃ x, K *ᵥ x = f) ↔ Zᴴ *ᵥ f = 0 := by
  rw [work_iff hk]
  constructor
  · intro h
    apply dotProduct_eq_zero
    intro t
    rw [dotProduct_comm,scatter]
    exact h _ ((hs _).mpr ⟨t,rfl⟩)
  · intro h x hx
    obtain ⟨t,rfl⟩ := (hs x).mp hx
    rw [← scatter,h,dotProduct_zero]

theorem balance_iff (hk : K.PosSemidef) (hs : Spans K Z) (B : Matrix J V ℝ)
    (f : V → ℝ) (μ : J → ℝ) :
    (∃ z, Balance K B f z μ) ↔ (B*Z)ᴴ *ᵥ μ = Zᴴ *ᵥ f := by
  simp only [Balance,← eq_sub_iff_add_eq,span_work hk hs,mulVec_sub,sub_eq_zero,
    conjTranspose_mul,← mulVec_mulVec]
  exact eq_comm

theorem coarse_iff (hs : Spans K Z) (B : Matrix J V ℝ) (f : V → ℝ) :
    (∃ μ, (B*Z)ᴴ *ᵥ μ = Zᴴ *ᵥ f) ↔ Compatible K B f := by
  rw [normal_range]
  constructor
  · intro h x hx bx
    obtain ⟨t,rfl⟩ := (hs x).mp hx
    rw [← scatter]
    exact h t (by rw [← mulVec_mulVec,bx])
  · intro h t ht
    rw [scatter]
    exact h _ ((hs _).mpr ⟨t,rfl⟩) (by rw [mulVec_mulVec,ht])

theorem rebalance (hk : K.PosSemidef) (hs : Spans K Z) (hf : Compatible K B f)
    (ν : J → ℝ) :
    ∃ μ z, Repair (B*Z)ᴴ (Zᴴ *ᵥ f) ν μ ∧ Balance K B f z μ := by
  obtain ⟨μ,hm⟩ := repair_exists ((coarse_iff hs B f).mpr hf) ν
  obtain ⟨z,hz⟩ := (balance_iff hk hs B f μ).mpr hm.1
  exact ⟨μ,z,hm,hz⟩

theorem tested (h : Balance K B f z μ) (x : V → ℝ) :
    x ⬝ᵥ (K *ᵥ z) = x ⬝ᵥ f - (B *ᵥ x) ⬝ᵥ μ := by
  unfold Balance at h
  rw [← h,dotProduct_add,scatter,add_sub_cancel_right]

theorem saddle_zero (hk : K.PosSemidef) (hz : Balance K B 0 z μ) (hb : B *ᵥ z = 0) :
    K *ᵥ z = 0 ∧ Bᴴ *ᵥ μ = 0 := by
  have he : K *ᵥ z = 0 := (q_zero hk z).mp (by
    rw [Q,tested hz,hb,dotProduct_zero,zero_dotProduct,sub_self])
  exact ⟨he,by simpa only [Balance,he,zero_add] using hz⟩

theorem saddle_iff (hk : K.PosSemidef) (B : Matrix J V ℝ) (f : V → ℝ) (g : J → ℝ) :
    (∃ u, Solution K B f g u) ↔ (∃ v, B *ᵥ v = g) ∧ Compatible K B f := by
  constructor
  · rintro ⟨u,hu,μ,hm⟩
    refine ⟨⟨u,hu⟩,?_⟩
    intro x hx hb
    have ht := (work_iff hk (K *ᵥ u)).mp ⟨u,rfl⟩ x hx
    rwa [tested hm,hb,zero_dotProduct,sub_zero] at ht
  · rintro ⟨hg,hf⟩
    let A := fromBlocks K Bᴴ B (0 : Matrix J J ℝ)
    have hr : ∃ p, A *ᵥ p = Sum.elim f g := by
      apply (range_iff A _).mpr
      intro p hp
      simp only [A,fromBlocks_conjTranspose,hk.1.eq,conjTranspose_conjTranspose,
        conjTranspose_zero,fromBlocks_mulVec,zero_mulVec,add_zero] at hp
      have hz : Balance K B 0 (p ∘ Sum.inl) (p ∘ Sum.inr) :=
        funext fun i => congrFun hp (Sum.inl i)
      have hb : B *ᵥ (p ∘ Sum.inl) = 0 := funext fun i => congrFun hp (Sum.inr i)
      have h0 := saddle_zero hk hz hb
      rw [dotProduct,Fintype.sum_sum_type]
      exact (congrArg₂ (· + ·) (hf _ h0.1 hb) ((range_iff B g).mp hg _ h0.2)).trans
        (zero_add 0)
    obtain ⟨p,hp⟩ := hr
    simp only [A,fromBlocks_mulVec,zero_mulVec,add_zero] at hp
    exact ⟨p ∘ Sum.inl,funext fun i => congrFun hp (Sum.inr i),
      p ∘ Sum.inr,funext fun i => congrFun hp (Sum.inl i)⟩

theorem same_load (h : Balance K B f z μ) (h' : Balance K B f u ν) :
    Balance K B 0 (z-u) (μ-ν) := by
  unfold Balance at *
  rw [mulVec_sub,mulVec_sub,sub_add_sub_comm,h,h',sub_self]

theorem solution_modes (hk : K.PosSemidef) (h : Solution K B f g u)
    (h' : Solution K B f g v) : K *ᵥ (u-v) = 0 ∧ B *ᵥ (u-v) = 0 := by
  obtain ⟨hu,μ,hμ⟩ := h
  obtain ⟨hv,ν,hν⟩ := h'
  have hb : B *ᵥ (u-v) = 0 := by rw [mulVec_sub,hu,hv,sub_self]
  exact ⟨(saddle_zero hk (same_load hμ hν) hb).1,hb⟩

def Anchored (K : Matrix V V ℝ) (B : Matrix J V ℝ) : Prop :=
  ∀ x, K *ᵥ x = 0 → B *ᵥ x = 0 → x = 0

theorem solution_unique (hk : K.PosSemidef) (ha : Anchored K B)
    (h : Solution K B f g u) (h' : Solution K B f g v) : u = v := by
  have hd := solution_modes hk h h'
  exact sub_eq_zero.mp (ha _ hd.1 hd.2)

theorem well_posed (hk : K.PosSemidef) (ha : Anchored K B) (hg : ∃ v, B *ᵥ v = g)
    (f : V → ℝ) : ∃! u, Solution K B f g u := by
  have hc : Compatible K B f := fun x hx hb => by rw [ha x hx hb,zero_dotProduct]
  obtain ⟨u,hu⟩ := (saddle_iff hk B f g).mpr ⟨hg,hc⟩
  exact ⟨u,hu, fun _ hv => solution_unique hk ha hv hu⟩

theorem symmetric_work (hk : K.PosSemidef) (x y : V → ℝ) :
    x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
  have ht : Kᵀ = K := by simpa using hk.1.eq
  simpa only [ht] using dotProduct_transpose_mulVec K x y

theorem q_add (hk : K.PosSemidef) (x y : V → ℝ) :
    Q K (x+y) = Q K x + 2*(x ⬝ᵥ (K *ᵥ y)) + Q K y := by
  simp only [Q,mulVec_add,add_dotProduct,dotProduct_add,symmetric_work hk y x]
  ring

theorem q_sub (hk : K.PosSemidef) (x y : V → ℝ) :
    Q K (x-y) = Q K x - 2*(x ⬝ᵥ (K *ᵥ y)) + Q K y := by
  simp only [Q,mulVec_sub,sub_dotProduct,dotProduct_sub,symmetric_work hk y x]
  ring

theorem q_smul (K : Matrix V V ℝ) (x : V → ℝ) (a : ℝ) :
    Q K (a • x) = a^2 * Q K x := by
  simp only [Q,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem q_cauchy (hk : K.PosSemidef) (x y : V → ℝ) :
    (x ⬝ᵥ (K *ᵥ y))^2 ≤ Q K x * Q K y := by
  rcases (nonneg hk y).eq_or_lt with he|hp
  · rw [(q_zero hk _).mp he.symm,dotProduct_zero,← he]
    norm_num
  let c := x ⬝ᵥ (K *ᵥ y)
  have h := nonneg hk ((Q K y) • x - c • y)
  rw [q_sub hk,q_smul,q_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  dsimp [c] at h
  linarith only [h]

theorem q_interval (hk : K.PosSemidef) (x y : V → ℝ) :
    (√(Q K x)-√(Q K y))^2 ≤ Q K (x+y) ∧
    Q K (x+y) ≤ (√(Q K x)+√(Q K y))^2 := by
  have h := abs_le.mp (abs_le_of_sq_le_sq
    (show (x ⬝ᵥ (K *ᵥ y))^2 ≤ (√(Q K x)*√(Q K y))^2 by
      rw [mul_pow,Real.sq_sqrt (nonneg hk x),Real.sq_sqrt (nonneg hk y)]
      exact q_cauchy hk x y) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [q_add hk]
  constructor <;> linarith only [h.1,h.2,Real.sq_sqrt (nonneg hk x),Real.sq_sqrt (nonneg hk y)]

theorem orthogonal (hu : Solution K B f g u) (hw : B *ᵥ w = g)
    (hz : Balance K B f z μ) : (w-u) ⬝ᵥ (K *ᵥ (z-u)) = 0 := by
  obtain ⟨he,ν,hν⟩ := hu
  rw [tested (same_load hz hν),mulVec_sub,hw,he,sub_self,zero_dotProduct,dotProduct_zero,sub_self]

theorem hypercircle (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ) :
    Q K (w-z) = Q K (w-u) + Q K (z-u) := by
  rw [show w-z = (w-u)-(z-u) by abel,q_sub hk,orthogonal hu hw hz,mul_zero,sub_zero]

theorem gap_sharp (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ) :
    Q K (w-z) = Q K (w-u) ↔ K *ᵥ z = K *ᵥ u := by
  rw [hypercircle hk hu hw hz,add_eq_left,q_zero hk,mulVec_sub,sub_eq_zero]

theorem gap_bound (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ) :
    Q K (w-u) ≤ Q K (w-z) ∧ Q K (z-u) ≤ Q K (w-z) := by
  rw [hypercircle hk hu hw hz]
  exact ⟨le_add_of_nonneg_right (nonneg hk _),le_add_of_nonneg_left (nonneg hk _)⟩

theorem center_sphere (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ) :
    Q K ((w-u)+(z-u)) = Q K (w-z) := by
  rw [q_add hk,orthogonal hu hw hz,mul_zero,add_zero,hypercircle hk hu hw hz]

def centerCost (K : Matrix V V ℝ) (v w z : V → ℝ) := Q K ((v-w)+(v-z))

def lower (K : Matrix V V ℝ) (v w z : V → ℝ) :=
  (√(centerCost K v w z) - √(Q K (w-z)))^2 / 4

def upper (K : Matrix V V ℝ) (v w z : V → ℝ) :=
  (√(centerCost K v w z) + √(Q K (w-z)))^2 / 4

theorem two_sided (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ) (v : V → ℝ) :
    lower K v w z ≤ Q K (v-u) ∧ Q K (v-u) ≤ upper K v w z := by
  have he : ((v-w)+(v-z))+((w-u)+(z-u)) = (2:ℝ) • (v-u) := by
    rw [two_smul]
    abel
  have h := q_interval hk ((v-w)+(v-z)) ((w-u)+(z-u))
  rw [he,q_smul,center_sphere hk hu hw hz] at h
  unfold lower upper centerCost
  constructor <;> linarith only [h.1,h.2]

def measure (K : Matrix V V ℝ) (β : ℝ) (v u w : V → ℝ) :=
  Q K (v-u) + β * L2 (v-w)

theorem measure_bounds (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ) (v : V → ℝ) (β : ℝ) :
    lower K v w z + β * L2 (v-w) ≤ measure K β v u w ∧
    measure K β v u w ≤ upper K v w z + β * L2 (v-w) := by
  obtain ⟨a,b⟩ := two_sided hk hu hw hz v
  exact ⟨add_le_add_left a _,add_le_add_left b _⟩

theorem measure_invariant {I : Type} [Fintype I] {A : Matrix I V ℝ} {b : I → ℝ}
    (same : ∀ x, B *ᵥ x = g ↔ A *ᵥ x = b)
    (h : Repair B g v w) (h' : Repair A b v x) (K : Matrix V V ℝ) (u : V → ℝ) (β : ℝ) :
    measure K β v u w = measure K β v u x := by rw [repair_invariant same h h']

theorem measure_zero (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (hw : Repair B g v w) {β : ℝ} (hb : 0 < β) :
    measure K β v u w = 0 ↔ K *ᵥ (v-u) = 0 ∧ B *ᵥ (v-u) = 0 := by
  rw [measure,add_eq_zero_iff_of_nonneg (nonneg hk _)
    (mul_nonneg hb.le (l2_nn _)),q_zero hk,mul_eq_zero,or_iff_right hb.ne',
    repair_exact hw,mulVec_sub B,hu,sub_eq_zero]

theorem separates_iff (hk : K.PosSemidef) (hu : B *ᵥ u = g) {β : ℝ} (hb : 0 < β) :
    (∀ v w, Repair B g v w → measure K β v u w = 0 → v = u) ↔ Anchored K B := by
  constructor
  · intro h x hx bx
    obtain ⟨w,hw⟩ := repair_exists ⟨u,hu⟩ (x+u)
    have he := h _ w hw ((measure_zero hk hu hw hb).mpr (by rw [add_sub_cancel_right]; exact ⟨hx,bx⟩))
    exact add_eq_right.mp he
  · intro ha v w hw he
    obtain ⟨hx,bx⟩ := (measure_zero hk hu hw hb).mp he
    exact sub_eq_zero.mp (ha _ hx bx)

theorem rigid_witness (hk : K.PosSemidef) (hu : Balance K B f u μ)
    (hx : K *ᵥ x = 0) (bx : B *ᵥ x ≠ 0) (hw : Repair B (B *ᵥ u) (x+u) w)
    {β : ℝ} (hb : 0 < β) :
    Balance K B f (x+u) μ ∧ Q K ((x+u)-u) = 0 ∧ 0 < measure K β (x+u) u w := by
  have he : Q K ((x+u)-u) = 0 := (q_zero hk _).mpr (by rw [add_sub_cancel_right,hx])
  have hn : L2 ((x+u)-w) ≠ 0 := by
    rw [Ne,repair_exact hw,mulVec_add,add_eq_right]
    exact bx
  refine ⟨by simpa only [Balance,mulVec_add,hx,zero_add] using hu,he,?_⟩
  rw [measure,he,zero_add]
  exact mul_pos hb ((l2_nn _).lt_of_ne hn.symm)

theorem dual_bounds (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : Repair B g z w) (hz : Balance K B f z μ) (β : ℝ) :
    β * L2 (z-w) ≤ measure K β z u w ∧
    measure K β z u w ≤ Q K (w-z) + β * L2 (z-w) :=
  ⟨le_add_of_nonneg_left (nonneg hk _),add_le_add_left (gap_bound hk hu hw.1 hz).2 _⟩

def Projected (B : Matrix J V ℝ) (Z : Matrix V R ℝ)
    (g : J → ℝ) (z : V → ℝ) (d : J → ℝ) : Prop :=
  Repair (B*Z)ᴴ 0 (B *ᵥ z - g) d

theorem projected_exists (B : Matrix J V ℝ) (Z : Matrix V R ℝ)
    (g : J → ℝ) (z : V → ℝ) : ∃ d, Projected B Z g z d :=
  repair_exists ⟨0,by rw [mulVec_zero]⟩ _

theorem projected_work (h : Projected B Z g z d) :
    d ⬝ᵥ (B *ᵥ z - g) = L2 d := by
  obtain ⟨hd,t,ht⟩ := h
  have he := scatter (B*Z)ᴴ d t
  rw [ht,dotProduct_sub,hd,zero_dotProduct] at he
  exact sub_eq_zero.mp he

theorem projected_load (hk : K.PosSemidef) (hs : Spans K Z) (h : Projected B Z g z d) :
    ∃ y, K *ᵥ y = Bᴴ *ᵥ d := by
  rw [span_work hk hs,mulVec_mulVec,← conjTranspose_mul]
  exact h.1

theorem projected_shift (hs : Spans K Z) (h : Projected B Z g z d) :
    ∃ x, K *ᵥ x = 0 ∧ B *ᵥ (z-x) - g = d := by
  obtain ⟨t,ht⟩ := h.2
  rw [conjTranspose_conjTranspose,← mulVec_mulVec] at ht
  refine ⟨Z *ᵥ t,(hs _).mpr ⟨t,rfl⟩,?_⟩
  rw [mulVec_sub,ht]
  abel

theorem projected_gauge (hs : Spans K Z) (h : Projected B Z g z d)
    (hx : K *ᵥ x = 0) : Projected B Z g (z+x) d := by
  obtain ⟨t,rfl⟩ := (hs x).mp hx
  obtain ⟨hd,r,hr⟩ := h
  refine ⟨hd,r+t,?_⟩
  rw [mulVec_add,hr,conjTranspose_conjTranspose,mulVec_add,← mulVec_mulVec]
  abel

theorem shift_balance (hz : Balance K B f z μ) (hx : K *ᵥ x = 0) :
    Balance K B f (z-x) μ := by
  simpa only [Balance,mulVec_sub,hx,sub_zero] using hz

theorem projected_stop (hs : Spans K Z) (h : Projected B Z g z d)
    (hz : Balance K B f z μ) :
    d = 0 ↔ ∃ x, K *ᵥ x = 0 ∧ Solution K B f g (z-x) := by
  constructor
  · intro hd
    obtain ⟨x,hx,he⟩ := projected_shift hs h
    exact ⟨x,hx,sub_eq_zero.mp (he.trans hd),μ,shift_balance hz hx⟩
  · rintro ⟨x,hx,he⟩
    have hp := projected_gauge hs h (x := -x) (by rw [mulVec_neg,hx,neg_zero])
    have hw := projected_work hp
    rw [← sub_eq_add_neg,he.1,sub_self,dotProduct_zero] at hw
    exact (l2_zero d).mp hw.symm

theorem projected_exact (hk : K.PosSemidef) (hs : Spans K Z) (h : Projected B Z g z d)
    (hz : Balance K B f z μ) (hu : Solution K B f g u) :
    d = 0 ↔ Q K (z-u) = 0 := by
  rw [projected_stop hs h hz,q_zero hk]
  constructor
  · rintro ⟨x,hx,he⟩
    have ht := (solution_modes hk he hu).1
    rwa [mulVec_sub,mulVec_sub,hx,sub_zero,← mulVec_sub] at ht
  · intro he
    exact ⟨z-u,he,by rwa [sub_sub_cancel]⟩

theorem dual_pairing (hu : B *ᵥ u = g) (hy : K *ᵥ y = Bᴴ *ᵥ d) (z : V → ℝ) :
    (z-u) ⬝ᵥ (K *ᵥ y) = d ⬝ᵥ (B *ᵥ z-g) := by
  rw [hy,scatter,mulVec_sub,hu,dotProduct_comm]

theorem curvature_pos (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (hy : K *ᵥ y = Bᴴ *ᵥ d) (hn : d ⬝ᵥ (B *ᵥ z-g) ≠ 0) : 0 < Q K y := by
  apply (nonneg hk y).lt_of_ne
  intro he
  apply hn
  rw [← dual_pairing hu hy,(q_zero hk y).mp he.symm,dotProduct_zero]

theorem projected_pos (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Projected B Z g z d) (hy : K *ᵥ y = Bᴴ *ᵥ d) (hd : d ≠ 0) : 0 < Q K y :=
  curvature_pos hk hu hy (z := z) (by rw [projected_work h]; exact mt (l2_zero d).mp hd)

def step (K : Matrix V V ℝ) (x : V → ℝ) (n : ℝ) := n / Q K x

def gain (K : Matrix V V ℝ) (x : V → ℝ) (n : ℝ) := n^2 / Q K x

theorem gain_nonneg (hk : K.PosSemidef) (x : V → ℝ) (n : ℝ) :
    0 ≤ gain K x n := div_nonneg (sq_nonneg _) (nonneg hk _)

theorem line_expansion (hk : K.PosSemidef) {n : ℝ}
    (hn : v ⬝ᵥ (K *ᵥ x) = n) (a : ℝ) :
    Q K (v-a • x) = Q K v - 2*a*n + a^2*Q K x := by
  rw [q_sub hk,q_smul,mulVec_smul,dotProduct_smul,smul_eq_mul,hn]
  ring

theorem line_minimum (hk : K.PosSemidef) {n : ℝ}
    (hn : v ⬝ᵥ (K *ᵥ x) = n) (a : ℝ) :
    Q K (v-a • x) = Q K v - gain K x n + (a-step K x n)^2 * Q K x := by
  rw [line_expansion hk hn]
  unfold gain step
  by_cases he : Q K x = 0
  · have h0 : n = 0 := by rw [← hn,(q_zero hk _).mp he,dotProduct_zero]
    rw [h0,he]
    ring
  · field_simp
    ring

theorem damped_step (hk : K.PosSemidef) {n : ℝ}
    (hn : v ⬝ᵥ (K *ᵥ x) = n) (t : ℝ) :
    Q K (v-(t*step K x n) • x) = Q K v - t*(2-t)*gain K x n := by
  rw [line_expansion hk hn]
  unfold gain step
  by_cases he : Q K x = 0
  · simp [he]
  · field_simp
    ring

theorem exact_line (hk : K.PosSemidef) {n : ℝ}
    (hn : v ⬝ᵥ (K *ᵥ x) = n) :
    Q K (v-step K x n • x) = Q K v - gain K x n := by
  rw [line_minimum hk hn]
  ring

theorem minorant (hk : K.PosSemidef) {n : ℝ}
    (hn : v ⬝ᵥ (K *ᵥ x) = n) : gain K x n ≤ Q K v :=
  sub_nonneg.mp ((exact_line hk hn) ▸ (nonneg hk (v-step K x n • x)) :
    0 ≤ Q K v - gain K x n)

omit [Fintype J] in
theorem tangent_step (hw : B *ᵥ w = g) (hx : B *ᵥ x = 0) (a : ℝ) :
    B *ᵥ (w-a • x) = g := by rw [mulVec_sub,mulVec_smul,hx,smul_zero,sub_zero,hw]

theorem force_step (hz : Balance K B f z μ) (hy : K *ᵥ y = Bᴴ *ᵥ d) (a : ℝ) :
    Balance K B f (z-a • y) (μ+a • d) := by
  unfold Balance at *
  rw [mulVec_sub,mulVec_add,mulVec_smul,mulVec_smul,hy]
  rw [← hz]
  abel

theorem primal_pairing (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hx : B *ᵥ x = 0) (w : V → ℝ) :
    (w-u) ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ w-f) := by
  obtain ⟨_,ν,hν⟩ := hu
  rw [symmetric_work hk,mulVec_sub,dotProduct_sub,tested hν,hx,zero_dotProduct,
    sub_zero,dotProduct_sub]

theorem dual_decrease (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Projected B Z g z d) (hy : K *ᵥ y = Bᴴ *ᵥ d) (hd : d ≠ 0) :
    Q K (z-step K y (L2 d) • y-u) < Q K (z-u) := by
  have hp := projected_pos hk hu h hy hd
  rw [sub_right_comm,exact_line hk ((dual_pairing hu hy z).trans (projected_work h))]
  exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero (mt (l2_zero d).mp hd)) hp)

theorem simultaneous_bounds (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ)
    (hx : B *ᵥ x = 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) :
    let P := gain K x (x ⬝ᵥ (K *ᵥ w-f))
    let D := gain K y (d ⬝ᵥ (B *ᵥ z-g))
    P ≤ Q K (w-u) ∧ Q K (w-u) ≤ Q K (w-z)-D ∧
    D ≤ Q K (z-u) ∧ Q K (z-u) ≤ Q K (w-z)-P := by
  have hp := minorant hk (primal_pairing hk hu hx w)
  have hd := minorant hk (dual_pairing hu.1 hy z)
  rw [hypercircle hk hu hw hz]
  exact ⟨hp,by linarith only [hd],hd,by linarith only [hp]⟩

theorem gap_descent (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ)
    (hx : B *ᵥ x = 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) (s t : ℝ) :
    let p := x ⬝ᵥ (K *ᵥ w-f)
    let r := d ⬝ᵥ (B *ᵥ z-g)
    Q K ((w-(s * step K x p) • x)-(z-(t * step K y r) • y)) =
      Q K (w-z) - (s*(2-s)*gain K x p + t*(2-t)*gain K y r) := by
  dsimp only
  rw [hypercircle hk hu (tangent_step hw hx _) (force_step hz hy _),hypercircle hk hu hw hz,
    sub_right_comm w,sub_right_comm z,damped_step hk (primal_pairing hk hu hx w),
    damped_step hk (dual_pairing hu.1 hy z)]
  ring

theorem gap_contraction (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ)
    (hx : B *ᵥ x = 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) (s t ρ : ℝ)
    (ok : ρ * Q K (w-z) ≤ s*(2-s)*gain K x (x ⬝ᵥ (K *ᵥ w-f)) +
      t*(2-t)*gain K y (d ⬝ᵥ (B *ᵥ z-g))) :
    let p := x ⬝ᵥ (K *ᵥ w-f)
    let r := d ⬝ᵥ (B *ᵥ z-g)
    Q K ((w-(s * step K x p) • x)-(z-(t * step K y r) • y)) ≤
      (1-ρ) * Q K (w-z) := by
  dsimp only
  rw [gap_descent hk hu hw hz hx hy]
  linarith only [ok]

theorem shifted_bound (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ)
    (hx : B *ᵥ x = 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) (a b : ℝ) (v : V → ℝ) :
    lower K v (w-a • x) (z-b • y) ≤ Q K (v-u) ∧
    Q K (v-u) ≤ upper K v (w-a • x) (z-b • y) :=
  two_sided hk hu (tangent_step hw hx a) (force_step hz hy b) v

variable {I : Type} [Fintype I]
variable {X Y : I → V → ℝ} {D : I → J → ℝ} {C : ℝ}

def Splitting (K : Matrix V V ℝ) (X Y : I → V → ℝ) (C : ℝ) (e : V → ℝ) : Prop :=
  ∃ a b : I → ℝ,
    K *ᵥ e = K *ᵥ (∑ i, ((a i) • X i + (b i) • Y i)) ∧
    (∑ i, ((a i)^2*Q K (X i) + (b i)^2*Q K (Y i))) ≤ C * Q K e

def score (K : Matrix V V ℝ) (B : Matrix J V ℝ) (f : V → ℝ) (g : J → ℝ)
    (w z x y : V → ℝ) (d : J → ℝ) :=
  gain K x (x ⬝ᵥ (K *ᵥ w-f)) + gain K y (d ⬝ᵥ (B *ᵥ z-g))

theorem work_young (hk : K.PosSemidef) (v x : V → ℝ) (a C : ℝ) :
    2*C*(a*(v ⬝ᵥ (K *ᵥ x))) ≤ a^2*Q K x + C^2 * gain K x (v ⬝ᵥ (K *ᵥ x)) := by
  rcases (nonneg hk x).eq_or_lt with he|hp
  · rw [(q_zero hk x).mp he.symm,dotProduct_zero,gain,← he]
    simp
  · unfold gain
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [add_mul,mul_assoc (C^2),div_mul_cancel₀ _ hp.ne']
    linarith only [sq_nonneg (a * Q K x - C * (v ⬝ᵥ (K *ᵥ x)))]

theorem score_energy (hk : K.PosSemidef) (hw : B *ᵥ w = g)
    (hz : Balance K B f z μ) (hx : B *ᵥ x = 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) :
    score K B f g w z x y d =
      gain K x ((w-z) ⬝ᵥ (K *ᵥ x)) + gain K y ((w-z) ⬝ᵥ (K *ᵥ y)) := by
  have hp : (w-z) ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ w-f) := by
    rw [symmetric_work hk,mulVec_sub,dotProduct_sub,tested hz,hx,zero_dotProduct,
      sub_zero,dotProduct_sub]
  have hd : (w-z) ⬝ᵥ (K *ᵥ y) = -(d ⬝ᵥ (B *ᵥ z-g)) := by
    rw [← dual_pairing hw hy,← neg_sub z w,neg_dotProduct]
  simp only [hp,hd,score,gain,neg_sq]

theorem splitting_bound (hk : K.PosSemidef) (hc : 0 < C) (hs : Splitting K X Y C v) :
    Q K v ≤ C * ∑ i, (gain K (X i) (v ⬝ᵥ (K *ᵥ X i)) +
      gain K (Y i) (v ⬝ᵥ (K *ᵥ Y i))) := by
  obtain ⟨a,b,he,hcst⟩ := hs
  have hwork : Q K v =
      ∑ i, (a i*(v ⬝ᵥ (K *ᵥ X i)) + b i*(v ⬝ᵥ (K *ᵥ Y i))) := by
    rw [Q,he,mulVec_sum,dotProduct_sum]
    simp only [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hp (i : I) :
      2*C*(a i*(v ⬝ᵥ (K *ᵥ X i)) + b i*(v ⬝ᵥ (K *ᵥ Y i))) ≤
      ((a i)^2*Q K (X i) + (b i)^2*Q K (Y i)) +
      C^2*(gain K (X i) (v ⬝ᵥ (K *ᵥ X i)) + gain K (Y i) (v ⬝ᵥ (K *ᵥ Y i))) := by
    linarith only [work_young hk v (X i) (a i) C, work_young hk v (Y i) (b i) C]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [← Finset.mul_sum,← hwork,Finset.sum_add_distrib,← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [h,hcst]

theorem score_bound (hk : K.PosSemidef) (hw : B *ᵥ w = g)
    (hz : Balance K B f z μ) (hx : ∀ i, B *ᵥ X i = 0)
    (hy : ∀ i, K *ᵥ Y i = Bᴴ *ᵥ D i) (hc : 0 < C) (hs : Splitting K X Y C (w-z)) :
    Q K (w-z) ≤ C * ∑ i, score K B f g w z (X i) (Y i) (D i) := by
  convert splitting_bound hk hc hs using 2
  exact Finset.sum_congr rfl (fun i _ => score_energy hk hw hz (hx i) (hy i))

section Greedy
variable [Nonempty I]

def Maximum (F : I → ℝ) (i : I) : Prop := ∀ j, F j ≤ F i

theorem has_max (F : I → ℝ) : ∃ i, Maximum F i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ j)⟩

omit [Nonempty I] in
theorem greedy_bound (hk : K.PosSemidef) (hw : B *ᵥ w = g)
    (hz : Balance K B f z μ) (hx : ∀ i, B *ᵥ X i = 0)
    (hy : ∀ i, K *ᵥ Y i = Bᴴ *ᵥ D i) (hc : 0 < C) (hs : Splitting K X Y C (w-z))
    {i : I} (hm : Maximum (fun j => score K B f g w z (X j) (Y j) (D j)) i) :
    Q K (w-z) ≤ (C * Fintype.card I) * score K B f g w z (X i) (Y i) (D i) := by
  apply (score_bound hk hw hz hx hy hc hs).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  simpa only [Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
    (fun j => score K B f g w z (X j) (Y j) (D j)) _ (fun j _ => hm j)


def PairStep (K : Matrix V V ℝ) (B : Matrix J V ℝ) (f : V → ℝ) (g : J → ℝ)
    (X Y : I → V → ℝ) (D : I → J → ℝ) (w z w' z' : V → ℝ) (μ μ' : J → ℝ) : Prop :=
  ∃ i, Maximum (fun j => score K B f g w z (X j) (Y j) (D j)) i ∧
    w' = w-step K (X i) (X i ⬝ᵥ (K *ᵥ w-f)) • X i ∧
    z' = z-step K (Y i) (D i ⬝ᵥ (B *ᵥ z-g)) • Y i ∧
    μ' = μ+step K (Y i) (D i ⬝ᵥ (B *ᵥ z-g)) • D i

theorem pair_exists (K : Matrix V V ℝ) (B : Matrix J V ℝ) (f : V → ℝ) (g : J → ℝ)
    (X Y : I → V → ℝ) (D : I → J → ℝ) (w z : V → ℝ) (μ : J → ℝ) :
    ∃ w' z' μ', PairStep K B f g X Y D w z w' z' μ μ' := by
  obtain ⟨i,hi⟩ := has_max (fun j => score K B f g w z (X j) (Y j) (D j))
  exact ⟨_,_,_,i,hi,rfl,rfl,rfl⟩

omit [Nonempty I] [Fintype I] in
theorem pair_preserves (hw : B *ᵥ w = g) (hz : Balance K B f z μ)
    (hx : ∀ i, B *ᵥ X i = 0) (hy : ∀ i, K *ᵥ Y i = Bᴴ *ᵥ D i)
    {w' z' : V → ℝ} {μ' : J → ℝ} (h : PairStep K B f g X Y D w z w' z' μ μ') :
    B *ᵥ w' = g ∧ Balance K B f z' μ' := by
  obtain ⟨i,_,rfl,rfl,rfl⟩ := h
  exact ⟨tangent_step hw (hx i) _,force_step hz (hy i) _⟩

theorem card_scale (hc : 1 ≤ C) : 1 ≤ C * (Fintype.card I : ℝ) :=
  one_le_mul_of_one_le_of_one_le hc (by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos))

theorem pair_contracts (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ)
    (hx : ∀ i, B *ᵥ X i = 0) (hy : ∀ i, K *ᵥ Y i = Bᴴ *ᵥ D i)
    (hc : 1 ≤ C) (hs : Splitting K X Y C (w-z)) {w' z' : V → ℝ} {μ' : J → ℝ}
    (h : PairStep K B f g X Y D w z w' z' μ μ') :
    Q K (w'-z') ≤ (1-1/(C * Fintype.card I)) * Q K (w-z) := by
  obtain ⟨i,hi,rfl,rfl,rfl⟩ := h
  have ha := greedy_bound hk hw hz hx hy (lt_of_lt_of_le zero_lt_one hc) hs hi
  have hp := lt_of_lt_of_le zero_lt_one (card_scale (I := I) hc)
  have hb : 1/(C*Fintype.card I) * Q K (w-z) ≤
      score K B f g w z (X i) (Y i) (D i) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hp,mul_comm _ (C*Fintype.card I)]
    exact ha
  have hd := gap_descent hk hu hw hz (hx i) (hy i) 1 1
  norm_num only [one_mul,show (2:ℝ)-1 = 1 by norm_num] at hd
  rw [hd]
  unfold score at hb
  linarith only [hb]

open Filter Topology

theorem pair_convergence (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hx : ∀ i, B *ᵥ X i = 0) (hy : ∀ i, K *ᵥ Y i = Bᴴ *ᵥ D i)
    (hc : 1 ≤ C) (hs : ∀ e, Splitting K X Y C e)
    (W T : ℕ → V → ℝ) (M : ℕ → J → ℝ)
    (hw : B *ᵥ W 0 = g) (hz : Balance K B f (T 0) (M 0))
    (it : ∀ n, PairStep K B f g X Y D (W n) (T n) (W (n+1)) (T (n+1)) (M n) (M (n+1))) :
    (∀ n, Q K (W n-T n) ≤ (1-1/(C*Fintype.card I))^n * Q K (W 0-T 0)) ∧
    Tendsto (fun n => Q K (W n-u)) atTop (𝓝 0) ∧
    Tendsto (fun n => Q K (T n-u)) atTop (𝓝 0) := by
  let E := fun n => Q K (W n-T n)
  let q : ℝ := 1-1/(C*Fintype.card I)
  have hp := card_scale (I := I) hc
  have hpos := lt_of_lt_of_le zero_lt_one hp
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by rwa [one_mul]))
  have hlt : q < 1 := sub_lt_self _ (div_pos zero_lt_one hpos)
  have ok (n : ℕ) : B *ᵥ W n = g ∧ Balance K B f (T n) (M n) := by
    induction n with
    | zero => exact ⟨hw,hz⟩
    | succ n ih => exact pair_preserves ih.1 ih.2 hx hy (it n)
  have hr (n : ℕ) : E (n+1) ≤ q*E n :=
    pair_contracts hk hu (ok n).1 (ok n).2 hx hy hc (hs _) (it n)
  have hlim := DDM.Error.exact_limit hq hlt (fun n => nonneg hk (W n-T n)) hr
  have hbound (n : ℕ) := gap_bound hk hu (ok n).1 (ok n).2
  refine ⟨?_,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => nonneg hk _) (fun n => (hbound n).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => nonneg hk _) (fun n => (hbound n).2)⟩
  intro n
  have h := DDM.Error.tube hq hlt (e := E) (ε := 0) (by simpa using hr) n
  simpa only [zero_div,zero_mul,add_zero] using h

end Greedy

open Filter Topology

def Reconstruction (K : Matrix V V ℝ) (X Y A H : I → V → ℝ) : Prop :=
  K = ∑ i, (vecMulVec (K *ᵥ X i) (K *ᵥ A i) + vecMulVec (K *ᵥ Y i) (K *ᵥ H i))

def budget (K : Matrix V V ℝ) (X Y A H : I → V → ℝ) :=
  max 1 (∑ i, (Q K (A i)*Q K (X i) + Q K (H i)*Q K (Y i)))

theorem outer (x y v : V → ℝ) : vecMulVec x y *ᵥ v = (v ⬝ᵥ y) • x := by
  rw [vecMulVec_mulVec,dotProduct_comm]
  funext i
  exact mul_comm (x i) (v ⬝ᵥ y)

theorem frame_bound (hk : K.PosSemidef) {A H : I → V → ℝ}
    (hr : Reconstruction K X Y A H) (v : V → ℝ) :
    Splitting K X Y (budget K X Y A H) v := by
  refine ⟨fun i => v ⬝ᵥ (K *ᵥ A i),fun i => v ⬝ᵥ (K *ᵥ H i),?_,?_⟩
  · have h := congrArg (fun M : Matrix V V ℝ => M *ᵥ v) hr
    simpa only [sum_mulVec,add_mulVec,outer,mulVec_sum,mulVec_add,mulVec_smul] using h
  · unfold budget
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (nonneg hk v))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [add_mul]
    apply add_le_add
    · have h := mul_le_mul_of_nonneg_right (q_cauchy hk v (A i)) (nonneg hk (X i))
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_right (q_cauchy hk v (H i)) (nonneg hk (Y i))
      linarith only [h]

theorem frame_convergence [Nonempty I] (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hx : ∀ i, B *ᵥ X i = 0) (hy : ∀ i, K *ᵥ Y i = Bᴴ *ᵥ D i)
    {A H : I → V → ℝ} (hr : Reconstruction K X Y A H)
    (W T : ℕ → V → ℝ) (M : ℕ → J → ℝ)
    (hw : B *ᵥ W 0 = g) (hz : Balance K B f (T 0) (M 0))
    (it : ∀ n, PairStep K B f g X Y D (W n) (T n) (W (n+1)) (T (n+1)) (M n) (M (n+1))) :
    (∀ n, Q K (W n-T n) ≤
      (1-1/(budget K X Y A H * Fintype.card I))^n * Q K (W 0-T 0)) ∧
    Tendsto (fun n => Q K (W n-u)) atTop (𝓝 0) ∧
    Tendsto (fun n => Q K (T n-u)) atTop (𝓝 0) :=
  pair_convergence hk hu hx hy (le_max_left _ _) (frame_bound hk hr) W T M hw hz it

end DDM.Equilibration
```

</details>

## Exact experiment and figure source

<details>
<summary>examples.py · independent assembly and exact checks</summary>

```python examples.py
"""Exact P1 elasticity. Run with Python and SymPy 1.14.0, without -O."""
from itertools import permutations, product
from math import factorial
import sympy as s

if not __debug__:
    raise SystemExit("Assertions required")

def inv(M):
    return M.inv(method="DM")

def mesh(d, height):
    # Three unit-width strips. Only the left end is clamped.
    shape = [3, height] + ([1] if d == 3 else [])
    nodes = list(product(*(range(n+1) for n in shape)))
    cells = []
    for corner in product(*(range(n) for n in shape)):
        for perm in permutations(range(d)):
            p = list(corner)
            simplex = [tuple(p)]
            for j in perm:
                p[j] += 1
                simplex.append(tuple(p))
            cells.append((corner[0], simplex))
    return nodes, cells

def element(v, m):
    # lambda = mu = m, unit depth for plane strain.
    d = len(v)-1
    P = s.Matrix([[1,*p] for p in v])
    volume = abs(P.det())/s.Integer(factorial(d))
    gradients = inv(P)[1:,:]
    strains = []
    for i in range(d+1):
        for a in range(d):
            grad = s.eye(d)[:,a]*gradients[:,i].T
            strains.append((grad+grad.T)/2)
    A = s.Matrix(len(strains),len(strains),lambda i,j:
        volume*m*(s.trace(strains[i])*s.trace(strains[j])+
                  2*s.trace(strains[i]*strains[j])))
    return A

def assemble(d, nodes, cells, moduli):
    dofs = [(p,j) for p in nodes if p[0] for j in range(d)]
    index = {q:i for i,q in enumerate(dofs)}
    K, f = s.zeros(len(dofs)),s.zeros(len(dofs),1)
    for strip,v in cells:
        A = element(v,moduli[strip])
        targets = [index.get((p,j)) for p in v for j in range(d)]
        for i,r in enumerate(targets):
            if r is not None:
                for j,c in enumerate(targets):
                    if c is not None:
                        K[r,c] += A[i,j]
        # Constant end traction (1, 1/3[, -1/5]) on x=3.
        face = [p for p in v if p[0]==3]
        if len(face)==d:
            for p in face:
                for j in range(d):
                    f[index[p,j]] += s.Rational(1,[1,3,-5][j]*factorial(d))
    return K,f,dofs

def test(d, height, moduli):
    nodes,cells = mesh(d,height)
    A,b,global_dofs = assemble(d,nodes,cells,moduli)
    parts = [assemble(d,[p for p in nodes if a<=p[0]<=a+1],
                      [(k,v) for k,v in cells if k==a],moduli) for a in range(3)]
    K = s.diag(*(p[0] for p in parts))
    f = s.Matrix.vstack(*(p[1] for p in parts))
    n = K.rows
    copies = [(a,p,j) for a,(_,_,dofs) in enumerate(parts) for p,j in dofs]
    R = s.zeros(n,A.rows)
    links = []
    for c,q in enumerate(global_dofs):
        rows = [i for i,(_,p,j) in enumerate(copies) if (p,j)==q]
        for i in rows:
            R[i,c] = 1
        if len(rows)==2:
            links.append(rows)
    B = s.zeros(len(links),n)
    for j,(p,q) in enumerate(links):
        B[j,p],B[j,q] = 1,-1
    assert B*R==s.zeros(B.rows,R.cols) and n==A.rows+B.rows
    assert R.T*K*R==A and R.T*f==b
    L,T = A.LDLdecomposition(hermitian=False)
    assert K==K.T and L*T*L.T==A and all(t>0 for t in T.diagonal())
    assert T.is_diagonal()
    u = R*inv(A)*b
    assert R.T*(K*u-f)==s.zeros(A.rows,1)
    modes = []
    for a in (1,2):
        for j in range(d):
            modes.append([int(t==a and r==j) for t,p,r in copies])
        for j in range(d):
            for k in range(j+1,d):
                modes.append([int(t==a)*(int(r==k)*p[j]-int(r==j)*p[k])
                              for t,p,r in copies])
    Z = s.Matrix(modes).T
    assert K*Z==s.zeros(n,Z.cols)
    C = B*Z
    Cleft = inv(C.T*C)*C.T
    P = s.eye(B.rows)-C*Cleft
    W = B.T*inv(B*B.T)
    # A block diagonal gauge, applied only to compatible loads.
    N = inv(K+Z*Z.T)
    assert K*N*K==K
    mu0 = Cleft.T*(Z.T*f)
    z0 = N*(f-B.T*mu0)
    assert K*z0+B.T*mu0==f and C.T*mu0==Z.T*f
    mu_ref = W.T*(f-K*u)
    assert K*u+B.T*mu_ref==f
    def q(v):
        return v.dot(K*v)
    def l2(v):
        return v.dot(v)
    ref = q(u)
    assert ref>0
    def circle(w,z,mu,v):
        assert B*w==s.zeros(B.rows,1) and K*z+B.T*mu==f
        G = q(w-z)
        assert G==q(w-u)+q(z-u)
        a = q(2*v-w-z)
        # Equivalent to the two square-root inequalities.
        assert (4*q(v-u)-a-G)**2 <= 4*a*G
        return G
    def fmt(x):
        return f"{float(x):.6g}"
    print("problem",d,"cells",len(cells),"moduli",moduli,
          "dofs",A.rows,n,"jumps",B.rows,"modes",Z.cols,"energy",ref)
    # One unit of translation on the last free strip leaves K*v unchanged.
    test_v = u+Z[:,Z.cols//2]
    p = W*(B*test_v)
    assert q(test_v-u)==0 and l2(p)>0 and K*test_v+B.T*mu_ref==f
    assert P*B*test_v==s.zeros(B.rows,1)
    assert test_v-Z*Cleft*(B*test_v)==u
    # Duplicate all jump rows and scale both copies differently.
    B2 = s.Matrix.vstack(B,2*B)
    y = inv(B*B.T)*(B*test_v)
    assert B2.T*s.Matrix.vstack(y/5,2*y/5)==p and B2*(test_v-p)==s.zeros(B2.rows,1)
    assert l2(B2*test_v)==5*l2(B*test_v)
    print("rigid shift: jump2,repair2,duplicated jump2",l2(B*test_v),l2(p),l2(B2*test_v))

    # Two independent coordinate families. Empty slots contribute no gain.
    D = s.Matrix.hstack(*C.T.nullspace())
    Y = N*B.T*D
    assert K*Y==B.T*D
    F = R.row_join(Y)
    gram = F.T*K*F
    dual = F*inv(gram)
    assert K*F*dual.T*K==K
    budget = max(1,sum(q(F[:,i])*q(dual[:,i]) for i in range(F.cols)))
    count = max(R.cols,Y.cols)
    rate = 1-1/(budget*count)
    print("frame",R.cols,Y.cols,"budget",fmt(budget),"rate",fmt(rate))
    def col(mat,i):
        return mat[:,i] if i<mat.cols else s.zeros(mat.rows,1)
    def search(x,numerator):
        k = q(x)
        if k==0:
            assert numerator==0
            return s.Integer(0),s.Integer(0)
        assert k>0
        return numerator/k,numerator**2/k
    basis = [(col(R,i),col(Y,i),col(D,i)) for i in range(count)]
    w,z,mu = s.zeros(n,1),z0,mu0
    for k in range(13):
        G = circle(w,z,mu,(2*w+z+test_v)/4)
        residual,jump = K*w-f,B*z
        trials = []
        for i,(x,y,direction) in enumerate(basis):
            a,U = search(x,x.dot(residual))
            h,V = search(y,direction.dot(jump))
            trials.append((U+V,-i,a,h,U,V))
        gain,neg_i,a,h,U,V = max(trials)
        x,y,direction = basis[-neg_i]
        primary,secondary = q(w-u),q(z-u)
        assert U<=primary<=G-V and V<=secondary<=G-U
        assert G<=budget*sum(t[0] for t in trials)<=budget*count*gain
        if k in (0,1,4,8,12):
            print("pair",k,*map(fmt,[G/ref,primary/ref,secondary/ref,U/ref,(G-V)/ref]))
        w,z,mu = w-a*x,z-h*y,mu+h*direction
        assert q(w-z)==G-gain and q(w-z)<=rate*G
    print("paired checks passed")

    # Independent projected steepest descent on the dual side.
    history,fields = [],None
    z,mu = z0,mu0
    for k in range(7):
        r = B*z
        dr = P*r
        polished = z-Z*Cleft*r
        assert B*polished==dr and dr.dot(r)==l2(dr)
        assert q(polished-u)==q(z-u)
        w = polished-W*dr
        G = circle(w,polished,mu,z)
        E = q(polished-u)
        repair2 = l2(W*dr)
        assert repair2<=E+repair2<=G+repair2
        if k in (0,1,3,6):
            print("dual",k,*map(fmt,[l2(r),l2(dr),repair2,E/ref,G/ref]))
        if k==1 and d==2:
            def field(r):
                vals = {(p,a):r[i] for i,(_,p,a) in enumerate(copies)}
                return [vals.get((p,0),0) for p in nodes]
            fields = (nodes,[[nodes.index(p) for p in v] for _,v in cells],field(u),field(w))
        if dr==s.zeros(dr.rows,1):
            assert polished==u
            break
        y = N*B.T*dr
        assert K*y==B.T*dr
        h,drop = search(y,l2(dr))
        history.append([drop/ref,E/ref,G/ref])
        z,mu = z-h*y,mu+h*dr
        assert q(z-u)==E-drop<E and K*z+B.T*mu==f
    print("projected checks passed")
    return history,fields

def run_cases():
    return [test(2,2,[1,1,1]),test(2,2,[1,50,2]),test(3,1,[1,5,2])]

if __name__ == "__main__":
    run_cases()
```

</details>

<details>
<summary>fields.py · six panels and common legend</summary>

```python fields.py
"""Run beside examples.py to regenerate both vector and raster figures."""
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogFormatterMathtext
from examples import run_cases

def draw(cases):
    mpl.rcParams.update({
        "font.family":"serif","font.serif":["Times New Roman","Liberation Serif","DejaVu Serif"],
        "font.size":9,"axes.titlesize":9,"mathtext.fontset":"stix","axes.linewidth":0.58,
        "xtick.labelsize":8,"ytick.labelsize":8,"xtick.major.size":2.5,"ytick.major.size":2.5,
        "xtick.major.width":0.55,"ytick.major.width":0.55,"axes.labelpad":2.5,
        "text.color":"#162e42","axes.edgecolor":"#263d50","axes.labelcolor":"#162e42",
        "svg.hashsalt":"elasticity-ddm","svg.fonttype":"path","pdf.fonttype":42})
    fig = plt.figure(figsize=(7.38,5.12),facecolor="white")
    lefts = [.081,.404,.727]
    width = .246
    pts,tri,u,w = cases[1][1]
    pts,tri,u,w = [np.array(a,dtype=float) for a in (pts,tri,u,w)]
    tri = tri.astype(int)
    maps = []
    for i,(name,vals) in enumerate(zip(
            ("(a)  Monolithic solve","(b)  Repaired field, $k=1$","(c)  Signed difference"),(u,w,w-u))):
        ax = fig.add_axes([lefts[i],.695,width,.237])
        lev = np.linspace(-.2,1.1,40) if i!=2 else np.linspace(-.025,.025,41)
        assert min(vals)>=lev[0] and max(vals)<=lev[-1]
        mesh = ax.tricontourf(*pts.T,tri,vals,levels=lev,cmap="viridis" if i!=2 else "RdBu_r")
        maps.append(mesh)
        ax.triplot(*pts.T,tri,color="#17283c" if i==2 else "white",alpha=.55,lw=.45)
        for j in (1,2):
            ax.axvline(j,color="#101e2e",lw=.8,ls=(0,(3,2)))
        ax.set(xlim=(0,3),ylim=(0,2),xticks=range(4),yticks=range(3),aspect="equal")
        ax.set_title(name,loc="left",pad=7)
        ax.tick_params(pad=2)
        ax.set_xlabel("$x$",labelpad=.35)
        if i==0:
            ax.set_ylabel("$y$")

    for index,start,span,ticks,label in (
            (0,.131,.47,[-.2,0,.2,.4,.6,.8,1.1],"Horizontal displacement"),
            (2,.727,width,[-.025,0,.025],"Signed difference")):
        cb = fig.colorbar(maps[index],cax=fig.add_axes([start,.566,span,.017]),
                          orientation="horizontal",ticks=ticks)
        cb.ax.tick_params(pad=2,length=2)
        cb.set_label(label,labelpad=1.5)
    names = ["(d)  Uniform plane strain","(e)  Layered plane strain","(f)  Layered 3D solid"]
    for i,(hist,_) in enumerate(cases):
        ax = fig.add_axes([lefts[i],.163,width,.24])
        y = np.array(hist,float).T
        x = np.arange(y.shape[1])
        assert np.all((0<y[0]) & (y[0]<=y[1]) & (y[1]<=y[2]))
        ax.fill_between(x,y[0],y[2],color="#c1dbe1",alpha=.48,lw=0)
        for j,c,m,style,title in [
                (2,"#bc4e16","s","--","Upper bound"),
                (0,"#007967","^","-.","Lower bound"),
                (1,"#172e55","o","-","Reference error")]:
            ax.plot(x,y[j],style,color=c,lw=1.02,marker=m,ms=3.6,mew=.75,
                    mfc=c if j==1 else "white",label=title)
        ax.set_yscale("log")
        ax.set(xlim=(-.2,6.2),ylim=(5e-7,8),xticks=range(7),yticks=[1,1e-2,1e-4,1e-6])
        ax.yaxis.set_major_formatter(LogFormatterMathtext())
        ax.set_title(names[i],loc="left",pad=7)
        ax.set_xlabel("Dual step")
        if i==0:
            ax.set_ylabel("Relative energy")
        ax.minorticks_off()
        ax.spines[["right","top"]].set_visible(False)
        ax.grid(axis="y",color="#aebdc9",lw=.4,alpha=.55)
        ax.set_axisbelow(True)
    handles,labels = ax.get_legend_handles_labels()
    order = [1,2,0]
    fig.legend([handles[i] for i in order],[labels[i] for i in order],
               loc="lower center",bbox_to_anchor=(.5,.001),ncol=3,frameon=False,
               columnspacing=2.7,handletextpad=.6,handlelength=2.8)
    # Black labels and axes. Retain line colors, field values and white overlays.
    for pane in fig.axes:
        pane.tick_params(axis="both", which="both", colors="black")
        for spine in pane.spines.values():
            spine.set_edgecolor("black")
    for text in fig.findobj(mpl.text.Text):
        if mpl.colors.to_hex(text.get_color()) != "#ffffff":
            text.set_color("black")
    fig.savefig("elasticity.svg",metadata={"Date":None})
    fig.savefig("elasticity.png",dpi=600)
    plt.close(fig)

if __name__ == "__main__":
    draw(run_cases())
```

</details>
