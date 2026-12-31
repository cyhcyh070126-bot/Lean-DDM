# Equal Krylov spaces, different GMRES iterates

[Mathematical guide](README.md) · [All body paths](Paths.md) · [Source below](#lean-source)

Consider a one-dimensional Poisson stiffness matrix with four interior nodes, homogeneous Dirichlet boundary conditions and unit element stiffness. The calculation uses the exact discrete matrix. It starts after finite element assembly.

## Krylov spaces under restriction

Use $A$ for the **left-preconditioned** full operator, $R$ for restriction, $P$ for injection and $B=RAP$. If $RA=BR$, induction gives $RA^jr=B^jRr$. Taking finite linear spans proves

$$
R\mathcal K_m(A,r)=\mathcal K_m(B,Rr)
$$

for all $m$, including zero. This is `restriction`. The proof applies to any real vector spaces. Offsets for a nonzero initial guess are handled by adding the restricted initial vector.

A sufficient condition for the full minimizer to restrict to a reduced minimizer is the following relation on attainable residuals, for some $\alpha>0$ and $\beta\in\mathbb R$.

```math
\begin{gathered} F(r-Av)=\alpha G(R(r-Av))+\beta\\[7pt]
(v\in\mathcal K_m(A,r)). \end{gathered}
```

Indeed each reduced competitor has a full preimage in the Krylov space. Compare the objectives and divide by $\alpha$. The Lean theorem `agreement` assumes the existence of a minimizing full correction and makes no uniqueness claim. With squared Euclidean norms this condition holds, for example, when the missing squared norm is constant throughout the search.

## Exact restricted additive Schwarz on four unknowns

Let $K=\mathrm{tridiag}(-1,2,-1)$ and $f=(2,-2/3,-2/3,2)^T$. Solve the principal triples $(1,2,3)$ and $(2,3,4)$ exactly. Keep rows 1 and 2 of the first patch and rows 3 and 4 in global numbering from the second. This defines $M^{-1}$, with $A=M^{-1}K$. The two-sided inverse of either local block is checked by `exact_local`.

```math
\begin{aligned} A x=\bigl(&x_1-x_4/4,\ x_2-x_4/2,\\[7pt] &x_3-x_1/2,\ x_4-x_1/4\bigr)^T. \end{aligned}
```

Transfer nodes 1 and 4 carry the data needed from outside each patch. With $Rx=(x_1,x_4)$ and $Py=(y_1,0,0,y_2)$, `intertwines` verifies $RA=RAPR$ for all $x$. The theorem `matched` proves the Krylov-space identity for every dimension. Starting at zero gives $r=M^{-1}f=(1,0,0,1)^T$. The first GMRES steps minimize the following squared residuals along $ar$ and $aRr$.

```math
\begin{aligned}
F(a)&=\|r-A(ar)\|_2^2
\\[6pt]&=2(1-3a/4)^2+2(a/2)^2
\\[6pt]&=\frac8{13}+\frac{13}8(a-12/13)^2,\\[0.95em]
G(a)&=\|Rr-B(aRr)\|_2^2
\\[6pt]&=2(1-3a/4)^2
\\[6pt]&=\frac98(a-4/3)^2.
\end{aligned}
```

| Step length | Full squared residual | Restricted squared residual |
| --- | ---: | ---: |
| $12/13$ | $8/13$ | $32/169$ |
| $4/3$ | $8/9$ | $0$ |

The missing contribution $a^2/2$ varies along the search line. Both minimizers are unique and have different traces (`objectives` and `different`). The exact full solution is $(4/3,2/3,2/3,4/3)^T$ (`exact_field`). The reduced step has the right trace. Its zero extension has the wrong interior. Interior reconstruction matters even when the trace is exact.

## Sources and scope

[Saad and Schultz, 1986](../SolverBridge/Sources.md#gm58) supply the residual minimization principle. [Cai and Sarkis, 1999](../SolverBridge/Sources.md#ca58) supply the restricted injection construction. In [Chaouqui et al., equation (3.3), PDF p. 5](https://arxiv.org/pdf/2103.16999#page=5), the restriction preserves the information used by RAS. [Theorem 3.3 and the following paragraph, PDF p. 7](https://arxiv.org/pdf/2103.16999#page=7) already distinguish correspondence of spaces from agreement of GMRES iterates. The four-node calculation illustrates that distinction and supplies a checkable witness. It does not contradict the paper. The Lean proof uses exact arithmetic and contains no floating-point Arnoldi analysis.

## Lean source

`rebuild.py` extracts this block as `KrylovTrace.lean`. The source imports the pinned DDM core. The dedicated CI step checks this block and the [extensions](Transfer.md) without requiring the other supplementary modules. The [paths](Paths.md) show the constants that the proofs actually use.

```lean4 KrylovTrace
module
public import DDM

@[expose] public section
noncomputable section
open Matrix
namespace DDM.KrylovTrace

section General
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable (A : V →ₗ[ℝ] V) (B : U →ₗ[ℝ] U) (R : V →ₗ[ℝ] U)

def space (T : V →ₗ[ℝ] V) (x : V) (m : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (fun i : Fin m => T^[i.val] x))

theorem powers (h : ∀ x, R (A x) = B (R x)) (x : V) (k : ℕ) :
    R (A^[k] x) = B^[k] (R x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

theorem restriction (h : ∀ x, R (A x) = B (R x)) (x : V) (k : ℕ) :
    (space A x k).map R = space B (R x) k := by
  unfold space
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact powers A B R h x i.val

theorem agreement (h : ∀ x, R (A x) = B (R x)) (r : V) (m : ℕ)
    (F : V → ℝ) (G : U → ℝ) (a b : ℝ) (ha : 0 < a)
    (metric : ∀ v ∈ space A r m, F (r - A v) = a * G (R (r - A v)) + b)
    (v : V) (hv : v ∈ space A r m)
    (minimizes : ∀ w ∈ space A r m, F (r - A v) ≤ F (r - A w)) :
    R v ∈ space B (R r) m ∧
      ∀ z ∈ space B (R r) m, G (R r - B (R v)) ≤ G (R r - B z) := by
  rw [← restriction A B R h]
  refine ⟨Submodule.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
  have le := minimizes w hw
  rw [metric v hv, metric w hw, map_sub, map_sub, h, h] at le
  exact le_of_mul_le_mul_left (le_of_add_le_add_right le) ha

end General

abbrev Full := Fin 4 → ℝ
abbrev Face := Fin 2 → ℝ
abbrev Patch := Fin 3 → ℝ

def stiffness (x : Full) : Full :=
  ![2*x 0-x 1, 2*x 1-x 0-x 2, 2*x 2-x 1-x 3, 2*x 3-x 2]

def localK (x : Patch) : Patch := ![2*x 0-x 1, 2*x 1-x 0-x 2, 2*x 2-x 1]
def solve (f : Patch) : Patch :=
  ![(3*f 0+2*f 1+f 2)/4, (2*f 0+4*f 1+2*f 2)/4, (f 0+2*f 1+3*f 2)/4]

theorem exact_local (x : Patch) : localK (solve x) = x ∧ solve (localK x) = x := by
  constructor <;> funext i <;> fin_cases i <;> simp [solve,localK] <;> ring

def ras (f : Full) : Full :=
  let u := solve ![f 0, f 1, f 2]
  let v := solve ![f 1, f 2, f 3]
  ![u 0,u 1,v 1,v 2]

def lhs (x : Full) : Full := ras (stiffness x)
def trace (x : Full) : Face := ![x 0,x 3]
def liftFace (y : Face) : Full := ![y 0,0,0,y 1]
def reduced (y : Face) : Face := trace (lhs (liftFace y))
def load : Full := ![2,-2/3,-2/3,2]
def rhs := ras load

theorem action (x : Full) :
    lhs x = ![x 0-x 3/4, x 1-x 3/2, x 2-x 0/2, x 3-x 0/4] := by
  funext i
  fin_cases i <;> simp [lhs,ras,solve,stiffness] <;> ring

theorem intertwines (x : Full) : trace (lhs x) = reduced (trace x) := by
  rw [reduced,action,action]
  rfl

def fullOp : Full →ₗ[ℝ] Full where
  toFun := lhs
  map_add' x y := by
    simp only [action]
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a x := by
    simp only [action]
    funext i
    fin_cases i <;> simp <;> ring

def R : Full →ₗ[ℝ] Face where
  toFun := trace
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

def P : Face →ₗ[ℝ] Full where
  toFun := liftFace
  map_add' x y := by funext i; fin_cases i <;> simp [liftFace]
  map_smul' a x := by funext i; fin_cases i <;> simp [liftFace]

def faceOp := R.comp (fullOp.comp P)

theorem matched (k : ℕ) : (space fullOp rhs k).map R = space faceOp (R rhs) k :=
  restriction fullOp faceOp R intertwines rhs k

theorem rhs_value : rhs = ![1,0,0,1] := by
  funext i
  fin_cases i <;> norm_num [rhs,load,ras,solve]

theorem exact_field :
    stiffness ![4/3,2/3,2/3,4/3] = load ∧
      reduced ((4/3 : ℝ) • (trace rhs)) = trace rhs := by
  constructor
  · funext i
    fin_cases i <;> norm_num [stiffness,load]
  · rw [reduced,action,rhs_value]
    funext i
    fin_cases i <;> norm_num [trace,liftFace]

def volume (a : ℝ) : ℝ := ∑ i, (rhs i - lhs (a • rhs) i)^2
def skeleton (a : ℝ) : ℝ := ∑ i, (trace rhs i - reduced (a • trace rhs) i)^2

theorem objectives (a : ℝ) :
    volume a = 8/13 + 13/8*(a-12/13)^2 ∧
    skeleton a = 9/8*(a-4/3)^2 := by
  unfold volume skeleton reduced
  simp only [action,rhs_value]
  constructor <;> simp [trace,liftFace,Fin.sum_univ_succ] <;> ring

theorem different :
    (∀ a, volume (12/13) ≤ volume a ∧ (volume a = volume (12/13) ↔ a = 12/13)) ∧
    (∀ a, skeleton (4/3) ≤ skeleton a ∧ (skeleton a = skeleton (4/3) ↔ a = 4/3)) ∧
    trace ((12/13 : ℝ) • rhs) ≠ (4/3 : ℝ) • trace rhs := by
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [(objectives _).1,(objectives a).1]
    norm_num [sub_eq_zero]
    exact sq_nonneg _
  · intro a
    rw [(objectives _).2,(objectives a).2]
    norm_num [sub_eq_zero]
    exact sq_nonneg _
  · intro e
    have h := congrFun e 0
    norm_num [trace,rhs_value] at h

end DDM.KrylovTrace

namespace DDM.KrylovTrace.Family

open Filter Topology

def missing (m : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (m+1), (i:ℝ)^2) - ((m:ℝ)-1)^2

theorem squares (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (i:ℝ)^2) = (m:ℝ)*(m+1)*(2*m+1)/6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem cubic {m : ℕ} (hm : 2 ≤ m) : (m:ℝ)^3/6 ≤ missing m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold missing
  rw [squares]
  nlinarith [pow_nonneg (sub_nonneg.mpr h) 3, sq_nonneg ((m:ℝ)-2)]

/-- The argument is the step divided by the skeleton-optimal step (m+2)/3. -/
def full (m : ℕ) (t : ℝ) := 2 * ((1-t)^2 + missing m*(t/3)^2)
def face (t : ℝ) := 2*(1-t)^2
def ratio (m : ℕ) : ℝ := 9 / (9 + missing m)

theorem excess {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    full m t - full m (ratio m) =
      (2*(9+missing m)/9)*(t-ratio m)^2 := by
  have h := cubic hm
  have hn : 0 < 9 + missing m := by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]
  unfold full ratio
  field_simp
  ring

theorem unique {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    (full m t ≤ full m (ratio m) ↔ t = ratio m) ∧
    (face t ≤ face 1 ↔ t = 1) := by
  have hn : 0 < 9 + missing m := by
    linarith [cubic hm,pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]
  constructor
  · rw [← sub_nonpos, excess hm]
    constructor
    · intro h
      by_contra hne
      exact (mul_pos (by positivity : 0 < 2*(9+missing m)/9)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).not_ge h
    · rintro rfl
      simp
  · unfold face
    constructor
    · intro h
      nlinarith [sq_nonneg (1-t)]
    · rintro rfl
      exact le_rfl

theorem separation {m : ℕ} (hm : 2 ≤ m) :
    0 < ratio m ∧ ratio m < 1 ∧ ratio m ≤ 54 / (m:ℝ)^3 := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h := cubic hm
  have hs : 0 < missing m := lt_of_lt_of_le (by positivity) h
  unfold ratio
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith),?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem vanishes : Tendsto ratio atTop (𝓝 0) := by
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
  have hu := ht.const_mul 54
  simp only [div_pow,one_pow,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,
    ← mul_div_assoc, mul_one] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact (separation hm).1.le
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact (separation hm).2.2

theorem four_nodes (a : ℝ) :
    full 2 (3*a/4) = volume a ∧ face (3*a/4) = skeleton a := by
  rw [(objectives a).1,(objectives a).2]
  unfold full face missing
  rw [squares]
  constructor <;> push_cast <;> ring

end DDM.KrylovTrace.Family

namespace DDM.KrylovTrace.Family

open Filter Topology

/-- Index j denotes the stencil centered at node j+1 in one orientation. -/
def lap (x : ℕ → ℝ) (j : ℕ) := 2*x (j+1) - x j - x (j+2)

def solves (m : ℕ) (x u : ℕ → ℝ) : Prop :=
  u 0 = 0 ∧ u (m+2) = 0 ∧ ∀ j ≤ m, lap u j = lap x j

def localField (m : ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  x j - (j:ℝ) * x (m+2) / ((m:ℝ)+2)

theorem solves_patch (m : ℕ) (x : ℕ → ℝ) (h : x 0 = 0) :
    solves m x (localField m x) := by
  refine ⟨by simp [localField,h], ?_, ?_⟩
  · unfold localField
    push_cast
    field_simp
    ring
  · intro j _
    unfold lap localField
    push_cast
    ring

theorem affine (m : ℕ) (w : ℕ → ℝ) (h : w 0 = 0)
    (hw : ∀ j ≤ m, lap w j = 0) (k : ℕ) (hk : k ≤ m+2) :
    w k = k * w 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [h]
    | 1 => simp
    | j+2 =>
      have hd := hw j (by omega)
      unfold lap at hd
      have h1 := ih j (by omega) (by omega)
      have h2 := ih (j+1) (by omega) (by omega)
      push_cast at *
      linarith

theorem unique_patch (m : ℕ) (x u : ℕ → ℝ) (h : x 0 = 0)
    (hu : solves m x u) (k : ℕ) (hk : k ≤ m+2) :
    u k = localField m x k := by
  let w := fun i => u i - localField m x i
  have hl := solves_patch m x h
  have hz : w 0 = 0 := sub_eq_zero.mpr (hu.1.trans hl.1.symm)
  have hd (j : ℕ) (hj : j ≤ m) : lap w j = 0 := by
    have a := hu.2.2 j hj
    have b := hl.2.2 j hj
    unfold lap at a b ⊢
    unfold w
    linarith
  have he : w (m+2) = 0 := sub_eq_zero.mpr (hu.2.1.trans hl.2.1.symm)
  rw [affine m w hz hd _ le_rfl] at he
  have ho : w 1 = 0 := (mul_eq_zero.mp he).resolve_left (by positivity)
  apply sub_eq_zero.mp
  exact (affine m w hz hd k hk).trans (by rw [ho,mul_zero])

/-- Both oriented halves carry the same symmetric data. Nodes m+1 and m+2
    are the reflections of nodes m and m-1. -/
def data (m j : ℕ) : ℝ := if j = m-1 ∨ j = m+2 then 1 else 0
def physical (m j : ℕ) : ℝ :=
  if j = m+1 then (m:ℝ)/3 else
    if j = m+2 then ((m:ℝ)+2)/3 else data m j + (j:ℝ)/3

variable {m : ℕ}

theorem symmetry (hm : 2 ≤ m) :
    data m 0 = 0 ∧ data m (m+1) = data m m ∧ data m (m+2) = data m (m-1) ∧
    physical m 0 = 0 ∧ physical m (m+1) = physical m m ∧
    physical m (m+2) = physical m (m-1) := by
  have hp : (1:ℕ) ≤ m := by omega
  simp [physical,data,show 0 ≠ m-1 by omega, show m+1 ≠ m-1 by omega,
    show m-1 ≠ m+1 by omega, show m ≠ m-1 by omega, show m-1 ≠ m+2 by omega, Nat.cast_sub hp]
  ring

theorem right_hand_side (hm : 2 ≤ m) (j : ℕ) (hj : j ≤ m) :
    localField m (physical m) j = data m j := by
  have hj' : j ≠ m+1 := by omega
  simp [localField,physical,hj',show j ≠ m+2 by omega]
  field_simp
  ring

/-- The trial correction equals a times the preconditioned right hand side. -/
def stepSize (m : ℕ) (t : ℝ) := ((m:ℝ)+2)/3*t
def entry (m : ℕ) (t : ℝ) (j : ℕ) :=
  localField m (physical m) j - stepSize m t * localField m (data m) j

theorem row_value (hm : 2 ≤ m) (t : ℝ) (j : ℕ) (hj : j ≤ m) :
    entry m t j = if j=m-1 then 1-t else (j:ℝ)*(t/3) := by
  unfold entry
  rw [right_hand_side hm j hj,localField,show data m (m+2)=1 by simp [data]]
  unfold stepSize data
  have hp : (1:ℕ) ≤ m := by omega
  by_cases e : j=m-1
  · subst j
    simp [Nat.cast_sub hp]
    field_simp
    ring
  · simp [e,show j ≠ m+2 by omega]
    field_simp

def measuredFull (m : ℕ) (t : ℝ) :=
  2 * ∑ j ∈ Finset.range (m+1), (entry m t j)^2
def measuredFace (m : ℕ) (t : ℝ) := 2 * (entry m t (m-1))^2

theorem reduction (hm : 2 ≤ m) (t : ℝ) :
    measuredFull m t = full m t ∧ measuredFace m t = face t := by
  have hp : (1:ℕ) ≤ m := by omega
  have sum : (∑ j ∈ Finset.range (m+1), (entry m t j)^2) =
      ∑ j ∈ Finset.range (m+1), ((j:ℝ)^2*(t/3)^2 +
        if j=m-1 then (1-t)^2-((m:ℝ)-1)^2*(t/3)^2 else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row_value hm t j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    by_cases e : j=m-1
    · subst j
      simp [Nat.cast_sub hp]
    · simp [e,mul_pow]
  constructor
  · unfold measuredFull full missing
    rw [sum,Finset.sum_add_distrib, ← Finset.sum_mul,Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
    ring
  · unfold measuredFace face
    rw [row_value hm _ _ (by omega),ite_eq_left rfl]

theorem optimal_steps (hm : 2 ≤ m) (t : ℝ) :
    (measuredFull m t ≤ measuredFull m (ratio m) ↔ t = ratio m) ∧
    (measuredFace m t ≤ measuredFace m 1 ↔ t = 1) ∧
    stepSize m (ratio m) / stepSize m 1 = ratio m := by
  rw [(reduction hm t).1,(reduction hm (ratio m)).1,
      (reduction hm t).2,(reduction hm 1).2]
  refine ⟨(unique hm t).1,(unique hm t).2,?_⟩
  unfold stepSize
  field_simp

theorem solved_objectives (hm : 2 ≤ m) (u v : ℕ → ℝ)
    (hu : solves m (physical m) u) (hv : solves m (data m) v) (t : ℝ) :
    (2 * ∑ j ∈ Finset.range (m+1), (u j-stepSize m t * v j)^2) = full m t ∧
    2*(u (m-1)-stepSize m t * v (m-1))^2 = face t := by
  have hu0 := (symmetry hm).2.2.2.1
  have hv0 := (symmetry hm).1
  have h (j : ℕ) (hj : j ≤ m) :
      u j - stepSize m t * v j = entry m t j := by
    rw [unique_patch m _ _ hu0 hu j (by omega), unique_patch m _ _ hv0 hv j (by omega)]
    rfl
  rw [← (reduction hm t).1, ← (reduction hm t).2, h (m-1) (by omega)]
  refine ⟨?_,rfl⟩
  unfold measuredFull
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem step_limit : Tendsto (fun m => stepSize m (ratio m) / stepSize m 1)
    atTop (𝓝 0) := by
  apply vanishes.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact (optimal_steps hm 0).2.2.symm

end DDM.KrylovTrace.Family
```

## Persistence of the discrepancy on larger grids

Keep two shared interior nodes and increase the number of unknowns to $2m$ with $m\ge 2$. Use the same tridiagonal matrix up to a common scalar stiffness factor. The patches are $1,\ldots,m+1$ and $m,\ldots,2m$. Keep the left and right halves, respectively. The transfer nodes are $m-1$ and $m+2$. Use a left-preconditioned right-hand side $r$ equal to one at those two nodes and zero elsewhere.

**Local patch equations.** The last column of the inverse of the left local stiffness matrix has entries $j/(m+2)$, $1\le j\le m+1$. Its second difference vanishes in the interior and the last row evaluates to one. The other patch is its mirror image. For $1\le j\le m$ this gives

$$
(Ax)_j=x_j-\frac{j}{m+2}x_{m+2}.
$$

Reflect the formula for the right half. Choosing $x_j=r_j+j/3$ on the left and reflecting on the right gives $Ax=r$, so the original load can be taken as $Kx$. For $Ar$, both transfer entries are $3/(m+2)$. The remaining entries on each half are $-j/(m+2)$, omitting $j=m-1$.

Normalize the first step by setting $t=3a/(m+2)$ and put $H_m=\sum_{j=1}^m j^2-(m-1)^2$. The reduced and full squared residuals are

```math
\begin{aligned} G(t)&=2(1-t)^2,\\[7pt]
F_m(t)&=2\left((1-t)^2+H_m(t/3)^2\right). \end{aligned}
```

**Lean result.** For these scalar objectives, `Family.squares` and `Family.cubic` establish the sum formula and $H_m\ge m^3/6$. Completing the square in `Family.excess` gives the unique minimizers in `Family.unique`. The ratio of the optimal full and reduced step lengths satisfies

$$
0<\frac{a_{\mathrm{full}}}{a_{\mathrm{reduced}}}
=\frac{9}{9+H_m}\leq\frac{54}{m^3}
\longrightarrow 0 .
$$

This is `Family.separation` and `Family.vanishes`. The equality with the actual four-node objectives at $m=2$ is `Family.four_nodes`. The arbitrary-size argument uses the two identical halves of this symmetric load. In Lean, `lap` is the local three-point stiffness stencil and `solves` prescribes zero data at the two outer nodes of the local solve. `solves_patch` proves existence, and `affine` and `unique_patch` give uniqueness on the finite patch. `symmetry` checks the two mirrored entries for each input. `right_hand_side` verifies the load and `row_value` evaluates the preconditioned residual at every retained index. The zero boundary entry contributes nothing to the sum. `solved_objectives` takes any two such local solutions and gives the two objective formulas. `optimal_steps` and `step_limit` give the comparison and its limit. For general sizes the reduction uses symmetric half-domain stencils, with a factor two in the squared norms. It does not assert a result for arbitrary right-hand sides or arbitrary partitions.

| Interior unknowns | Full step | Reduced step | Ratio |
| ---: | ---: | ---: | ---: |
| 4 | $12/13$ | $4/3$ | $9/13$ |
| 8 | $3/5$ | $2$ | $3/10$ |
| 16 | $15/82$ | $10/3$ | $9/164$ |
| 32 | $27/640$ | $6$ | $9/1280$ |
| 128 | $99/42740$ | $22$ | $9/85480$ |
| 2048 | $1539/178695940$ | $342$ | $9/357391880$ |

**Independent calculation.** Run `python Supplements/Atlas/family.py` with SymPy 1.14.0. The [test](family.py) solves the actual tridiagonal patch systems using rational elimination for $m=2,\ldots,128,256,512,1024$. It checks the manufactured load, the optimal step lengths and the bound. It also verifies the symbolic square completion. All 130 cases passed. These tests hold overlap fixed in node count. They do not establish a statement for fixed physical overlap or a general rate of GMRES convergence.
