module

public import Init

@[expose] public section

/-!
# FEM–NO interface iteration
Lean 4.36.0, no Mathlib. Positive stiffnesses D and N denote the
displacement-driven and force-driven subdomains, respectively.
The sign convention is r(x) = (D+N)x - f. A surrogate adds b(x) to r.
-/

namespace FEMNO
open Std Lean.Grind
variable {R : Type} [Field R]

def force (D N f x : R) := (D+N)*x-f
def raw (D N f x b : R) := (f-D*x-b)/N
def step (D N f ω x b : R) := (1-ω)*x + ω*raw D N f x b
def factor (D N ω : R) := 1 - ω*(D+N)/N

theorem clear {y : R} (hy : y ≠ 0) (x : R) : x / y * y = x := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hy, Semiring.mul_one]

theorem cancel {c x y : R} (hc : c ≠ 0) (he : x*c = y*c) : x = y := by
  have h := congrArg (fun z => z*c⁻¹) he
  change x*c*c⁻¹ = y*c*c⁻¹ at h
  rw [Semiring.mul_assoc, Semiring.mul_assoc y, Field.mul_inv_cancel hc,
      Semiring.mul_one, Semiring.mul_one] at h
  exact h

variable {D N f ω x z : R}

theorem equilibrium (hs : D+N ≠ 0) (f : R) : force D N f (f/(D+N)) = 0 := by
  have := clear hs f
  unfold force
  grind

theorem factor_eq (hn : N ≠ 0) (D ω : R) : factor D N ω * N = N - ω*(D+N) := by
  unfold factor
  have := clear hn (ω*(D+N))
  grind

/- The increment tests the surrogate residual. -/
theorem increment (hn : N ≠ 0) (D f ω x b : R) :
    (step D N f ω x b - x)*N = -ω*(force D N f x + b) := by
  unfold step raw force
  have hc := clear hn (f-D*x-b)
  have hm := congrArg (fun a => ω*a) hc
  grind

/- Mixing old and new resisting forces gives the same iterate for an exact affine N solve. -/
theorem force_mix (hn : N ≠ 0) (D f ω x b : R) :
    (f - ((1-ω)*(f-N*x) + ω*(D*x+b)))/N = step D N f ω x b := by
  apply cancel hn
  rw [clear hn]
  have hi := increment hn D f ω x b
  unfold force at hi
  grind

theorem hybrid_error (hn : N ≠ 0) (hz : force D N f z = 0) (ω x b : R) :
    step D N f ω x b - z = factor D N ω * (x-z) - ω*b/N := by
  apply cancel hn
  have hi := increment hn D f ω x b
  have hq := factor_eq hn D ω
  have hq' := congrArg (fun a => a*(x-z)) hq
  have hb := clear hn (ω*b)
  unfold force at hi hz
  grind

theorem exact_error (hn : N ≠ 0) (hz : force D N f z = 0) (ω x : R) :
    step D N f ω x 0 - z = factor D N ω * (x-z) := by
  rw [hybrid_error hn hz, Field.div_eq_mul_inv]
  grind

def run (D N f ω x : R) : Nat → R
  | 0 => x
  | n+1 => step D N f ω (run D N f ω x n) 0

theorem geometric (hn : N ≠ 0) (hz : force D N f z = 0) (ω x : R) (n : Nat) :
    run D N f ω x n - z = (factor D N ω)^n * (x-z) := by
  induction n with
  | zero => rw [run, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih => rw [run, exact_error hn hz, ih, Semiring.pow_succ]; grind

theorem one_step (hn : N ≠ 0) (hs : D+N ≠ 0) (hz : force D N f z = 0) (x : R) :
    step D N f (N/(D+N)) x 0 = z := by
  have hq : factor D N (N/(D+N)) = 0 := by
    apply cancel hn
    rw [factor_eq hn, clear hs]
    grind
  have he := exact_error hn hz (N/(D+N)) x
  rw [hq] at he
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem relaxation_iff (hd : 0 < D) (hn : 0 < N) (ω : R) :
    (-1 < factor D N ω ∧ factor D N ω < 1) ↔
      (0 < ω ∧ ω < (2*N)/(D+N)) := by
  have hs : 0 < D+N := by grind
  have hq := factor_eq (Preorder.ne_of_gt hn) D ω
  rw [← Field.IsOrdered.mul_lt_mul_iff_of_pos_right hn (a := -1),
      ← Field.IsOrdered.mul_lt_mul_iff_of_pos_right hn (b := 1),
      ← Field.IsOrdered.mul_lt_mul_iff_of_pos_right hs (a := 0) (b := ω),
      ← Field.IsOrdered.mul_lt_mul_iff_of_pos_right hs (a := ω) (b := 2*N/(D+N)),
      clear (Preorder.ne_of_gt hs)]
  grind


theorem square_iff (q : R) :
    q^2 < 1 ↔ -1 < q ∧ q < 1 := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro h'
      have hx : 0 ≤ -1-q := by grind
      have hy : 0 ≤ 1-q := by grind
      have := OrderedRing.mul_nonneg hx hy
      grind
    · apply Classical.byContradiction
      intro h'
      have hx : 0 ≤ q-1 := by grind
      have hy : 0 ≤ q+1 := by grind
      have := OrderedRing.mul_nonneg hx hy
      grind
  · rintro ⟨ha,hb⟩
    have := OrderedRing.mul_pos (show 0 < 1-q by grind) (show 0 < 1+q by grind)
    grind

/- Sharp iff for a nonzero error, including exclusion of both endpoints. -/
theorem strict_decay (hd : 0 < D) (hn : 0 < N) (hz : force D N f z = 0)
    (hne : x ≠ z) (ω : R) :
    (step D N f ω x 0 - z)^2 < (x-z)^2 ↔ 0 < ω ∧ ω < 2*N/(D+N) := by
  have he := OrderedRing.sq_pos (show x-z ≠ 0 by grind)
  rw [exact_error (Preorder.ne_of_gt hn) hz,
      show (factor D N ω * (x-z))^2 = (factor D N ω)^2 * (x-z)^2 by grind,
      ← relaxation_iff hd hn, ← square_iff]
  exact (show (factor D N ω)^2 * (x-z)^2 < (x-z)^2 ↔ (factor D N ω)^2 < 1 by
    rw [← Field.IsOrdered.mul_lt_mul_iff_of_pos_right he (a := (factor D N ω)^2) (b := 1),
      Semiring.one_mul])

/- Multiplicative overlapping Schwarz on (0,a) and (b,L), using affine harmonic extension. -/
def leftTrace (a b e : R) := b/a * e
def rightTrace (L a b e : R) := (L-a)/(L-b) * e
def sweep (L a b e : R) := rightTrace L a b (leftTrace a b e)
def overlapFactor (L a b : R) := b/a * ((L-a)/(L-b))

theorem overlap_decay {L a b : R} (hb : 0 < b) (hba : b < a) (ha : a < L) :
    0 < overlapFactor L a b ∧ overlapFactor L a b < 1 ∧
    ∀ e, sweep L a b e = overlapFactor L a b * e := by
  have frac {u v : R} (hu : 0 < u) (hv : u < v) : 0 < u/v ∧ u/v < 1 := by
    have hp : 0 < v := by grind
    rw [← Field.IsOrdered.mul_lt_mul_iff_of_pos_right hp (a := 0) (b := u/v),
        ← Field.IsOrdered.mul_lt_mul_iff_of_pos_right hp (a := u/v) (b := 1),
        clear (Preorder.ne_of_gt hp), Semiring.one_mul, Semiring.zero_mul]
    exact ⟨hu,hv⟩
  obtain ⟨p,q⟩ := frac hb hba
  obtain ⟨r,s⟩ := frac (show 0 < L-a by grind) (show L-a < L-b by grind)
  unfold overlapFactor
  refine ⟨OrderedRing.mul_pos p r, ?_, ?_⟩
  · have hh := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right r).mpr q
    rw [Semiring.one_mul] at hh
    exact Preorder.lt_trans hh s
  · intro e
    unfold sweep rightTrace leftTrace
    grind


/- The exact test can be used even if the candidate came from a black box. -/
theorem bar_gate (hd : 0 < D) (hn : 0 < N) (hz : force D N f z = 0) (x τ : R) :
    (-(D+N)*τ ≤ force D N f x ∧ force D N f x ≤ (D+N)*τ) ↔
      (-τ ≤ x-z ∧ x-z ≤ τ) := by
  have hs : 0 < D+N := by grind
  have hf : force D N f x = (D+N)*(x-z) := by unfold force at *; grind
  rw [hf, show -(D+N)*τ = (D+N)*(-τ) by grind,
      Field.IsOrdered.mul_le_mul_iff_of_pos_left hs,
      Field.IsOrdered.mul_le_mul_iff_of_pos_left hs]

/- If a biased iteration stops changing and the weight is nonzero, r = -b. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem stopped (hn : N ≠ 0) (hw : ω ≠ 0) (b : R)
    (h : step D N f ω x b = x) : force D N f x = -b := by
  have hi := increment hn D f ω x b
  rw [h] at hi
  apply cancel hw
  grind

/- D=3, N=1, f=1. A bias of 1/5 makes every start jump to 1/5 instead of 1/4. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem bias_example (x : Rat) :
    step 3 1 1 (1/4) x (1/5) = 1/5 ∧
    force (3:Rat) 1 1 (1/5) = -1/5 ∧ force (3:Rat) 1 1 (1/4) = 0 := by
  refine ⟨?_, by decide +kernel⟩
  unfold step raw
  grind

/- Bias vanishes at equilibrium but adds slope 8. Error is multiplied by -2. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem slope_example (x : Rat) :
    step 3 1 1 (1/4) x (8*(x-1/4)) - 1/4 = -2*(x-1/4) := by
  unfold step raw
  grind

example : factor (3:Rat) 1 (1/2) = -1 := by decide +kernel
example : factor (1:Rat) 3 (1/2) = 1/3 := by decide +kernel
example : sweep (1:Rat) (3/4) (1/4) 1 = 1/9 := by decide +kernel


/- Explicit ε–N argument. Arch says repeated additions of any positive
   quantity exceed any fixed bound, as in the real or rational numbers. -/
def copies (t : R) : Nat → R
  | 0 => 0
  | n+1 => copies t n + t

def Arch (R : Type) [Field R] [LT R] : Prop :=
  ∀ d B : R, 0 < d → ∃ n : Nat, B < copies d n

def Vanishes (a : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ n : Nat, ∀ m : Nat, n ≤ m → a m < ε

theorem decay_limit (arch : Arch R) (a : Nat → R) (ha : ∀ n, 0 ≤ a n)
    {s : R} (hs : s < 1) (h : ∀ n, a (n+1) ≤ s*a n) : Vanishes a := by
  intro ε he
  let d := (1-s)*ε
  have hd : 0 < d := OrderedRing.mul_pos (by grind) he
  obtain ⟨n,hn⟩ := arch d (a 0) hd
  have mono (k : Nat) : a (k+1) ≤ a k := by
    have h1 := h k
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt hs) (ha k)
    grind
  have drop (k : Nat) : a k < ε ∨ a k + copies d k ≤ a 0 := by
    induction k with
    | zero => right; rw [copies]; grind
    | succ k ih =>
      by_cases hlow : a k < ε
      · left
        have := mono k
        grind
      · right
        have h1 := h k
        have h2 : d ≤ (1-s)*a k :=
          OrderedRing.mul_le_mul_of_nonneg_left (show ε ≤ a k by grind) (by grind)
        rw [copies]
        grind
  have small : a n < ε := by
    have := drop n
    have := ha n
    grind
  refine ⟨n, ?_⟩
  intro m hm
  induction hm with
  | refl => exact small
  | step hle ih => exact Preorder.lt_of_le_of_lt (mono _) ih

theorem convergence_iff (arch : Arch R) (hd : 0 < D) (hn : 0 < N)
    (hz : force D N f z = 0) (hne : x ≠ z) (ω : R) :
    Vanishes (fun n => (run D N f ω x n - z)^2) ↔ 0 < ω ∧ ω < 2*N/(D+N) := by
  let E := fun n => (run D N f ω x n - z)^2
  let s := (factor D N ω)^2
  have recE (k : Nat) : E (k+1) = s*E k := by
    dsimp only [E,s]
    rw [run, exact_error (Preorder.ne_of_gt hn) hz]
    grind
  have posE (k : Nat) : 0 ≤ E k := OrderedRing.sq_nonneg
  rw [← relaxation_iff hd hn, ← square_iff]
  change Vanishes E ↔ s < 1
  constructor
  · intro hv
    apply Classical.byContradiction
    intro h
    have hs : 1 ≤ s := by grind
    have lo (k : Nat) : E 0 ≤ E k := by
      induction k with
      | zero => grind
      | succ k ih =>
        have := OrderedRing.mul_le_mul_of_nonneg_right hs (posE k)
        rw [recE]
        grind
    have h0 : 0 < E 0 := OrderedRing.sq_pos (show x-z ≠ 0 by grind)
    obtain ⟨n,hsmall⟩ := hv (E 0) h0
    exact (lt_irrefl (Preorder.lt_of_lt_of_le (hsmall n (Nat.le_refl n)) (lo n)))
  · intro hs
    apply decay_limit arch E posE hs
    intro k
    rw [recE]
    grind

end FEMNO
