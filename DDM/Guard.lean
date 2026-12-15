module

public import Init

@[expose] public section
/-! A posteriori interface certificates on an explicitly enumerated grid. -/
namespace FEMNO
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Interface
variable {I : Type}

def dot (ids : List I) (u v : I → R) : R :=
  match ids with
  | [] => 0
  | i::tail => u i * v i + dot tail u v

def diff (u v : I → R) (i : I) := u i - v i
def norm2 (ids : List I) (u : I → R) := dot ids u u

/- By summing (r_i - α e_i)^2 ≥ 0. -/
theorem young (ids : List I) (e r : I → R) (α : R) :
    2*α*dot ids e r ≤ norm2 ids r + α^2*norm2 ids e := by
  unfold norm2
  induction ids with
  | nil => simp only [dot]; grind
  | cons i tail ih =>
    have := OrderedRing.sq_nonneg (a := r i - α*e i)
    simp only [dot]
    grind

/- The lower bound is needed only along the error being tested. -/
theorem residual_bound (ids : List I) (e r : I → R) {α : R} (ha : 0 < α)
    (hc : α*norm2 ids e ≤ dot ids e r) :
    α^2*norm2 ids e ≤ norm2 ids r := by
  have hy := young ids e r α
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hc (Preorder.le_of_lt ha)
  grind

/- For a fixed FE interface problem, F is the true assembled reaction imbalance.
   Enumerate all free interface components once for Euclidean norms. -/
def Strong (ids : List I) (F : (I → R) → I → R) (α : R) :=
  ∀ x z, α*norm2 ids (diff x z) ≤ dot ids (diff x z) (diff (F x) (F z))

theorem true_bound (ids : List I) (F : (I → R) → I → R) {α : R} (ha : 0 < α)
    (hc : Strong ids F α) (x z : I → R) (hz : ∀ i, F z i = 0) :
    α^2*norm2 ids (diff x z) ≤ norm2 ids (F x) := by
  have he := hc x z
  have hr : diff (F x) (F z) = F x := by
    funext i
    unfold diff
    rw [hz]
    grind
  rw [hr] at he
  exact residual_bound ids _ _ ha he

theorem accept (ids : List I) (F : (I → R) → I → R) {α : R} (ha : 0 < α)
    (hc : Strong ids F α) (x z : I → R) (hz : ∀ i, F z i = 0) (τ : R)
    (check : norm2 ids (F x) ≤ α^2*τ^2) :
    norm2 ids (diff x z) ≤ τ^2 := by
  have h := true_bound ids F ha hc x z hz
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left
    (OrderedRing.sq_pos (Preorder.ne_of_gt ha))).mp
  exact le_trans h check

/- Guard any proposed state by true squared residual reduction. -/
variable {X : Type} [DecidableLE R]

def choose (M : X → R) (ρ : R) (old proposal backup : X) : X :=
  if M proposal ≤ ρ*M old then proposal else backup

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem guard_step (M : X → R) (ρ : R) (x y b : X)
    (safe : M b ≤ ρ*M x) : M (choose M ρ x y b) ≤ ρ*M x := by
  unfold choose
  split <;> assumption

/- Proposals and backups may change with iteration. Only the backups have
   a uniform guarantee. For real convergence use 0 ≤ ρ < 1. -/
theorem guarded_run (M : X → R) {ρ : R} (hp : 0 ≤ ρ) (x y b : Nat → X)
    (safe : ∀ k, M (b k) ≤ ρ*M (x k))
    (link : ∀ k, x (k+1) = choose M ρ (x k) (y k) (b k)) (n : Nat) :
    M (x n) ≤ ρ^n*M (x 0) := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.one_mul]; grind
  | succ n ih =>
    rw [link, Semiring.pow_succ]
    have h := guard_step M ρ (x n) (y n) (b n) (safe n)
    have hm := OrderedRing.mul_le_mul_of_nonneg_left ih hp
    grind

def merit (ids : List I) (F : (I → R) → I → R) (x : I → R) := norm2 ids (F x)

theorem guarded_error (ids : List I) (F : (I → R) → I → R) {α ρ : R}
    (ha : 0 < α) (hc : Strong ids F α) (z : I → R) (hz : ∀ i, F z i = 0)
    (hp : 0 ≤ ρ) (x y b : Nat → I → R)
    (safe : ∀ k, merit ids F (b k) ≤ ρ*merit ids F (x k))
    (link : ∀ k, x (k+1) = choose (merit ids F) ρ (x k) (y k) (b k)) (n : Nat) :
    α^2*norm2 ids (diff (x n) z) ≤ ρ^n*norm2 ids (F (x 0)) := by
  exact le_trans (true_bound ids F ha hc (x n) z hz)
    (guarded_run (merit ids F) hp x y b safe link n)

end Interface
end FEMNO
