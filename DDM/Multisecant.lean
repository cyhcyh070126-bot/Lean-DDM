module

public import DDM.Projection
public import Mathlib.Tactic.Abel

@[expose] public section
/-! Residual accounting for any number of columns of an IQN-ILS correction.
The affine residual is G - I. Columns of U are input differences, columns
of R observed residual differences. Distinguish the two error sources. -/
noncomputable section
namespace DDM.Multisecant

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [AddCommGroup E] [Module ℝ E]
variable (A : H →ₗ[ℝ] H) (b : H) (U R : E →ₗ[ℝ] H) (y δ : H) (c : E)

def residual (x : H) := A x - b

def mismatch := R c - A (U c)

def gap := residual A b y + δ + R c

def step := y + (residual A b y + δ) + (U c + R c)

theorem accounting :
    residual A b (step A b U R y δ c) =
      gap A b R y δ c + A (gap A b R y δ c) - δ - mismatch A U R c := by
  unfold gap step mismatch residual
  simp only [map_add, map_sub]
  abel

theorem certificate {M : ℝ} (bound : ∀ x, ‖A x‖ ≤ M * ‖x‖) :
    ‖residual A b (step A b U R y δ c)‖ ≤
      (1 + M) * ‖gap A b R y δ c‖ + ‖δ‖ + ‖mismatch A U R c‖ := by
  rw [accounting, add_mul, one_mul]
  apply (norm_sub_le _ _).trans
  exact add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (bound _))) le_rfl)) le_rfl

theorem reachable (existsZero : ∃ d, gap A b R y δ d = 0)
    (optimal : ∀ d, ‖gap A b R y δ c‖ ≤ ‖gap A b R y δ d‖) :
    gap A b R y δ c = 0 := by
  obtain ⟨d, hd⟩ := existsZero
  have h := optimal d
  rw [hd, norm_zero] at h
  exact norm_le_zero_iff.mp h

theorem balance_iff (existsZero : ∃ d, gap A b R y δ d = 0)
    (optimal : ∀ d, ‖gap A b R y δ c‖ ≤ ‖gap A b R y δ d‖) :
    residual A b (step A b U R y δ c) = 0 ↔ δ + mismatch A U R c = 0 := by
  rw [accounting, reachable A b R y δ c existsZero optimal, map_zero, zero_add,
    sub_sub, zero_sub, neg_eq_zero]

theorem exact (existsZero : ∃ d, gap A b (A.comp U) y 0 d = 0)
    (optimal : ∀ d, ‖gap A b (A.comp U) y 0 c‖ ≤ ‖gap A b (A.comp U) y 0 d‖) :
    residual A b (step A b U (A.comp U) y 0 c) = 0 := by
  rw [balance_iff A b U (A.comp U) y 0 c existsZero optimal]
  simp [mismatch]

end DDM.Multisecant
