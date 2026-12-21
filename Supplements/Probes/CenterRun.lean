module
public import Contraction

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U G H : Form V} {a b c : V} {f : Load V} {q : ℝ}
variable {P Q R S : Form (Load V)}


theorem rate_slack (hl : PD L) (hg : Pos (U-L))
    (hq : 1 < q) (cap : ∀ w, U w w ≤ q^2*L w w) :
    0 < rate q ∧ Pos (slack (rate q) L U) := by
  have hq0 : 0 < q := by linarith only [hq]
  have he : (1+rate q)^2 = (1-rate q)^2*q^2 := by
    unfold rate
    field_simp
    ring
  refine ⟨div_pos (sub_pos.mpr hq) (by positivity),⟨?_,?_⟩⟩
  · constructor
    intro x y
    simp only [slack,LinearMap.sub_apply,LinearMap.smul_apply,hl.1.1.eq x y,
      (hl.increase hg).1.1.eq x y]
  intro x
  simp only [slack,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,he]
  exact sub_nonneg.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cap x) (sq_nonneg _))

theorem cap_nested (hl : Pos (G-L)) (hu : Pos (U-H))
    (cap : ∀ w, U w w ≤ q^2*L w w) (v : V) : H v v ≤ q^2*G v v :=
  (hu.bounds v).trans ((cap v).trans (mul_le_mul_of_nonneg_left (hl.bounds v) (sq_nonneg _)))

variable [FiniteDimensional ℝ V]

/-- Only the initial spectral ceiling is required. Any nested endpoints
that agree on the probe suffice for this algebraic bound. -/
theorem center_run (N M : ℕ → Form V) (l u : ℕ → V)
    (hl : PD (N 0)) (hg : ∀ i, Pos (M i-N i))
    (left : ∀ i, Pos (N (i+1)-N i)) (right : ∀ i, Pos (M i-M (i+1)))
    (a0 : ∀ i, N i (l i) = f) (b0 : ∀ i, M i (u i) = f)
    (hq : 1 < q) (cap : ∀ w, M 0 w w ≤ q^2*N 0 w w)
    (same : ∀ i, N (i+1) (blend (rate q) (l i) (u i)) =
                 M (i+1) (blend (rate q) (l i) (u i))) (n : ℕ) :
    f (l n-u n) ≤ (rate q ^ 2)^n * f (l 0-u 0) ∧
    ∀ A y, Fits (N n) (M n) A → A y = f →
      loss A (blend (rate q) (l n) (u n)) y ≤
        rate q * ((rate q ^ 2)^n * f (l 0-u 0)) := by
  have pos (i : ℕ) : PD (N i) := by
    induction i with
    | zero => exact hl
    | succ i ih => exact ih.increase (left i)
  have bound (i : ℕ) : ∀ w, M i w w ≤ q^2*N i w w := by
    induction i with
    | zero => exact cap
    | succ i ih => exact cap_nested (left i) (right i) ih
  have width : f (l n-u n) ≤ (rate q ^ 2)^n * f (l 0-u 0) := by
    induction n with
    | zero => simp
    | succ i ih =>
      have k := center_step (pos i) (left i) (hg (i+1)) (right i)
        (a0 i) (b0 i) (a0 (i+1)) (b0 (i+1)) hq.le (bound i) (same i)
      rw [pow_succ',mul_assoc]
      exact k.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
  obtain ⟨hr,hp⟩ := rate_slack (pos n) (hg n) hq (bound n)
  exact ⟨width,fun _ _ h hy => (energy_upper (pos n).1 h (a0 n) (b0 n) hr hp hy).trans
    (mul_le_mul_of_nonneg_left width hr.le)⟩

end DDM.Probes
