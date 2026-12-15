module

public import DDM.Rectangle

@[expose] public section
/-! A posteriori bounds from the entire vertical interface, at any iteration. -/
open Set DDM.Maximum DDM.Dirichlet DDM.Rectangle DDM.Strips
noncomputable section
namespace DDM.Stopping

variable {a b L H M : ℝ} {p q f g t : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
variable {U V : ℕ → ℝ × ℝ → ℝ}

theorem shift (h : Exchange L a b H U V) (n : ℕ) :
    Exchange L a b H (fun k => U (n+k)) (fun k => V (n+k)) :=
  fun k => h (n+k)

theorem interface (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (h : Exchange L a b H U V) (n : ℕ)
    (delta : ∀ y ∈ Icc 0 H, |U n (a,y) - U (n+1) (a,y)| ≤ M) :
    ∀ y ∈ Icc 0 H, |U n (a,y)| ≤ M/(1-FEMNO.overlapFactor L a b) := by
  have ct := (Dirichlet.trace (h n).1.1.1 (right_mem_Icc.mpr (hb.trans hba).le)).abs
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hh.le) ct
  have upper (y : ℝ) (hy : y ∈ Icc 0 H) : |U n (a,y)| ≤ |U n (a,z)| := hm hy
  have step := trace_decay hb hba ha (shift h n) (abs_nonneg _) upper 1 z hz
  simp only [pow_one] at step
  intro y hy
  apply (upper y hy).trans
  apply (le_div_iff₀ (sub_pos.mpr (DDM.Schwarz.ratio hb hba ha).2)).mpr
  have tri := abs_sub_le (U n (a,z)) (U (n+1) (a,z)) 0
  rw [sub_zero,sub_zero] at tri
  linarith only [step,tri,delta z hz]

theorem certificate (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (h : Run L a b H p q f g t U V) (hu : Solves 0 L H p q f g u) (n : ℕ)
    (delta : ∀ y ∈ Icc 0 H, |U n (a,y) - U (n+1) (a,y)| ≤ M) (k : ℕ) :
    (∀ z ∈ box 0 a H, |U (n+k) z - u z| ≤
      M/(1-FEMNO.overlapFactor L a b) * FEMNO.overlapFactor L a b ^ k) ∧
    (∀ z ∈ box b L H, |V (n+k) z - u z| ≤
      M/(1-FEMNO.overlapFactor L a b) * FEMNO.overlapFactor L a b ^ k) := by
  have ex := exchange hb ha h hu
  have start := interface hb hba ha hh ex n (M := M) (fun y hy => by
    rw [sub_sub_sub_cancel_right]
    exact delta y hy)
  have hm := (abs_nonneg _).trans (delta 0 (left_mem_Icc.mpr hh.le))
  exact both hb hba ha (shift ex n)
    (div_nonneg hm (sub_nonneg.mpr (DDM.Schwarz.ratio hb hba ha).2.le)) start k

theorem accept (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (h : Run L a b H p q f g t U V) (hu : Solves 0 L H p q f g u) (n : ℕ) (tol : ℝ)
    (delta : ∀ y ∈ Icc 0 H, |U n (a,y) - U (n+1) (a,y)| ≤
        tol * (1-FEMNO.overlapFactor L a b)) :
    (∀ z ∈ box 0 a H, |U n z - u z| ≤ tol) ∧
    (∀ z ∈ box b L H, |V n z - u z| ≤ tol) := by
  have e := (sub_pos.mpr (DDM.Schwarz.ratio hb hba ha).2).ne'
  simpa only [Nat.add_zero,pow_zero,mul_one,mul_div_cancel_right₀ _ e] using
    certificate hb hba ha hh h hu n delta 0

end DDM.Stopping
