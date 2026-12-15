module

public import DDM.Vector
public import DDM.Coupling
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
/-! Local Jacobian certificates and a globally small smooth defect with
a noncontractive fixed point. No claim about a trained architecture. -/
open Filter Topology Metric
open scoped NNReal
noncomputable section
namespace DDM.Sensitivity
open DDM.Vector

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {L R g r : ℝ} {e : V → V} {T : V →ₗ[ℝ] V}

theorem local_lip (df : ∀ v ∈ closedBall (0:V) R, DifferentiableAt ℝ e v)
    (jac : ∀ v ∈ closedBall (0:V) R, ‖fderiv ℝ e v‖ ≤ L)
    (x y : V) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖e x-e y‖ ≤ L*‖x-y‖ := by
  apply (convex_closedBall (0:V) R).norm_image_sub_le_of_norm_fderiv_le df jac
  · simpa using hy
  · simpa using hx

theorem invariant (df : ∀ v ∈ closedBall (0:V) R, DifferentiableAt ℝ e v)
    (jac : ∀ v ∈ closedBall (0:V) R, ‖fderiv ℝ e v‖ ≤ L)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (h1 : r < 1) (hz : e 0 = 0)
    (small : ∀ v, ‖T v‖ + g*L*‖v‖ ≤ r*‖v‖)
    (x : V) (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖(perturbed T g e)^[n] x‖ ≤ r^n*‖x‖ ∧ ‖(perturbed T g e)^[n] x‖ ≤ R := by
  have h0 : ‖(0:V)‖ ≤ R := by rw [norm_zero]; exact (norm_nonneg _).trans hx
  have step (v : V) (hv : ‖v‖ ≤ R) : ‖perturbed T g e v‖ ≤ r*‖v‖ := by
    have h := local_lip df jac v 0 hv h0
    rw [hz, sub_zero, sub_zero] at h
    rw [perturbed]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
    apply le_trans _ (small v)
    rw [mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hg)
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ' r n, mul_assoc]
    exact ⟨(step _ ih.2).trans (mul_le_mul_of_nonneg_left ih.1 hr),
      (step _ ih.2).trans ((mul_le_of_le_one_left (norm_nonneg _) h1.le).trans ih.2)⟩

theorem local_limit (df : ∀ v ∈ closedBall (0:V) R, DifferentiableAt ℝ e v)
    (jac : ∀ v ∈ closedBall (0:V) R, ‖fderiv ℝ e v‖ ≤ L)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (h1 : r < 1) (hz : e 0 = 0)
    (small : ∀ v, ‖T v‖ + g*L*‖v‖ ≤ r*‖v‖)
    (x : V) (hx : ‖x‖ ≤ R) :
    Tendsto (fun n : ℕ => ‖(perturbed T g e)^[n] x‖) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr h1).mul_const ‖x‖
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (invariant df jac hg hr h1 hz small x hx n).1) h

open DDM.Coupling

/-- A global derivative certificate implies the anchored scalar D–N limit. -/
theorem dn_limit_jac {D N f ω z : ℝ} {b : ℝ → ℝ}
    (hn : 0 < N) (hw : 0 < ω) (hl : 0 ≤ L) (hs : L < D+N)
    (range : ω*(D+N+L) < 2*N) (hz : FEMNO.force D N f z = 0)
    (hb : Differentiable ℝ b) (jac : ∀ v, |deriv b v| ≤ L) (hzero : b z = 0) (x : ℝ) :
    Tendsto (fun n : ℕ => |(dn D N f ω b)^[n] x-z|) atTop (𝓝 0) := by
  apply dn_limit hn hw hl hs range hz _ hzero x
  intro u v
  have h := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hb y) (C:=L) (fun y _ => by simpa using jac y)
    (Set.mem_univ v) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs] using h

def ripple (ε x : ℝ) := ε * Real.sin ((8/ε)*(x-1/4))

def learned (ε : ℝ) := dn 3 1 1 (1/4) (ripple ε)

theorem amplitude {ε : ℝ} (h : 0 < ε) (x : ℝ) : |ripple ε x| ≤ ε := by
  rw [ripple,abs_mul,abs_of_pos h]
  exact mul_le_of_le_one_right h.le (Real.abs_sin_le_one _)

theorem formula (ε : ℝ) : learned ε = fun x => 1/4 - (1/4)*ripple ε x := by
  funext x
  unfold learned dn FEMNO.step FEMNO.raw
  ring

theorem fixed (ε : ℝ) : learned ε (1/4) = 1/4 := by
  rw [formula]
  simp [ripple]

theorem slope {ε : ℝ} (h : 0 < ε) : HasDerivAt (learned ε) (-2) (1/4) := by
  have arg := ((hasDerivAt_id' (1/4:ℝ)).sub_const (1/4)).const_mul (8/ε)
  have he := (arg.sin).const_mul ε
  rw [formula]
  convert ((he.const_mul (1/4)).const_sub (1/4)) using 1
  · rfl
  · norm_num
    field_simp
    norm_num

theorem no_local_contraction {ε : ℝ} (h : 0 < ε) (s : Set ℝ)
    (hs : s ∈ 𝓝 (1/4:ℝ)) (r : ℝ≥0) (hr : (r:ℝ) < 1) :
    ¬ LipschitzOnWith r (learned ε) s := by
  intro test
  have hd := (slope h).le_of_lipschitzOn hs test
  rw [Real.norm_eq_abs] at hd
  norm_num at hd
  linarith

end DDM.Sensitivity
