module

public import DDM.Poisson
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
/-! Two nonoverlapping intervals for u'' = f. The relaxation coefficient
on the D–N side always multiplies the new Neumann trace. -/
open Set Filter Topology DDM.Poisson
noncomputable section
namespace DDM.Transmission

variable {f : ℝ → ℝ} {c L x : ℝ}

def mixed (f : ℝ → ℝ) (c L d h x : ℝ) :=
  base f x + (h - base f L) + (x-L)*(d-integral f c)

theorem mixed_data (hf : Continuous f) (c L d h : ℝ) :
    Solves f c L (mixed f c L d h) ∧ deriv (mixed f c L d h) c = d ∧
    mixed f c L d h L = h := by
  refine ⟨shifted hf c L L _ _, ?_, ?_⟩
  · unfold mixed
    rw [(shifted_deriv hf L (h-base f L) (d-integral f c) c).deriv]
    ring
  · unfold mixed
    ring

theorem mixed_error {v w : ℝ → ℝ} (hv : Solves f c L v) (hw : Solves f c L w)
    (hh : v L = w L) (hx : x ∈ Icc c L) :
    v x - w x = (x-L)*(deriv v c - deriv w c) := by
  have h := affine_gap hv hw (right_mem_Icc.mpr (hx.1.trans hx.2))
  rw [hh] at h
  linarith only [h, affine_gap hv hw hx]

theorem mixed_unique {v w : ℝ → ℝ} (hv : Solves f c L v) (hw : Solves f c L w)
    (hd : deriv v c = deriv w c) (hh : v L = w L) : EqOn v w (Icc c L) := by
  intro x hx
  exact sub_eq_zero.mp (by rw [mixed_error hv hw hh hx, hd, sub_self, mul_zero])

theorem left_flux (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    deriv (solve f 0 c g t) c - deriv (solve f 0 L g h) c =
      (t - solve f 0 L g h c) / c := by
  have e := slope_gap hc (equation hf 0 c g t)
    (restrict (equation hf 0 L g h) le_rfl hl.le) (right_mem_Icc.mpr hc.le)
  simpa only [at_left, at_right f hc, sub_self, sub_zero] using e

theorem right_flux (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    deriv (solve f c L t h) c - deriv (solve f 0 L g h) c =
      -(t - solve f 0 L g h c) / (L-c) := by
  have e := slope_gap hl (equation hf c L t h)
    (restrict (equation hf 0 L g h) hc.le le_rfl) (left_mem_Icc.mpr hl.le)
  simpa only [at_left, at_right f hl, at_right f (hc.trans hl), sub_self, zero_sub] using e

def response (f : ℝ → ℝ) (L c g h t : ℝ) :=
  mixed f c L (deriv (solve f 0 c g t) c) h

theorem response_error (hf : Continuous f) (hc : 0 < c) (hl : c < L)
    (g h t : ℝ) (hx : x ∈ Icc c L) :
    response f L c g h t x - solve f 0 L g h x =
      (x-L) * ((t - solve f 0 L g h c)/c) := by
  obtain ⟨he,hd,hr⟩ := mixed_data hf c L (deriv (solve f 0 c g t) c) h
  rw [response, mixed_error he (restrict (equation hf 0 L g h) hc.le le_rfl)
    (hr.trans (at_right f (hc.trans hl) g h).symm) hx, hd, left_flux hf hc hl]

def dn (f : ℝ → ℝ) (L c g h ω t : ℝ) :=
  (1-ω)*t + ω*response f L c g h t c

theorem dn_error (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h ω t : ℝ) :
    dn f L c g h ω t - solve f 0 L g h c =
      (1-ω/(c/L))*(t-solve f 0 L g h c) := by
  have e := response_error hf hc hl g h t (left_mem_Icc.mpr hl.le)
  rw [dn, sub_eq_iff_eq_add.mp e, div_div_eq_mul_div]
  field_simp
  ring

theorem powers {T : ℝ → ℝ} {q z : ℝ} (step : ∀ t, T t-z = q*(t-z)) (t : ℝ) (n : ℕ) :
    T^[n] t - z = q^n * (t-z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', step, ih, pow_succ', mul_assoc]

theorem converges_iff {T : ℝ → ℝ} {z w s : ℝ} (hs : 0 < s)
    (step : ∀ t, T t-z = (1-w/s)*(t-z)) :
    (∀ t, Tendsto (fun n : ℕ => T^[n] t) atTop (𝓝 z)) ↔ 0 < w ∧ w < 2*s := by
  have range : |1-w/s| < 1 ↔ 0 < w ∧ w < 2*s := by
    rw [abs_lt]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨(div_pos_iff_of_pos_right hs).mp (by linarith),
        (div_lt_iff₀ hs).mp (by linarith)⟩
    · rintro ⟨a,b⟩
      have i := div_pos a hs
      have j := (div_lt_iff₀ hs).mpr b
      constructor <;> linarith
  rw [← range, ← tendsto_pow_atTop_nhds_zero_iff]
  constructor
  · intro every
    have h := (every (z+1)).sub_const z
    have e : (fun n : ℕ => T^[n] (z+1) - z) = fun n : ℕ => (1-w/s)^n := by
      funext n
      rw [powers step, add_sub_cancel_left, mul_one]
    rw [e, sub_self] at h
    exact h
  · intro lim t
    have eq : (fun n : ℕ => T^[n] t) = fun n : ℕ => (1-w/s)^n * (t-z) + z :=
      funext fun n => sub_eq_iff_eq_add.mp (powers step t n)
    rw [eq]
    simpa only [zero_mul, zero_add] using (lim.mul_const (t-z)).add_const z

theorem dn_range (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h ω : ℝ) :
    (∀ t, Tendsto (fun n : ℕ => (dn f L c g h ω)^[n] t) atTop (𝓝 (solve f 0 L g h c)))
    ↔ 0 < ω ∧ ω < 2*(c/L) :=
  converges_iff (div_pos hc (hc.trans hl)) (dn_error hf hc hl g h ω)

theorem dn_optimal (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    dn f L c g h (c/L) t = solve f 0 L g h c := by
  have e := dn_error hf hc hl g h (c/L) t
  rw [div_self (div_pos hc (hc.trans hl)).ne', sub_self, zero_mul] at e
  exact sub_eq_zero.mp e

theorem dn_recover (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    let s := dn f L c g h (c/L) t
    EqOn (solve f 0 c g s) (solve f 0 L g h) (Icc 0 c) ∧
    EqOn (response f L c g h s) (solve f 0 L g h) (Icc c L) := by
  dsimp only
  rw [dn_optimal hf hc hl]
  constructor
  · exact unique hc (equation hf 0 c g _) (restrict (equation hf 0 L g h) le_rfl hl.le)
      ((at_left f 0 c g _).trans (at_left f 0 L g h).symm) (at_right f hc g _)
  · intro x hx
    exact sub_eq_zero.mp (by rw [response_error hf hc hl g h _ hx, sub_self,
      zero_div, mul_zero])

theorem dn_endpoint (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) (n : ℕ) :
    (dn f L c g h (2*(c/L)))^[n] t - solve f 0 L g h c =
      (-1:ℝ)^n*(t-solve f 0 L g h c) := by
  have e := powers (dn_error hf hc hl g h (2*(c/L))) t n
  rw [mul_div_cancel_right₀ _ (div_pos hc (hc.trans hl)).ne', show (1:ℝ)-2 = -1 by norm_num] at e
  exact e

def jump (f : ℝ → ℝ) (L c g h t : ℝ) :=
  deriv (solve f 0 c g t) c - deriv (solve f c L t h) c

theorem jump_error (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    jump f L c g h t = L/(c*(L-c))*(t - solve f 0 L g h c) := by
  rw [jump, ← sub_sub_sub_cancel_right _ _ (deriv (solve f 0 L g h) c),
    left_flux hf hc hl, right_flux hf hc hl]
  have hp := sub_pos.mpr hl
  field_simp
  ring

def correctLeft (j x : ℝ) := x*j
def correctRight (L j x : ℝ) := (L-x)*j

theorem correction_data (L c j : ℝ) :
    Solves (fun _ => 0) 0 c (correctLeft j) ∧ Solves (fun _ => 0) c L (correctRight L j) ∧
    correctLeft j 0 = 0 ∧ correctRight L j L = 0 ∧
    deriv (correctLeft j) c = j ∧ -deriv (correctRight L j) c = j := by
  have a (x : ℝ) : HasDerivAt (correctLeft j) j x := by
    have h := (hasDerivAt_id' x).mul_const j
    rw [one_mul] at h
    exact h
  have b (x : ℝ) : HasDerivAt (correctRight L j) (-j) x := by
    have h := ((hasDerivAt_id' x).const_sub L).mul_const j
    rw [neg_mul, one_mul] at h
    exact h
  have ea : deriv (correctLeft j) = fun _ => j := funext fun x => (a x).deriv
  have eb : deriv (correctRight L j) = fun _ => -j := funext fun x => (b x).deriv
  refine ⟨?_, ?_, by simp [correctLeft], by simp [correctRight], (a c).deriv, ?_⟩
  · intro x _
    rw [ea]
    exact ⟨(a x).differentiableAt, hasDerivAt_const x j⟩
  · intro x _
    rw [eb]
    exact ⟨(b x).differentiableAt, hasDerivAt_const x (-j)⟩
  · rw [(b c).deriv, neg_neg]

def nn (f : ℝ → ℝ) (L c g h θ t : ℝ) :=
  t - θ * (correctLeft (jump f L c g h t) c + correctRight L (jump f L c g h t) c)

theorem nn_error (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h θ t : ℝ) :
    nn f L c g h θ t - solve f 0 L g h c =
      (1-θ/(c*(L-c)/L^2))*(t-solve f 0 L g h c) := by
  rw [nn, correctLeft, correctRight, jump_error hf hc hl, div_div_eq_mul_div]
  have hp := sub_pos.mpr hl
  field_simp
  ring

theorem nn_range (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h θ : ℝ) :
    (∀ t, Tendsto (fun n : ℕ => (nn f L c g h θ)^[n] t) atTop (𝓝 (solve f 0 L g h c)))
    ↔ 0 < θ ∧ θ < 2*(c*(L-c)/L^2) :=
  converges_iff (div_pos (mul_pos hc (sub_pos.mpr hl)) (pow_pos (hc.trans hl) 2))
    (nn_error hf hc hl g h θ)

theorem nn_optimal (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    nn f L c g h (c*(L-c)/L^2) t = solve f 0 L g h c := by
  have e := nn_error hf hc hl g h (c*(L-c)/L^2) t
  rw [div_self (div_pos (mul_pos hc (sub_pos.mpr hl)) (pow_pos (hc.trans hl) 2)).ne',
    sub_self, zero_mul] at e
  exact sub_eq_zero.mp e

end DDM.Transmission
