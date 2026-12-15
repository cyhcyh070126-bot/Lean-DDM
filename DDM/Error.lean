module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Displacement errors measured relative to one fixed physical solution.
The forcing is allowed to change between steps. -/
open Filter Topology
noncomputable section
namespace DDM.Error

variable {q ε : ℝ} {e : ℕ → ℝ}

/-- An invariant radius, with no assumption that the perturbations have a limit. -/
theorem tube (hq : 0 ≤ q) (hs : q < 1)
    (rec : ∀ k, e (k+1) ≤ q*e k+ε) (n : ℕ) :
    e n ≤ q^n*e 0 + ε/(1-q)*(1-q^n) := by
  have id : ε/(1-q)*(1-q) = ε := div_mul_cancel₀ _ (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_left ih hq
    rw [pow_succ]
    linarith only [rec n, step, id]

theorem exact_limit (hq : 0 ≤ q) (hs : q < 1) (he : ∀ n, 0 ≤ e n)
    (rec : ∀ k, e (k+1) ≤ q*e k) : Tendsto e atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hs).mul_const (e 0)
  rw [zero_mul] at ht
  apply squeeze_zero he _ ht
  intro n
  simpa using tube (ε := 0) (e := e) hq hs (by simpa using rec) n

theorem fixed_bias {d : ℝ} (hs : q < 1) (h : d ≤ q*d + ε) :
    d ≤ ε/(1-q) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  linarith

/-- A bounded forcing need not give a single limit, even for a zero-factor base map. -/
theorem alternating : (∀ n : ℕ, |(-1:ℝ)^n| ≤ 1) ∧
    ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => (-1:ℝ)^n) atTop (𝓝 l) := by
  refine ⟨fun n => by simp [abs_pow], ?_⟩
  rintro ⟨l,h⟩
  have h' := (tendsto_add_atTop_iff_nat 1).mpr h
  have neg : Tendsto (fun n : ℕ => (-1:ℝ)^(n+1)) atTop (𝓝 (-l)) := by
    simpa only [pow_succ, mul_neg_one] using h.neg
  have hzero : l = 0 := by linarith [tendsto_nhds_unique h' neg]
  have ha : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa [hzero, abs_pow] using h.abs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ha)

end DDM.Error
