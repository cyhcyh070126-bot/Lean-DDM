module
public import ClassicalDD
public import VanishingDefect

@[expose] public section
noncomputable section
open Filter Topology DDM.InexactXZ

namespace DDM.VariableSweep

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Local errors are indexed by visit, so repeated visits to one space may differ. -/
def run (J : I → V →L[ℝ] V) : List I → (ℕ → V) → V → V
  | [], _, x => x
  | i :: l, e, x => run J l (fun j => e (j+1)) (J i x + e 0)

/-- Apply all later error propagators to each local error before adding. -/
def transmitted (J : I → V →L[ℝ] V) : List I → (ℕ → V) → V
  | [], _ => 0
  | _ :: l, e => Sweep J l (e 0) + transmitted J l (fun j => e (j+1))

theorem expansion (J : I → V →L[ℝ] V) (l : List I) (e : ℕ → V) (x : V) :
    run J l e x = Sweep J l x + transmitted J l e := by
  induction l generalizing x e with
  | nil => simp [run, Sweep, transmitted]
  | cons i l ih =>
    rw [run, ih, transmitted, Sweep, ContinuousLinearMap.comp_apply, map_add, add_assoc]

variable [CompleteSpace V]
variable (W : I → Submodule ℝ V) [∀ i, (W i).HasOrthogonalProjection]
variable (J K : ℕ → I → V →L[ℝ] V) (l : ℕ → List I)

theorem common_bound {c : ℝ} (valid : ∀ n, Valid W (J n) (K n))
    (cost : ∀ n, Budget W (J n) (K n) (l n) c) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ q^2 = 1 - 1/c ∧
      ∀ n (x : V), ‖Sweep (J n) (l n) x‖ ≤ q * ‖x‖ := by
  have hc := (cost 0).1
  have hp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have nonneg : 0 ≤ 1-1/c := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa))
  let q := Real.sqrt (1-1/c)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hs : q^2 = 1-1/c := Real.sq_sqrt nonneg
  refine ⟨q,hq,?_,hs,?_⟩
  · have : 0 < 1/c := by positivity
    nlinarith
  · intro n x
    have ha := (norm_iff W (J n) (K n) (valid n) (l n) hc).mp (cost n)
    have h : ‖Sweep (J n) (l n)‖ ≤ q := by nlinarith
    exact ((Sweep (J n) (l n)).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

variable (e : ℕ → ℕ → V) (X : ℕ → V)

theorem limit_iff {c : ℝ} (valid : ∀ n, Valid W (J n) (K n))
    (cost : ∀ n, Budget W (J n) (K n) (l n) c)
    (step : ∀ n, X (n+1) = run (J n) (l n) (e n) (X n)) :
    Tendsto X atTop (𝓝 0) ↔
      Tendsto (fun n => transmitted (J n) (l n) (e n)) atTop (𝓝 0) := by
  obtain ⟨q,hq,hlt,_,hb⟩ := common_bound W J K l valid cost
  have he (n : ℕ) : X (n+1) = Sweep (J n) (l n) (X n) + transmitted (J n) (l n) (e n) :=
    (step n).trans (expansion _ _ _ _)
  constructor
  · intro h
    have ht : Tendsto (fun n => Sweep (J n) (l n) (X n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have upper := h.norm.const_mul q
      rw [norm_zero, mul_zero] at upper
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n _) upper
    have hh := ((tendsto_add_atTop_iff_nat 1).mpr h).sub ht
    rw [sub_zero] at hh
    exact hh.congr (fun n => by
      rw [he, add_sub_cancel_left])
  · intro h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply VanishingDefect.tail_zero hq hlt (fun _ => norm_nonneg _)
      (tendsto_zero_iff_norm_tendsto_zero.mp h)
    intro n
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (hb n _) _)

theorem projection_iff {c : ℝ} (cost : ∀ n, XZ.Admissible W (l n) c)
    (step : ∀ n, X (n+1) = run (exactMap W) (l n) (e n) (X n)) :
    Tendsto X atTop (𝓝 0) ↔
      Tendsto (fun n => transmitted (exactMap W) (l n) (e n)) atTop (𝓝 0) :=
  limit_iff W (fun _ => exactMap W) (fun _ => exactMap W) l e X
    (fun _ => exact_valid W) (fun n => (exact_budget W (l n) c).mpr (cost n)) step

omit [CompleteSpace V] in
theorem two_visits (P : I → V →L[ℝ] V) (i j : I) (v : V) :
    transmitted P [i,j] (fun n => if n = 0 then v else -(P j v)) = 0 := by
  simp [transmitted, Sweep]

def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def scalar (n : ℕ) (_ : Unit) := relax (⊤ : Submodule ℝ ℝ) (weight n)
def noise (n : ℕ) (_ : ℕ) : ℝ := weight n

theorem scalar_valid (n : ℕ) :
    Valid (fun _ => (⊤ : Submodule ℝ ℝ)) (scalar n) (scalar n) := by
  intro i
  apply damped
  · unfold weight
    positivity
  · unfold weight
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem scalar_strict (n : ℕ) : ‖Sweep (scalar n) [()]‖ ^ 2 < 1 := by
  apply (strict_iff _ _ _ (scalar_valid n) [()]).mpr
  simp [XZ.total]

theorem scalar_run (n : ℕ) : run (scalar n) [()] (noise n) 1 = 1 := by
  have hp : (⊤ : Submodule ℝ ℝ).starProjection 1 = 1 :=
    Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  simp [run, noise, scalar, relax_apply, hp]

theorem scalar_vanish :
    Tendsto (fun n => transmitted (scalar n) [()] (noise n)) atTop (𝓝 0) := by
  simpa [transmitted, Sweep, noise, weight] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem no_common_cost : ¬ ∃ c, ∀ n, Budget (fun _ => (⊤ : Submodule ℝ ℝ))
    (scalar n) (scalar n) [()] c := by
  rintro ⟨c,hc⟩
  have h := (limit_iff _ scalar scalar (fun _ => [()]) noise (fun _ => (1:ℝ))
    scalar_valid hc (fun n => (scalar_run n).symm)).mpr scalar_vanish
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- With weight 1/(n+1), n times the state telescopes, even at the first visit. -/
theorem scalar_balance (x d : ℕ → ℝ)
    (step : ∀ n, x (n+1) = run (scalar n) [()] (fun _ => d n) (x n)) (n : ℕ) :
    (n : ℝ) * x n = ∑ i ∈ Finset.range n, ((i : ℝ)+1) * d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (⊤ : Submodule ℝ ℝ).starProjection (x n) = x n :=
      Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
    rw [Finset.sum_range_succ, ← ih, step, Nat.cast_succ]
    simp only [run, scalar, relax_apply, hp, smul_eq_mul, weight]
    have : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem scalar_test (x d : ℕ → ℝ)
    (step : ∀ n, x (n+1) = run (scalar n) [()] (fun _ => d n) (x n)) (z : ℝ) :
    Tendsto x atTop (𝓝 z) ↔ Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, ((i : ℝ)+1) * d i) / (n : ℝ)) atTop (𝓝 z) := by
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← scalar_balance x d step, mul_div_cancel_left₀ _ hp]

theorem alternating :
    Tendsto (fun n => (∑ i ∈ Finset.range n, ((i : ℝ)+1) * ((-1:ℝ)^i * weight i)) /
      (n : ℝ)) atTop (𝓝 0) := by
  have alt (n : ℕ) : 2 * (∑ i ∈ Finset.range n, ((i : ℝ)+1) * ((-1:ℝ)^i * weight i)) =
      1 - (-1:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih,pow_succ,weight]
      have : (n : ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  rw [norm_div, Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := norm_sub_le (1 : ℝ) ((-1:ℝ)^n)
  rw [← alt n, norm_mul, norm_pow] at h
  norm_num at h
  simpa only [Real.norm_eq_abs] using h

theorem same_size (x : ℕ → ℝ)
    (step : ∀ n, x (n+1) = run (scalar n) [()] (fun _ => (-1:ℝ)^n * weight n) (x n)) :
    Tendsto x atTop (𝓝 0) ∧
    (∀ n : ℕ, |(-1:ℝ)^n * weight n| = |noise n 0|) ∧
    (∀ n, run (scalar n) [()] (noise n) 1 = 1) := by
  refine ⟨(scalar_test _ _ step 0).mpr alternating, ?_, scalar_run⟩
  intro n
  simp [noise, abs_mul, abs_pow]

end DDM.VariableSweep
