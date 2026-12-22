import Lean
import NewtonDefect

/- Relative tolerances, sharpness and transport along two trajectories.
   Subtractive corrections follow RestrictedNewton.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace NewtonBudget
open RestrictedNewton NewtonDefect

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {F : E → E} {G : S → S} {R : E →L[ℝ] S} {A : E →L[ℝ] E} {B : S →L[ℝ] S}
  {β η : ℝ}

theorem forcing {u s : E} {t : S} (h : agrees R F G) (hf : HasFDerivAt F A u)
    (hg : HasFDerivAt G B (R u)) (stable : ∀ w, β * ‖w‖ ≤ ‖B w‖)
    (hn : 0 ≤ η) (hs : ‖A s - F u‖ ≤ η * ‖F u‖)
    (ht : ‖B t - G (R u)‖ ≤ η * ‖G (R u)‖) :
    β * ‖gap R u s t‖ ≤ 2 * η * ‖R‖ * ‖F u‖ := by
  apply (stable _).trans
  rw [restricted_residual h hf hg]
  have h1 := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg R))
  rw [← h u] at ht ⊢
  have h2 := ht.trans (mul_le_mul_of_nonneg_left (R.le_opNorm _) hn)
  refine (norm_sub_le_of_le h1 h2).trans ?_
  linarith

theorem attain (hn : 0 ≤ η) :
    ∃ s t : ℝ, |s-1| = η * |(1:ℝ)| ∧ |t-1| = η * |(1:ℝ)| ∧
      ‖gap (ContinuousLinearMap.id ℝ ℝ) 1 s t‖ = 2 * η := by
  refine ⟨1+η,1-η,?_,?_,?_⟩
  · rw [add_sub_cancel_left, abs_of_nonneg hn, abs_one, mul_one]
  · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hn, abs_one, mul_one]
  · change ‖1-(1-η)-(1-(1+η))‖ = 2*η
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

theorem sharp {C : ℝ} (hn : 0 < η)
    (hC : ∀ s t : ℝ, |s-1| ≤ η → |t-1| ≤ η →
      ‖gap (ContinuousLinearMap.id ℝ ℝ) 1 s t‖ ≤ C*η) : 2 ≤ C := by
  obtain ⟨s,t,hs,ht,he⟩ := attain hn.le
  rw [abs_one,mul_one] at hs ht
  exact le_of_mul_le_mul_right (he.symm.le.trans (hC s t hs.le ht.le)) hn

theorem transport {u s : E} {v : S} {V : S → S} {q b : ℝ}
    (hq : ‖V v - V (R u)‖ ≤ q * ‖v - R u‖)
    (hb : ‖gap R u s (R u - V (R u))‖ ≤ b) :
    ‖V v - R (u-s)‖ ≤ q*‖v-R u‖ + b := by
  rw [gap, sub_sub_cancel] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V (R u)) _).trans (add_le_add hq hb)

theorem trajectory {u s : ℕ → E} {v : ℕ → S} {V : ℕ → S → S} {q b a : ℕ → ℝ}
    (hu : ∀ n, u (n+1) = u n - s n) (hv : ∀ n, v (n+1) = V n (v n))
    (hl : ∀ n, 0 ≤ q n)
    (hq : ∀ n, ‖V n (v n) - V n (R (u n))‖ ≤ q n * ‖v n - R (u n)‖)
    (hb : ∀ n, ‖gap R (u n) (s n) (R (u n)-V n (R (u n)))‖ ≤ b n)
    (h0 : ‖v 0 - R (u 0)‖ ≤ a 0) (ha : ∀ n, q n*a n + b n ≤ a (n+1)) :
    ∀ n, ‖v n - R (u n)‖ ≤ a n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [hu,hv]
    exact (transport (hq n) (hb n)).trans
      ((add_le_add_left (mul_le_mul_of_nonneg_left ih (hl n)) _).trans (ha n))

theorem invariant {u s : ℕ → E} {v : ℕ → S} {V : ℕ → S → S} {q : ℕ → ℝ}
    {J : ℕ → E →L[ℝ] E} {K : ℕ → S →L[ℝ] S} {α ε : ℕ → ℝ} {τ : ℝ}
    (h : agrees R F G)
    (hu : ∀ n, u (n+1) = u n - s n) (hv : ∀ n, v (n+1) = V n (v n))
    (hf : ∀ n, HasFDerivAt F (J n) (u n))
    (hg : ∀ n, HasFDerivAt G (K n) (R (u n)))
    (hp : ∀ n, 0 < α n) (stable : ∀ n w, α n*‖w‖ ≤ ‖K n w‖)
    (hn : ∀ n, 0 ≤ ε n)
    (hs : ∀ n, ‖J n (s n) - F (u n)‖ ≤ ε n * ‖F (u n)‖)
    (ht : ∀ n, ‖K n (R (u n)-V n (R (u n))) - G (R (u n))‖ ≤ ε n * ‖G (R (u n))‖)
    (hl : ∀ n, 0 ≤ q n)
    (hq : ∀ n, ‖V n (v n) - V n (R (u n))‖ ≤ q n * ‖v n - R (u n)‖)
    (h0 : ‖v 0 - R (u 0)‖ ≤ τ)
    (budget : ∀ n, q n * τ + 2 * ε n * ‖R‖ * ‖F (u n)‖ / α n ≤ τ) :
    ∀ n, ‖v n - R (u n)‖ ≤ τ := by
  refine trajectory (a:=fun _ => τ) (b:=fun n => 2*ε n*‖R‖*‖F (u n)‖/α n)
    hu hv hl hq ?_ h0 budget
  intro n
  rw [le_div_iff₀ (hp n),mul_comm]
  exact forcing h (hf n) (hg n) (stable n) (hn n) (hs n) (ht n)

end NewtonBudget

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `NewtonBudget)
  unless names.contains `NewtonBudget.invariant && names.contains `NewtonBudget.sharp do
    throwError "Missing companion declarations"
  let sorted := fun (xs : Array Name) => (xs.map Name.toString).qsort (· < ·)
  for n in names do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    let body ← match ci with
      | .thmInfo t => pure t.value
      | .defnInfo d => pure d.value
      | _ => throwError "Unexpected declaration kind for {n}"
    let record := Json.mkObj [
      ("id", toJson n.toString), ("axioms", toJson (sorted axs)),
      ("typeRefs", toJson (sorted ci.type.getUsedConstants)),
      ("bodyRefs", toJson (sorted body.getUsedConstants))]
    IO.println ("SWEEP " ++ record.compress)

#print axioms NewtonBudget.invariant
#print axioms NewtonBudget.sharp
