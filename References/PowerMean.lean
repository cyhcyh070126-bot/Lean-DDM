import Lean
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/- Deterministic limit of two power objectives. See PowerTests.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerMean
open Filter Topology

/-- Index i represents power i+1 throughout. -/
def score (z : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ i ∈ Finset.range K, z i * Real.exp (z i)) / ∑ i ∈ Finset.range K, Real.exp (z i)

theorem denominator (z : ℕ → ℝ) {K : ℕ} (hk : 0 < K) :
    0 < ∑ i ∈ Finset.range K, Real.exp (z i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr hk⟩

theorem finite {z : ℕ → ℕ → ℝ} {a : ℕ → ℝ} (h : ∀ i, Tendsto (fun m => z m i) atTop (𝓝 (a i)))
    {K : ℕ} (hk : 0 < K) :
    Tendsto (fun m => score (z m) K) atTop (𝓝 (score a K)) := by
  unfold score
  apply Tendsto.div _ _ (denominator a hk).ne'
  · exact tendsto_finsetSum _ (fun i _ => (h i).mul (h i).rexp)
  · exact tendsto_finsetSum _ (fun i _ => (h i).rexp)

theorem asymptotic {a : ℕ → ℝ} {r : ℝ} (h : Tendsto a atTop (𝓝 r)) :
    Tendsto (score a) atTop (𝓝 r) := by
  have hratio := ((h.mul h.rexp).cesaro).div (h.rexp.cesaro) (Real.exp_pos r).ne'
  rw [mul_div_cancel_right₀ _ (Real.exp_pos r).ne'] at hratio
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

def curve {A : Type*} [NormedRing A] (T : A) (i : ℕ) : ℝ :=
  ‖T^(i+1)‖ ^ ((↑(i+1) : ℝ)⁻¹)

theorem power {A : Type*} [NormedRing A] (T : A) :
    Tendsto (curve T) atTop (𝓝 (gelfandRadius T)) :=
  (tendsto_gelfandRadius T).comp (tendsto_add_atTop_nat 1)

theorem softmax {A : Type*} [NormedRing A] (T : A) :
    Tendsto (score (curve T)) atTop (𝓝 (gelfandRadius T)) :=
  asymptotic (power T)

theorem complex {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : A) :
    spectralRadius ℂ T = ENNReal.ofReal (gelfandRadius T) :=
  spectrum.spectralRadius_eq_gelfandRadius T

theorem zero_risk_impossible (p : ℝ) (hp : p ≤ 1) : ¬ 1 - (0:ℝ) < p := by
  linarith

end PowerMean

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `PowerMean)
  unless names.contains `PowerMean.softmax && names.contains `PowerMean.complex do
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
    IO.println ("POWERS " ++ record.compress)

#print axioms PowerMean.softmax
#print axioms PowerMean.complex
