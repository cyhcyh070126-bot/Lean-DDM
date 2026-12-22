import Lean
import PowerMean
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/- Sample maxima on a unit sphere. Index m observes x 0 through x m. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerProbe
open Filter Topology PowerMean

variable {E 𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

abbrev UnitVec (E : Type*) [NormedAddCommGroup E] := {u : E // ‖u‖ = 1}

def peak (A : E →L[𝕜] E) (x : ℕ → UnitVec E) : ℕ → ℝ
  | 0 => ‖A (x 0)‖
  | n+1 => max (peak A x n) ‖A (x (n+1))‖

variable (A : E →L[𝕜] E) (x : ℕ → UnitVec E)

theorem mono : Monotone (peak A x) :=
  monotone_nat_of_le_succ fun n => by rw [peak]; exact le_max_left _ _

theorem bounded (n : ℕ) : peak A x n ≤ ‖A‖ := by
  have h (j : ℕ) : ‖A (x j)‖ ≤ ‖A‖ := by
    simpa only [(x j).property, mul_one] using A.le_opNorm (x j)
  induction n with
  | zero => exact h _
  | succ n ih => rw [peak]; exact max_le ih (h _)

theorem sampled (n : ℕ) : ‖A (x n)‖ ≤ peak A x n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [peak]; exact le_max_right _ _

variable [NormedAlgebra ℝ 𝕜]

/-- To certify one-step contraction from finitely many probes, a covering radius
is extra information. No independence assumption is needed in this direction. -/
theorem net_bound {d : ℝ} {m : ℕ} (hd : d < 1)
    (hnet : ∀ u : UnitVec E, ∃ i ≤ m, ‖(u : E) - (x i : E)‖ ≤ d) :
    ‖A‖ ≤ peak A x m / (1-d) := by
  have ha : 0 ≤ peak A x m := (norm_nonneg _).trans (sampled A x m)
  have hd' : 0 ≤ d := by
    obtain ⟨_,_,h⟩ := hnet (x 0)
    exact (norm_nonneg _).trans h
  have hb : ‖A‖ ≤ peak A x m + ‖A‖*d := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    obtain ⟨i,hi,he⟩ := hnet ⟨u,hu⟩
    have h1 : ‖A (u - x i)‖ ≤ ‖A‖*d :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    rw [map_sub] at h1
    have h2 := (sampled A x i).trans (mono A x hi)
    linarith [norm_sub_norm_le (A u) (A (x i))]
  rw [le_div_iff₀ (by linarith : 0 < 1-d)]
  linarith

theorem exact_limit (hx : DenseRange x) : Tendsto (peak A x) atTop (𝓝 ‖A‖) := by
  have bd : BddAbove (Set.range (peak A x)) := ⟨‖A‖, by rintro _ ⟨n,rfl⟩; exact bounded A x n⟩
  let C := ⨆ n, peak A x n
  have h (n : ℕ) : ‖A (x n)‖ ≤ C := (sampled A x n).trans (le_ciSup bd n)
  have hc : IsClosed {u : UnitVec E | ‖A u‖ ≤ C} :=
    isClosed_le (A.continuous.comp continuous_subtype_val).norm continuous_const
  have he : C = ‖A‖ := by
    apply le_antisymm (ciSup_le (bounded A x))
    apply ContinuousLinearMap.opNorm_le_of_unit_norm ((norm_nonneg _).trans (h 0))
    intro u hu
    exact (closure_minimal (Set.range_subset_iff.mpr h) hc) (hx ⟨u,hu⟩)
  exact he ▸ tendsto_atTop_ciSup (mono A x) bd

def estimate (m i : ℕ) : ℝ := peak (A^(i+1)) x m ^ ((↑(i+1) : ℝ)⁻¹)

theorem observed (hx : DenseRange x) (i : ℕ) :
    Tendsto (fun m => estimate A x m i) atTop (𝓝 (curve A i)) := by
  exact (exact_limit (A^(i+1)) x hx).rpow_const (Or.inr (by positivity))

theorem weighted (hx : DenseRange x) {K : ℕ} (hk : 0 < K) :
    Tendsto (fun m => score (estimate A x m) K) atTop (𝓝 (score (curve A) K)) :=
  PowerMean.finite (observed A x hx) hk

end PowerProbe

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `PowerProbe)
  unless names.contains `PowerProbe.weighted && names.contains `PowerProbe.exact_limit do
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
    IO.println ("PROBE " ++ record.compress)

#print axioms PowerProbe.weighted
#print axioms PowerProbe.exact_limit
