import Lean
import PowerProbe
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- A data-independent criterion that holds simultaneously for all linear
   maps on a real Hilbert space. See ProbeCoverage.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace ProbeCaps
open PowerProbe ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x : ℕ → UnitVec E} {m : ℕ} {c d : ℝ}

def covers (x : ℕ → UnitVec E) (m : ℕ) (c : ℝ) : Prop :=
  ∀ u : UnitVec E, ∃ i ≤ m, c ≤ |⟪(u : E), (x i : E)⟫|

theorem ball (hd : 0 ≤ d) (h : ∀ u : UnitVec E, ∃ i ≤ m, ‖(u : E) - (x i : E)‖ ≤ d) :
    covers x m (1-d^2/2) := by
  intro u
  obtain ⟨i,hi,hu⟩ := h u
  have hs := (sq_le_sq₀ (norm_nonneg _) hd).mpr hu
  rw [norm_sub_sq_real, u.property, (x i).property] at hs
  exact ⟨i,hi,le_trans (by linarith) (le_abs_self _)⟩

theorem peak_location (A : E →L[ℝ] E) (x : ℕ → UnitVec E) (m : ℕ) :
    ∃ i ≤ m, peak A x m = ‖A (x i)‖ := by
  induction m with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨i, hi, he⟩ := ih
    rw [peak]
    rcases le_total (peak A x n) ‖A (x (n+1))‖ with h | h
    · exact ⟨_,le_rfl,max_eq_right h⟩
    · exact ⟨_,Nat.le_succ_of_le hi,(max_eq_left h).trans he⟩

theorem direction (h : covers x m c) (u : E) :
    ∃ i ≤ m, c * ‖u‖ ≤ |⟪u, (x i : E)⟫| := by
  by_cases hu : u = 0
  · exact ⟨0, Nat.zero_le m, by simp [hu]⟩
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨i,hi,hi'⟩ := h ⟨_,hv⟩
  change c ≤ |⟪‖u‖⁻¹ • u, (x i : E)⟫| at hi'
  rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at hi'
  exact ⟨i,hi,(le_div_iff₀ hp).mp hi'⟩

theorem necessary (h : ∀ A : E →L[ℝ] E, c*‖A‖ ≤ peak A x m) : covers x m c := by
  intro u
  let P := InnerProductSpace.rankOne ℝ (u : E) (u : E)
  obtain ⟨i,hi,he⟩ := peak_location P x m
  have hl := h P
  rw [he] at hl
  simpa only [P, InnerProductSpace.norm_rankOne, InnerProductSpace.rankOne_apply, norm_smul,
    Real.norm_eq_abs, u.property, mul_one] using (show ∃ i ≤ m, c*‖P‖ ≤ ‖P (x i)‖ from ⟨i,hi,hl⟩)

theorem invisible {u : UnitVec E} (h : ∀ i ≤ m, ⟪(u : E), (x i : E)⟫ = 0) (s : ℝ) :
    ∃ A : E →L[ℝ] E, ‖A‖ = |s| ∧ peak A x m = 0 := by
  let A := s • InnerProductSpace.rankOne ℝ (u : E) (u : E)
  obtain ⟨i,hi,he⟩ := peak_location A x m
  refine ⟨A, ?_, ?_⟩
  · simp only [A,norm_smul,InnerProductSpace.norm_rankOne,Real.norm_eq_abs,u.property,mul_one]
  · rw [he]
    simp [A,InnerProductSpace.rankOne_apply,h i hi]

variable [CompleteSpace E]

theorem sufficient (hc : 0 < c) (h : covers x m c) (A : E →L[ℝ] E) :
    c*‖A‖ ≤ peak A x m := by
  have h0 : 0 ≤ peak A x m := (norm_nonneg _).trans (sampled A x m)
  rw [mul_comm, ← le_div_iff₀ hc, ← (adjoint (𝕜:=ℝ) (E:=E) (F:=E)).norm_map A]
  apply opNorm_le_of_unit_norm (div_nonneg h0 hc.le)
  intro y hy
  obtain ⟨i,hi,he⟩ := direction h (adjoint A y)
  rw [le_div_iff₀ hc, mul_comm]
  rw [adjoint_inner_left] at he
  have ht := abs_real_inner_le_norm y (A (x i))
  rw [hy, one_mul] at ht
  exact he.trans (ht.trans ((sampled A x i).trans (mono A x hi)))

theorem exact_iff (hc : 0 < c) :
    covers x m c ↔ ∀ A : E →L[ℝ] E, c*‖A‖ ≤ peak A x m :=
  ⟨sufficient hc, necessary⟩

theorem noisy (hc : 0 < c) (h : covers x m c) (A : E →L[ℝ] E) {err b : ℝ} {y : ℕ → E}
    (hnoise : ∀ i ≤ m, ‖A (x i) - y i‖ ≤ err)
    (htest : ∀ i ≤ m, ‖y i‖ ≤ b) (margin : b + err < c) : ‖A‖ < 1 := by
  obtain ⟨i,hi,he⟩ := peak_location A x m
  have hp := sufficient hc h A
  rw [he] at hp
  apply lt_of_mul_lt_mul_left _ hc.le
  rw [mul_one]
  linarith [norm_sub_norm_le (A (x i)) (y i), hnoise i hi, htest i hi]

end ProbeCaps

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `ProbeCaps)
  unless names.contains `ProbeCaps.exact_iff && names.contains `ProbeCaps.noisy do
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
    IO.println ("CAPS " ++ record.compress)

#print axioms ProbeCaps.exact_iff
#print axioms ProbeCaps.noisy
