import Lean
import RestrictedNewton
import Mathlib.Tactic.NormNum

/- Signed defects in the restricted Newton correction. The full and reduced
   steps here start from a common trace. See RestrictedNewton.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace NewtonDefect
open RestrictedNewton

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {F : E → E} {G : S → S} {R : E →L[ℝ] S} {A : E →L[ℝ] E} {B : S →L[ℝ] S}
  {u s : E} {t : S} {β : ℝ}

def defect (R : E →L[ℝ] S) (A : E →L[ℝ] E) (B : S →L[ℝ] S) : E →L[ℝ] S :=
  B.comp R - R.comp A

def gap (R : E →L[ℝ] S) (u s : E) (t : S) : S := R u - t - R (u-s)

theorem identity (F : E → E) (G : S → S) (R : E →L[ℝ] S)
    (A : E →L[ℝ] E) (B : S →L[ℝ] S) (u s : E) (t : S) :
    B (gap R u s t) = R (F u) - G (R u) + defect R A B s +
      R (A s - F u) - (B t - G (R u)) := by
  simp only [gap, defect, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

theorem norm_budget (hf : ∀ w, β * ‖w‖ ≤ ‖B w‖) (F : E → E) (G : S → S)
    (R : E →L[ℝ] S) (A : E →L[ℝ] E) (u s : E) (t : S) :
    β * ‖gap R u s t‖ ≤ ‖R (F u) - G (R u)‖ + ‖defect R A B‖ * ‖s‖ +
      ‖R‖ * ‖A s - F u‖ + ‖B t - G (R u)‖ := by
  apply (hf _).trans
  rw [identity F G R A]
  apply norm_sub_le_of_le _ le_rfl
  apply norm_add_le_of_le _ (R.le_opNorm _)
  exact norm_add_le_of_le le_rfl ((defect R A B).le_opNorm _)

theorem bound (hb : 0 < β) (hf : ∀ w, β * ‖w‖ ≤ ‖B w‖)
    (F : E → E) (G : S → S) (R : E →L[ℝ] S) (A : E →L[ℝ] E)
    (u s : E) (t : S) :
    ‖gap R u s t‖ ≤ (‖R (F u) - G (R u)‖ + ‖defect R A B‖ * ‖s‖ +
      ‖R‖ * ‖A s - F u‖ + ‖B t - G (R u)‖) / β := by
  rw [le_div_iff₀ hb, mul_comm]
  exact norm_budget hf F G R A u s t

theorem restricted_residual (h : agrees R F G) (hf : HasFDerivAt F A u)
    (hg : HasFDerivAt G B (R u)) (s : E) (t : S) :
    B (gap R u s t) = R (A s - F u) - (B t - G (R u)) := by
  have d : defect R A B = 0 := by rw [defect, commute h hf hg, sub_self]
  rw [identity F G R A, d, h u, sub_self, zero_apply, zero_add, zero_add]

theorem matching_iff (h : agrees R F G) (hf : HasFDerivAt F A u)
    (hg : HasFDerivAt G B (R u)) (hi : Function.Injective B) (s : E) (t : S) :
    R (u-s) = R u - t ↔ R (A s - F u) = B t - G (R u) := by
  have e : B (gap R u s t) = 0 ↔ gap R u s t = 0 := by
    rw [← map_zero B, hi.eq_iff, map_zero]
  rw [← sub_eq_zero (a:=R (A s - F u)), ← restricted_residual h hf hg, e, gap, sub_eq_zero]
  exact eq_comm

theorem matched_bound (h : agrees R F G) (hf : HasFDerivAt F A u)
    (hg : HasFDerivAt G B (R u)) (hb : 0 < β)
    (stable : ∀ w, β * ‖w‖ ≤ ‖B w‖) (s : E) (t : S) :
    ‖gap R u s t‖ ≤ ‖R (A s - F u) - (B t - G (R u))‖ / β := by
  rw [← restricted_residual h hf hg, le_div_iff₀ hb, mul_comm]
  exact stable _

/-- Matching only the residual values at the starting state misses the derivative. -/
theorem point_agreement_insufficient :
    ∃ (F G : ℝ → ℝ) (A B : ℝ →L[ℝ] ℝ) (s t : ℝ),
     F 0 = G 0 ∧ HasFDerivAt F A 0 ∧ HasFDerivAt G B 0 ∧
     Function.Injective A ∧ Function.Injective B ∧
     A s = F 0 ∧ B t = G 0 ∧ |(0-t) - (0-s)| = 1/2 := by
  let I := ContinuousLinearMap.id ℝ ℝ
  refine ⟨fun x => x+1, fun x => (x+x)+1, I, I+I, 1, 1/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · exact I.hasFDerivAt.add_const 1
  · exact (I.hasFDerivAt.add I.hasFDerivAt).add_const 1
  · exact fun _ _ e => e
  · intro a b e
    change a+a = b+b at e
    linarith
  · norm_num [I]
  · norm_num [I]
  · norm_num

end NewtonDefect

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `NewtonDefect)
  unless names.contains `NewtonDefect.matching_iff && names.contains `NewtonDefect.point_agreement_insufficient do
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
    IO.println ("DEFECT " ++ record.compress)

#print axioms NewtonDefect.matching_iff
#print axioms NewtonDefect.point_agreement_insufficient
