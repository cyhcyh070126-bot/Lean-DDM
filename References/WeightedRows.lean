import Lean
import DDM.MatrixEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Positive scaling for real H-matrices. See WeightedSchwarz.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace WeightedRows
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B : Matrix ι ι ℝ} {w x : ι → ℝ} {μ R : ℝ}

def comparison (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j = i then |A i i| else -|A i j|

def off (A : Matrix ι ι ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ univ.erase i, |A i j| * w j

def dominant (A : Matrix ι ι ℝ) (w : ι → ℝ) (μ : ℝ) : Prop :=
  ∀ i, 0 < w i ∧ 0 < |A i i| ∧ off A w i ≤ μ * (|A i i| * w i)

def inside (w x : ι → ℝ) (R : ℝ) : Prop := ∀ i, |x i| ≤ R*w i

theorem split (A : Matrix ι ι ℝ) (w : ι → ℝ) (i : ι) :
    (comparison A *ᵥ w) i = |A i i| * w i - off A w i := by
  have h : ∑ j ∈ univ.erase i, comparison A i j * w j = -off A w i := by
    rw [off, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp [comparison, (mem_erase.mp hj).1]
  change ∑ j, comparison A i j * w j = _
  rw [← sum_erase_add _ _ (mem_univ i), h]
  simp only [comparison, of_apply, ite_true]
  ring

theorem scaling [Nonempty ι] (h : comparison A * B = 1)
    (hb : ∀ i j, 0 ≤ B i j) : ∃ w μ, 0 ≤ μ ∧ μ < 1 ∧ dominant A w μ := by
  let w := B *ᵥ (1 : ι → ℝ)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    exact sum_nonneg fun j _ => mul_nonneg (hb i j) zero_le_one
  have ho (i : ι) : 0 ≤ off A w i :=
    sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw j)
  have hl (i : ι) : off A w i < |A i i| * w i := by
    have e : (comparison A *ᵥ w) i = 1 := by
      rw [show w = B *ᵥ (1 : ι → ℝ) from rfl, mulVec_mulVec, h, one_mulVec]
      rfl
    rw [split] at e
    linarith
  have hp (i : ι) := lt_of_le_of_lt (ho i) (hl i)
  let f := fun i => off A w i / (|A i i| * w i)
  obtain ⟨m, _, hm⟩ := univ.exists_max_image f univ_nonempty
  refine ⟨w, f m, div_nonneg (ho m) (hp m).le, (div_lt_one (hp m)).mpr (hl m), ?_⟩
  intro i
  have h1 : 0 < w i := pos_of_mul_pos_right (hp i) (abs_nonneg _)
  exact ⟨h1, pos_of_mul_pos_left (hp i) (hw i), (div_le_iff₀ (hp i)).mp (hm i (mem_univ _))⟩

omit [DecidableEq ι] in
theorem maximum [Nonempty ι] (hw : ∀ i, 0 < w i) (x : ι → ℝ) :
    ∃ R, 0 ≤ R ∧ inside w x R ∧ ∃ i, |x i| = R*w i := by
  obtain ⟨m, _, hm⟩ := univ.exists_max_image (fun i => |x i| / w i) univ_nonempty
  exact ⟨_, div_nonneg (abs_nonneg (x m)) (hw m).le,
    fun i => (div_le_iff₀ (hw i)).mp (hm i (mem_univ i)), m,
    (div_mul_cancel₀ _ (hw m).ne').symm⟩

theorem row (hd : dominant A w μ) (hr : 0 ≤ R) (hx : inside w x R) (i : ι) :
    |A i i| * |x i| ≤ |(A *ᵥ x) i| + μ * (|A i i| * w i) * R := by
  let t := fun j => A i j * x j
  have he : A i i * x i = (A *ᵥ x) i - ∑ j ∈ univ.erase i, t j := by
    change t i = ∑ j, t j - _
    rw [← sum_erase_add _ _ (mem_univ i), add_sub_cancel_left]
  rw [← abs_mul, he]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sum_le_sum_abs t _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hd i).2.2 hr))
  rw [off, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [show t j = A i j * x j from rfl, abs_mul, mul_assoc, mul_comm (w j)]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

end WeightedRows

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `WeightedRows)
  unless names.contains `WeightedRows.scaling && names.contains `WeightedRows.row do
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
    IO.println ("ROWS " ++ record.compress)

#print axioms WeightedRows.scaling
#print axioms WeightedRows.row
