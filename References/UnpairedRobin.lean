import Lean
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- One unrelaxed Robin-Neumann exchange. See UnpairedRobin.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace UnpairedRobin
variable {p m a b f g : ℝ}

def rate (p f g : ℝ) := |p-g| / (p+f)
def worst (p m a b : ℝ) := max (p-a) (b-p) / (p+m)
def mid (a b : ℝ) := (a+b)/2

theorem band (hp : 0 < p) (hf : 0 < f) (hg : 0 < g) :
    rate p f g < 1 ↔ g-f < 2*p := by
  rw [rate, div_lt_one (by positivity), abs_lt]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

theorem exceeds : Real.sqrt (1*16) = 4 ∧ rate 4 1 16 = 12/5 ∧
    ¬ rate 4 1 16 < 1 ∧ rate 16 1 16 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num
  · norm_num [rate, abs_of_neg]
  · rw [band (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · norm_num [rate]

theorem bound (hp : 0 < p) (hm : 0 < m) (hf : m ≤ f) (hl : a ≤ g) (hu : g ≤ b) :
    rate p f g ≤ worst p m a b := by
  unfold rate worst
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (add_le_add_right hf p)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith [le_max_right (p-a) (b-p)],
    by linarith [le_max_left (p-a) (b-p)]⟩

theorem attained (p m : ℝ) (hab : a ≤ b) :
    ∃ g, a ≤ g ∧ g ≤ b ∧ rate p m g = worst p m a b := by
  rcases le_total (p-a) (b-p) with h|h
  · exact ⟨b, hab, le_rfl, by rw [rate, worst, max_eq_right h,
      abs_of_nonpos (show p-b ≤ 0 by linarith), neg_sub]⟩
  · exact ⟨a, le_rfl, hab, by rw [rate, worst, max_eq_left h,
      abs_of_nonneg (show 0 ≤ p-a by linarith)]⟩

theorem uniform (hp : 0 < p) (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) :
    (∃ q < 1, ∀ f g, m ≤ f → a ≤ g → g ≤ b → rate p f g ≤ q) ↔ b-m < 2*p := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact (band hp hm (ha.trans_le hab)).mp ((h m b le_rfl hab le_rfl).trans_lt hq)
  · intro h
    obtain ⟨g,hl,hu,he⟩ := attained p m hab
    refine ⟨worst p m a b, ?_, fun _ _ hf hl hu => bound hp hm hf hl hu⟩
    rw [← he, band hp hm (ha.trans_le hl)]
    linarith

theorem midpoint_value (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) :
    worst (mid a b) m a b = (b-a)/(2*m+a+b) := by
  have hb := ha.trans_le hab
  unfold worst mid
  rw [max_eq_left (by linarith)]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

theorem optimal (hp : 0 < p) (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b)
    (hne : p ≠ mid a b) : worst (mid a b) m a b < worst p m a b := by
  have hb := ha.trans_le hab
  rw [midpoint_value hm ha hab, worst, div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold mid at hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_pos (add_pos hb hm) (sub_pos.mpr h)]
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_pos (add_pos ha hm) (sub_pos.mpr h)]

end UnpairedRobin

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `UnpairedRobin)
  unless names.contains `UnpairedRobin.uniform && names.contains `UnpairedRobin.optimal do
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
    IO.println ("UNPAIRED " ++ record.compress)

#print axioms UnpairedRobin.uniform
#print axioms UnpairedRobin.optimal
