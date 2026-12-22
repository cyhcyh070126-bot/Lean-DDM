import Lean
import RobinBand

/- Extend the zero-overlap reflection test to unequal mode budgets.
   See ModeBudget.md for assumptions and the comparison with interval Helly. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace ModeBudget
open DDM.Modes DDM.Robust RobinBand

def low (t d : ℝ) := (1-d)*t/(1+d)
def high (t d : ℝ) := (1+d)*t/(1-d)

variable {ι : Type*} {T E : ι → ℝ} {p c t d : ℝ}

def valid (T E : ι → ℝ) (p c : ℝ) :=
  ∀ i, ∀ f g : ℝ → ℝ, Slope (E i) f → Slope (E i) g →
    Slope (c^2) (cycle (reflect p (T i)) f g)

theorem amplitude (he : ∀ i, 0 ≤ E i) (hc : 0 ≤ c) :
    valid T E p c ↔ ∀ i, |reflect p (T i)| + E i ≤ c := by
  unfold valid
  apply forall_congr'
  intro i
  rw [one_mode _ (he i), sq_le_sq₀ (add_nonneg (abs_nonneg _) (he i)) hc]

theorem interval (ht : 0 < t) (hp : 0 < p) (hd : 0 ≤ d) (hu : d < 1) :
    |reflect p t| ≤ d ↔ low t d ≤ p ∧ p ≤ high t d := by
  rw [reflect, abs_div, abs_of_pos (add_pos hp ht), div_le_iff₀ (add_pos hp ht),
      abs_le, low, high, div_le_iff₀ (by linarith : 0 < 1+d), le_div_iff₀ (by linarith : 0 < 1-d)]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

theorem valid_iff (ht : ∀ i, 0 < T i) (he : ∀ i, 0 ≤ E i) (hp : 0 < p)
    (hc : 0 ≤ c) (hu : c < 1) :
    valid T E p c ↔ (∀ i, E i ≤ c) ∧
      ∀ i, low (T i) (c-E i) ≤ p ∧ p ≤ high (T i) (c-E i) := by
  rw [amplitude he hc]
  have hd (i : ι) : c-E i < 1 := by linarith [he i]
  constructor
  · intro h
    have hE (i : ι) : E i ≤ c := by linarith [h i, abs_nonneg (reflect p (T i))]
    exact ⟨hE, fun i => (interval (ht i) hp (sub_nonneg.mpr (hE i)) (hd i)).mp
      (le_sub_iff_add_le.mpr (h i))⟩
  · rintro ⟨hE,h⟩ i
    exact le_sub_iff_add_le.mp ((interval (ht i) hp (sub_nonneg.mpr (hE i)) (hd i)).mpr (h i))

theorem shared [Nonempty ι] (ht : ∀ i, 0 < T i) (he : ∀ i, 0 ≤ E i)
    (hc : 0 ≤ c) (hu : c < 1) :
    (∃ p : ℝ, 0 < p ∧ valid T E p c) ↔
      (∀ i, E i ≤ c) ∧ ∀ i j, low (T i) (c-E i) ≤ high (T j) (c-E j) := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨he', hi⟩ := (valid_iff ht he hp hc hu).mp h
    exact ⟨he', fun i j => (hi i).1.trans (hi j).2⟩
  · rintro ⟨he', h⟩
    obtain ⟨j⟩ := ‹Nonempty ι›
    let S := Set.range (fun i => low (T i) (c-E i))
    have bd (l : ι) : ∀ x ∈ S, x ≤ high (T l) (c-E l) := by
      rintro _ ⟨i,rfl⟩
      exact h i l
    have b : BddAbove S := ⟨_, bd j⟩
    have hi (i : ι) : low (T i) (c-E i) ≤ sSup S := le_csSup b ⟨i,rfl⟩
    have hj : 0 < low (T j) (c-E j) :=
      div_pos (mul_pos (by linarith [he j]) (ht j)) (by linarith [he' j])
    have hp := hj.trans_le (hi j)
    exact ⟨sSup S, hp, (valid_iff ht he hp hc hu).mpr
      ⟨he', fun i => ⟨hi i, csSup_le ⟨_, j, rfl⟩ (bd i)⟩⟩⟩

def imp : Bool → ℝ := fun b => if b then 16 else 1
def budget : Bool → ℝ := fun b => if b then 0 else 4/9

theorem budget_pos (i : Bool) : 0 ≤ budget i := by
  cases i <;> norm_num [budget]

theorem attainable : valid imp budget 2 (7/9) := by
  rw [amplitude budget_pos (by norm_num)]
  intro i
  cases i <;> norm_num [imp, budget, reflect, abs_of_neg]

theorem least (hp : 0 < p) (hc : 0 ≤ c) (h : valid imp budget p c) : 7/9 ≤ c := by
  have H := (amplitude budget_pos hc).mp h
  rcases le_total p 2 with hp' | hp'
  · have h1 := H true
    simp only [imp, budget, ite_true, add_zero] at h1
    have h2 := DDM.Modes.monotone (t:=16) (by norm_num) hp hp'
    have h3 : reflect 2 16 = -(7/9) := by norm_num [reflect]
    linarith [(abs_le.mp h1).1]
  · have h1 := H false
    simp only [imp, budget, Bool.false_eq_true, ite_false] at h1
    have h2 := DDM.Modes.monotone (t:=1) (by norm_num) (by norm_num : (0:ℝ) < 2) hp'
    have h3 : reflect 2 1 = 1/3 := by norm_num [reflect]
    linarith [le_abs_self (reflect p 1)]

theorem exact_design_unsafe :
    best 1 16 = 4 ∧ |reflect 4 (imp false)| + budget false = 47/45 ∧
      ¬valid imp budget 4 1 := by
  have h1 : |reflect 4 (imp false)| + budget false = 47/45 := by
    norm_num [reflect, imp, budget]
  refine ⟨by norm_num [best, Real.sqrt_eq_iff_eq_sq], h1, fun h => ?_⟩
  have hv := (amplitude budget_pos (by norm_num : (0:ℝ) ≤ 1)).mp h false
  linarith

theorem unique (hp : 0 < p) (h : valid imp budget p (7/9)) : p = 2 := by
  have ht (i : Bool) : 0 < imp i := by cases i <;> norm_num [imp]
  have hv := ((valid_iff ht budget_pos hp (by norm_num) (by norm_num)).mp h).2
  have lo := (hv true).1
  have hi := (hv false).2
  norm_num [low, high, imp, budget] at lo hi
  exact le_antisymm hi lo

def bad (x : ℝ) := (-(4/9))*x

theorem expansion :
    Slope (budget false) bad ∧
    (∀ x, cycle (reflect 4 (imp false)) bad bad x = (47/45)^2*x) ∧
    1 < cycle (reflect 4 (imp false)) bad bad 1 := by
  have h : ∀ x, cycle (reflect 4 (imp false)) bad bad x = (47/45)^2*x := by
    intro x
    simp only [cycle, Function.comp_apply, mix, reflect, imp, bad, Bool.false_eq_true, ite_false]
    ring
  refine ⟨?_, h, by rw [h]; norm_num⟩
  have a : budget false = |(-(4/9) : ℝ)| := by norm_num [budget]
  rw [a]
  exact DDM.Robust.linear_slope (-(4/9))

end ModeBudget

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `ModeBudget)
  unless names.contains `ModeBudget.shared && names.contains `ModeBudget.exact_design_unsafe do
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
    IO.println ("WEIGHTS " ++ record.compress)

#print axioms ModeBudget.shared
#print axioms ModeBudget.exact_design_unsafe
