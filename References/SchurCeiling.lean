import Lean
import Scaling

/- A consequence of DDM.Scaling.optimal for the same four-piece family.
See SchurAudit.md for the derivation and the precise scope. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open DDM.Scaling

namespace SchurCeiling

def cap : ℝ := 4 - Real.sqrt (40/3)
def slope (s : ℝ) := 1 + matchR s
def shift (k s : ℝ) := 3*k + 4*slope s/3
def remainder (s : ℝ) := 2*(slope s)^2/9
def margin (s : ℝ) := 2*(1-matchR s) - s - 4*slope s/3

theorem gap_formula (k s : ℝ) :
    gap k s = Real.sqrt ((shift k s)^2 + remainder s) - (shift k s + margin s) := by
  unfold gap cutoff shift remainder margin slope
  rw [show k^2 + 2*(1 + matchR s + 2*k)^2 =
    (3*k + 4*(1 + matchR s)/3)^2 + 2*(1 + matchR s)^2/9 by ring]
  ring

theorem signs {s : ℝ} (hs : 0 < s) (hu : s ≤ 2) :
    0 < slope s ∧ 0 < remainder s := by
  have h : 0 < slope s := by
    unfold slope matchR
    have h4 : 0 < 4-s := by linarith
    positivity
  exact ⟨h, by unfold remainder; positivity⟩

theorem margin_iff {s : ℝ} (hs : s ≤ 2) : 0 < margin s ↔ s < cap := by
  have h : 0 < 4-s := by linarith
  have eq : 3*(4-s)*margin s = 3*((4-s)^2 - 40/3) := by
    unfold margin slope matchR
    field_simp
    ring
  have key : 0 < margin s ↔ (40:ℝ)/3 < (4-s)^2 := by
    rw [← mul_pos_iff_of_pos_left (show 0 < 3*(4-s) by positivity), eq]
    constructor <;> intro h1 <;> linarith
  rw [key, cap, lt_sub_comm, Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 40/3) h.le]

theorem necessary {k s : ℝ} (hs : 0 < s) (hu : s ≤ 2) (hg : gap k s ≤ 0) :
    0 < margin s := by
  have hd := (signs hs hu).2
  have hl : shift k s < Real.sqrt ((shift k s)^2 + remainder s) := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [gap_formula] at hg
  linarith

theorem construct {s : ℝ} (hs : 0 < s) (hu : s ≤ 2) (hm : 0 < margin s) :
    ∃ k : ℝ, 0 ≤ k ∧ Uniform k s := by
  obtain ⟨hb, hd⟩ := signs hs hu
  let k := remainder s / (6*margin s)
  have hk : 0 ≤ k := (div_pos hd (by positivity : 0 < 6*margin s)).le
  have he : k*(6*margin s) = remainder s := div_mul_cancel₀ _ (by positivity)
  refine ⟨k, hk, (uniform_iff hk hs hu).mpr ?_⟩
  rw [gap_formula, sub_nonpos]
  apply Real.sqrt_le_iff.mpr
  unfold shift
  constructor
  · positivity
  · nlinarith [mul_pos hb hm, sq_nonneg (margin s)]

theorem feasible_iff {s : ℝ} (hs : 0 < s) :
    (∃ k : ℝ, 0 ≤ k ∧ Uniform k s) ↔ s < cap := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨t, ⟨ht, he⟩, _⟩ := unique_root hk
    have hu := ((optimal hk ht he hs).mp h).trans ht.2.le
    exact (margin_iff hu).mp (necessary hs hu ((uniform_iff hk hs hu).mp h))
  · intro h
    have hc : cap < 2 := by
      have h1 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 40/3)
      have h2 := Real.sqrt_nonneg ((40:ℝ)/3)
      unfold cap
      nlinarith
    have hu := (h.trans hc).le
    exact construct hs hu ((margin_iff hu).mpr h)

theorem better {k l s : ℝ} (hk : 0 ≤ k) (hkl : k < l)
    (hs : s ∈ Set.Ioo (0:ℝ) 2) (he : gap k s = 0) : gap l s < 0 := by
  have hm := necessary hs.1 hs.2.le he.le
  have hb := (signs hs.1 hs.2.le).1
  have hd := (signs hs.1 hs.2.le).2
  have hl := hk.trans hkl.le
  have ha : shift k s < shift l s := by unfold shift; linarith
  have hp : 0 < shift l s := by unfold shift; positivity
  have eq := Real.sq_sqrt (show 0 ≤ (shift k s)^2 + remainder s by positivity)
  rw [gap_formula, sub_eq_zero] at he
  rw [he] at eq
  rw [gap_formula, sub_neg, Real.sqrt_lt (by positivity : 0 ≤ (shift l s)^2 + remainder s)
    (by positivity : 0 ≤ shift l s + margin s)]
  nlinarith [mul_lt_mul_of_pos_right ha hm]

theorem optimal_strict {k l s t : ℝ} (hk : 0 ≤ k) (hkl : k < l)
    (hs : s ∈ Set.Ioo (0:ℝ) 2) (he : gap k s = 0)
    (ht : t ∈ Set.Ioo (0:ℝ) 2) (hf : gap l t = 0) : s < t := by
  have hneg := better hk hkl hs he
  by_contra! h
  have hg := (gap_mono (hk.trans hkl.le)).monotoneOn
    (Set.Ioo_subset_Icc_self ht) (Set.Ioo_subset_Icc_self hs) h
  linarith

end SchurCeiling

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `SchurCeiling)
  unless names.contains `SchurCeiling.feasible_iff && names.contains `SchurCeiling.optimal_strict do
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
    IO.println ("SCHUR " ++ record.compress)

#print axioms SchurCeiling.feasible_iff
#print axioms SchurCeiling.optimal_strict
