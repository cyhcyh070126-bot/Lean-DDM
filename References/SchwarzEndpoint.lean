import Lean
import HSchwarz

/- Test the endpoint of the componentwise residual allowance. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SchwarzEndpoint
open Matrix WeightedRows SchwarzPatch WeightedSweep SchwarzRate Filter Topology
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : Matrix ι ι ℝ} {w : ι → ℝ} {μ : ℝ}

theorem stationary (hd : dominant A w μ) (hl : μ < 1)
    (rowSum : ∀ i, (A *ᵥ w) i = (1-μ) * |A i i| * w i)
    (s : κ → Finset ι) :
    ∃ solve, acceptable A w s (1-μ) solve ∧ ∀ j, solve j w = w := by
  let rhs := fun j (x : ι → ℝ) i => if i ∈ s j then (1-μ)* |A i i| * x i else x i
  have ex (j : κ) (z : ι → ℝ) := (unique hd hl (s j)).2 (rhs j z)
  let f := fun j x => (ex j x).choose
  have hf (j : κ) (z : ι → ℝ) (i : ι) :
      (if i ∈ s j then (A *ᵥ f j z) i else f j z i) = rhs j z i := by
    rw [← rows]
    exact congrFun (ex j z).choose_spec i
  refine ⟨f, ?_, ?_⟩
  · intro R _ j x hx
    constructor
    · intro i hi
      simpa [hi, rhs] using hf j x i
    · intro i hi
      have hz : (A *ᵥ f j x) i = (1-μ)* |A i i| * x i := by simpa [hi, rhs] using hf j x i
      have hn := mul_nonneg (sub_nonneg.mpr hl.le) (abs_nonneg (A i i))
      rw [hz, abs_mul, abs_of_nonneg hn]
      exact (mul_le_mul_of_nonneg_left (hx i) hn).trans (le_of_eq (by ring))
  · intro j
    apply (unique hd hl (s j)).1
    funext i
    rw [mulVecLin_apply, mulVecLin_apply, rows, rows, hf, rowSum]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem fixed {solve : κ → (ι → ℝ) → ι → ℝ} (hs : ∀ j, solve j w = w)
    (parts : ι → Finset κ) (θ : ℝ) (order : List κ) :
    parallelStep solve parts θ w = w ∧ successive solve order w = w := by
  constructor
  · funext i
    simp only [parallelStep, blend, hs, Finset.sum_const, nsmul_eq_mul]
    ring
  · unfold successive
    induction order with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons, hs, ih]

omit [Fintype ι] [DecidableEq ι] in
theorem stall {f : (ι → ℝ) → ι → ℝ} (hw : ∀ i, 0 < w i) (hf : f w = w) :
    ¬ Tendsto (fun n => f^[n] w) atTop (𝓝 0) := by
  intro h
  have he (n : ℕ) : f^[n] w = w := Function.iterate_fixed hf n
  simp only [he] at h
  have hz : w = 0 := tendsto_nhds_unique tendsto_const_nhds h
  let i : ι := Classical.arbitrary _
  exact (hw i).ne' (congrFun hz i)

theorem obstruction (hd : dominant A w μ) (hl : μ < 1)
    (rowSum : ∀ i, (A *ᵥ w) i = (1-μ)* |A i i| * w i) (s : κ → Finset ι) :
    ∃ solve, acceptable A w s (1-μ) solve ∧
      (∀ parts θ, ¬ Tendsto (fun n => (parallelStep solve parts θ)^[n] w) atTop (𝓝 0)) ∧
      (∀ order, ¬ Tendsto (fun n => (successive solve order)^[n] w) atTop (𝓝 0)) := by
  obtain ⟨solve, ha, hs⟩ := stationary hd hl rowSum s
  exact ⟨solve, ha, fun p θ => stall (fun i => (hd i).1) (fixed hs p θ []).1,
    fun l => stall (fun i => (hd i).1) (fixed hs (fun _ => ∅) 0 l).2⟩

def pair (μ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j => if i = j then 1 else -μ

theorem sharp (hm : 0 ≤ μ) (hl : μ < 1) (s : κ → Finset Bool) :
    dominant (pair μ) 1 μ ∧ ∃ solve, acceptable (pair μ) 1 s (1-μ) solve ∧
      (∀ parts θ, ¬ Tendsto (fun n => (parallelStep solve parts θ)^[n] 1) atTop (𝓝 0)) ∧
      (∀ order, ¬ Tendsto (fun n => (successive solve order)^[n] 1) atTop (𝓝 0)) := by
  have hd : dominant (pair μ) 1 μ := by
    intro i
    have h : off (pair μ) 1 i + |pair μ i i| * 1 = 1+μ := by
      unfold off
      have he := Finset.sum_erase_add Finset.univ
        (fun j => |pair μ i j| * (1 : Bool → ℝ) j) (Finset.mem_univ i)
      simp only [Pi.one_apply] at he ⊢
      rw [he]
      cases i <;> simp [pair, abs_of_nonneg hm, add_comm]
    simp [pair] at h
    simp only [Pi.one_apply, pair, of_apply, ↓reduceIte, abs_one]
    refine ⟨zero_lt_one, zero_lt_one, ?_⟩
    change off (pair μ) 1 i ≤ _
    simp only [pair] at *
    linarith
  refine ⟨hd, obstruction hd hl ?_ s⟩
  intro i
  cases i <;> simp [mulVec, dotProduct, pair] <;> ring

end SchwarzEndpoint

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `SchwarzEndpoint)
  unless names.contains `SchwarzEndpoint.sharp && names.contains `SchwarzEndpoint.obstruction do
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
    IO.println ("BORDER " ++ record.compress)

#print axioms SchwarzEndpoint.sharp
#print axioms SchwarzEndpoint.obstruction
