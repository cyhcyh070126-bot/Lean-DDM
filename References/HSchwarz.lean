import Lean
import SchwarzRate

/- Exact Schwarz for a real H-matrix, using the equation on the error. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace HSchwarz
open Matrix WeightedRows SchwarzPatch WeightedSweep SchwarzRate Filter Topology
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B : Matrix ι ι ℝ} {w : ι → ℝ} {μ θ : ℝ}

theorem global_system (hd : dominant A w μ) (hlt : μ < 1) :
    Function.Bijective A.mulVecLin := by
  have he : system A Finset.univ = A := by ext; simp [system]
  simpa only [he] using unique hd hlt Finset.univ

omit [Nonempty ι] [DecidableEq ι] in
theorem translation {s : Finset ι} {u z t b : ι → ℝ} (hu : A *ᵥ u = b) :
    localTest A w s 0 0 (z-u) (t-u) ↔
      (∀ i, i ∉ s → t i = z i) ∧ ∀ i ∈ s, (A *ᵥ t) i = b i := by
  simp [localTest, mulVec_sub, hu, sub_eq_zero]

omit [Nonempty ι] in
theorem update {s : Finset ι} {x y : ι → ℝ} :
    localTest A w s 0 0 x y ↔
    (system A s).mulVecLin y = fun i => if i ∈ s then 0 else x i := by
  rw [funext_iff]
  simp only [mulVecLin_apply, rows]
  constructor
  · intro ht i
    by_cases hi : i ∈ s
    · simpa [hi] using ht.2 i hi
    · simpa [hi] using ht.1 i hi
  · intro h
    constructor
    · intro i hi
      simpa [hi] using h i
    · intro i hi
      simpa [hi] using h i

theorem full (h : comparison A * B = 1) (hb : ∀ i j, 0 ≤ B i j)
    (s : κ → Finset ι) (parts : ι → Finset κ)
    (active : ∀ i j, j ∈ parts i ↔ i ∈ s j)
    (cover : ∀ i, (parts i).Nonempty)
    (hθ : 0 < θ) (damp : ∀ i, θ * (parts i).card ≤ 1)
    (order : List κ) (allSites : ∀ i, ∃ j ∈ order, i ∈ s j) :
    Function.Bijective A.mulVecLin ∧
    ∃ solve : κ → (ι → ℝ) → ι → ℝ,
      (∀ j z, (system A (s j)).mulVecLin (solve j z) =
        fun i => if i ∈ s j then 0 else z i) ∧
      (∀ j, Function.Bijective (system A (s j)).mulVecLin) ∧
      (∀ x, Tendsto (fun n => (parallelStep solve parts θ)^[n] x) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun n => (successive solve order)^[n] x) atTop (𝓝 0)) := by
  obtain ⟨w, μ, hm, hlt, hd⟩ := scaling h hb
  have hex (j : κ) (x : ι → ℝ) := exact_patch hd hlt (s j) x 0
  let solve := fun j x => (hex j x).choose
  have htest (j : κ) (z : ι → ℝ) : localTest A w (s j) 0 0 z (solve j z) :=
    (hex j z).choose_spec
  have ht : acceptable A w s 0 solve := by
    intro R _ j z _
    simpa [localTest] using htest j z
  have hθ1 : θ ≤ 1 := by
    let i : ι := Classical.arbitrary _
    have hp : 1 ≤ ((parts i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (cover i)
    exact (le_mul_of_one_le_right hθ.le hp).trans (damp i)
  have hl : μ + 0 < 1 := by simpa using hlt
  exact ⟨global_system hd hlt, solve, fun j z => update.mp (htest j z), fun j => unique hd hlt (s j),
    parallel_limit hd hm le_rfl hl ht hθ hθ1 (fun i j => (active i j).mp) cover damp,
    successive_limit hd hm le_rfl hl ht allSites⟩

end HSchwarz

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `HSchwarz)
  unless names.contains `HSchwarz.full && names.contains `HSchwarz.translation do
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
    IO.println ("PATCHES " ++ record.compress)

#print axioms HSchwarz.full
#print axioms HSchwarz.translation
