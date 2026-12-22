import Lean
import WeightedRows

/- A patch solves selected rows and fixes its complement. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SchwarzPatch
open Matrix WeightedRows
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι ℝ} {w x y : ι → ℝ} {μ R ε : ℝ} {s : Finset ι}

def localTest (A : Matrix ι ι ℝ) (w : ι → ℝ) (s : Finset ι)
    (ε R : ℝ) (x y : ι → ℝ) : Prop :=
  (∀ i, i ∉ s → y i = x i) ∧
    ∀ i ∈ s, |(A *ᵥ y) i| ≤ ε * (|A i i| * w i) * R

theorem estimate (hd : dominant A w μ) (ht : localTest A w s ε R x y)
    {M : ℝ} (hm : 0 ≤ M) (hy : inside w y M) {i : ι} (hi : i ∈ s) :
    |y i| ≤ (μ*M+ε*R)*w i := by
  apply le_of_mul_le_mul_left _ (hd i).2.1
  refine (WeightedRows.row hd hm hy i).trans ?_
  exact (add_le_add (ht.2 i hi) le_rfl).trans (le_of_eq (by ring))

theorem shrink [Nonempty ι] (hd : dominant A w μ) (he : 0 ≤ ε) (hlt : μ + ε < 1)
    (hr : 0 ≤ R) (hx : inside w x R) (ht : localTest A w s ε R x y) :
    inside w y R ∧ ∀ i ∈ s, |y i| ≤ ((μ+ε)*R)*w i := by
  obtain ⟨M, hm, hy, i, hi⟩ := WeightedRows.maximum (fun j => (hd j).1) y
  have hmr : M ≤ R := by
    by_contra! h
    have hp := (hd i).1
    by_cases hmem : i ∈ s
    · have ha := estimate hd ht hm hy hmem
      rw [hi] at ha
      have hb := le_of_mul_le_mul_right ha hp
      have hc := mul_le_mul_of_nonneg_left h.le he
      have ht1 := mul_lt_mul_of_pos_right hlt (hr.trans_lt h)
      linarith
    · have ha := hx i
      rw [← ht.1 i hmem, hi] at ha
      exact h.not_ge (le_of_mul_le_mul_right ha hp)
  have hb : inside w y R :=
    fun j => (hy j).trans (mul_le_mul_of_nonneg_right hmr (hd j).1.le)
  exact ⟨hb, fun _ hj => by rw [add_mul]; exact estimate hd ht hr hb hj⟩

def system (A : Matrix ι ι ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i ∈ s then A i j else (1 : Matrix ι ι ℝ) i j

theorem rows (A : Matrix ι ι ℝ) (s : Finset ι) (x : ι → ℝ) (i : ι) :
    (system A s *ᵥ x) i = if i ∈ s then (A *ᵥ x) i else x i := by
  by_cases h : i ∈ s
  · simp only [h, ↓reduceIte]
    change (∑ j, system A s i j * x j) = ∑ j, A i j * x j
    simp [system, h]
  · simp only [h, ↓reduceIte]
    have he : system A s i = (1 : Matrix ι ι ℝ) i := by funext j; simp [system, h]
    change system A s i ⬝ᵥ x = _
    rw [he]
    exact congrFun (one_mulVec x) i

theorem unique [Nonempty ι] (hd : dominant A w μ) (hlt : μ < 1) (s : Finset ι) :
    Function.Bijective (system A s).mulVecLin := by
  suffices h : Function.Injective (system A s).mulVecLin from
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have hz (i : ι) := congrFun hy i
  simp only [mulVecLin_apply, rows, Pi.zero_apply] at hz
  have htt : localTest A w s 0 0 0 y := by
    constructor
    · intro i hi
      simpa [hi] using hz i
    · intro i hi
      have h : (A *ᵥ y) i = 0 := by simpa [hi] using hz i
      simp [h]
  have hu := (shrink hd le_rfl (by simpa using hlt) le_rfl
    (by intro j; simp) htt).1
  funext i
  simpa using hu i

theorem exact_patch [Nonempty ι] (hd : dominant A w μ) (hlt : μ < 1)
    (s : Finset ι) (x : ι → ℝ) (R : ℝ) :
    ∃ y, localTest A w s 0 R x y := by
  obtain ⟨y, hy⟩ := (unique hd hlt s).2 (fun i => if i ∈ s then 0 else x i)
  have hz (i : ι) := congrFun hy i
  simp only [mulVecLin_apply, rows] at hz
  refine ⟨y, fun i hi => by simpa [hi] using hz i, ?_⟩
  intro i hi
  have h : (A *ᵥ y) i = 0 := by simpa [hi] using hz i
  simp [h]

end SchwarzPatch

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `SchwarzPatch)
  unless names.contains `SchwarzPatch.shrink && names.contains `SchwarzPatch.exact_patch do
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
    IO.println ("LOCAL " ++ record.compress)

#print axioms SchwarzPatch.shrink
#print axioms SchwarzPatch.exact_patch
