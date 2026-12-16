module
public import DDM.SharpDN

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy
namespace DDM.OverlapStencil

abbrev Grid := Fin 3 → ℝ
abbrev Patch := Fin 2 → ℝ

def K : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4,-1,0; -1,4,-1; 0,-1,4]

theorem stiffness : K.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [K,conjTranspose_apply]
  · intro x hx
    have hw : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      fin_cases i <;> simp [h]
    have hp : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rcases hw with h|h|h <;> positivity
    rw [star_trivial]
    simp [K,dotProduct,mulVec,Fin.sum_univ_succ]
    linarith only [hp,sq_nonneg (x 0-x 1),sq_nonneg (x 2-x 1),
      sq_nonneg (x 0),sq_nonneg (x 2)]

def harmonic (t : ℝ) : Patch := ![t/15,4*t/15]

theorem patch_iff (t : ℝ) (u : Patch) :
    (4*u 0-u 1 = 0 ∧ 4*u 1-u 0 = t) ↔ u = harmonic t := by
  constructor
  · rintro ⟨ha,hb⟩
    funext i
    fin_cases i <;> simp [harmonic] <;> linarith
  · rintro rfl
    simp [harmonic]
    constructor <;> ring

theorem local_rows (x : Grid) :
    ((K *ᵥ x) 0 = 0 ∧ (K *ᵥ x) 1 = 0 ↔ ![x 0,x 1] = harmonic (x 2)) ∧
    ((K *ᵥ x) 2 = 0 ∧ (K *ᵥ x) 1 = 0 ↔ ![x 2,x 1] = harmonic (x 0)) := by
  rw [← patch_iff,← patch_iff]
  simp [K,mulVec,dotProduct,Fin.sum_univ_succ]
  constructor <;> constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

/-- Two overlapping restrictions, with the second patch in reflected ordering. -/
def sweep (S : ℝ → Patch) (w : ℝ) (x : Grid) : Grid :=
  ![x 0 + w*((S (x 2)) 0 - x 0),
    x 1 + w*(((S (x 2)) 1-x 1)+((S (x 0)) 1-x 1)),
    x 2 + w*((S (x 0)) 0 - x 2)]

theorem exact_map (x : Grid) :
    sweep harmonic (1/2) x =
    ![x 0/2 + x 2/30,2*(x 0+x 2)/15,x 2/2 + x 0/30] := by
  funext i
  fin_cases i <;> simp [sweep,harmonic] <;> ring

theorem contraction (x y : Grid) :
    ‖sweep harmonic (1/2) x - sweep harmonic (1/2) y‖ ≤ (8/15)*‖x-y‖ := by
  have h (i : Fin 3) := norm_le_pi_norm (x-y) i
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le] at h
  rw [exact_map,exact_map,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i <;> simp [Real.norm_eq_abs,abs_le] <;> constructor <;>
    linarith only [h 0,h 2,norm_nonneg (x-y)]

theorem assembled_error {c : ℝ} (hc : 0 ≤ c) {S : ℝ → Patch}
    (he : ∀ t, ‖S t - harmonic t‖ ≤ c) (x : Grid) :
    ‖sweep S (1/2) x - sweep harmonic (1/2) x‖ ≤ c := by
  have h (t : ℝ) (i : Fin 2) : |S t i - harmonic t i| ≤ c := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (norm_le_pi_norm (S t - harmonic t) i).trans (he t)
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  fin_cases i <;> simp [sweep,Real.norm_eq_abs,abs_le] <;> constructor <;>
    linarith only [hc,abs_le.mp (h (x 0) 0),abs_le.mp (h (x 0) 1),
      abs_le.mp (h (x 2) 0),abs_le.mp (h (x 2) 1)]

theorem exact_zero (n : ℕ) : (sweep harmonic (1/2))^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,exact_map]
    funext i
    fin_cases i <;> simp

end DDM.OverlapStencil
