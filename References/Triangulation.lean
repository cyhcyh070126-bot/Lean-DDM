import Triangle
import LegMesh

/- Matching nodal assembly on right triangles. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Triangulation
open Matrix Elasticity LegMesh

variable {V T : Type*} [DecidableEq V]
abbrev Cells (V T : Type*) := T → Fin 3 → Option V

def origin (t : Cells V T) (i : T × Fin 2) : Option V := t i.1 0
def tip (t : Cells V T) (i : T × Fin 2) : Option V := t i.1 i.2.succ
def step (a h : T → ℝ) (i : T × Fin 2) := ![a i.1,h i.1] i.2
def grad (t : Cells V T) (a h : T → ℝ) := rows (origin t) (tip t) (step a h)
def material (c : T → ℝ) : Matrix (T × Fin 2) (T × Fin 2) ℝ :=
  open scoped Classical in diagonal (fun i => c i.1)

def nodal (t : Cells V T) (u : V → ℝ) (i : T) (j : Fin 3) := extend u (t i j)

variable [Fintype T] [Fintype V]

theorem assembly (t : Cells V T) (a h c : T → ℝ) (u v : V → ℝ) :
    v ⬝ᵥ (stiffness (grad t a h) (material c) *ᵥ u) =
      ∑ i, nodal t v i ⬝ᵥ (Triangle.element (a i) (h i) (c i) *ᵥ nodal t u i) := by
  classical
  simp_rw [Triangle.element_work]
  rw [internal_work]
  unfold material
  simp only [mulVec_diagonal,grad,dotProduct,Fintype.sum_prod_type,difference]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_two,nodal,origin,tip,step,div_eq_mul_inv]
  ring

omit [Fintype T] in
theorem metric_pos {c : T → ℝ} (hc : ∀ i, 0 < c i) : (material c).PosDef :=
  open scoped Classical in PosDef.diagonal (fun i => hc i.1)

theorem grounded (t : Cells V T) {a h c : T → ℝ} (ha : ∀ i, a i ≠ 0)
    (hh : ∀ i, h i ≠ 0) (hc : ∀ i, 0 < c i) :
    (stiffness (grad t a h) (material c)).PosDef ↔ anchored (origin t) (tip t) := by
  have hl : ∀ i, step a h i ≠ 0 := by
    rintro ⟨i,j⟩
    fin_cases j
    · exact ha i
    · exact hh i
  rw [stiffness_pos_iff _ (metric_pos hc),← kernel_iff]
  simp_rw [grad,free_iff hl]

omit [Fintype T] in
theorem area_pos {a h G : T → ℝ} (ha : ∀ i, a i ≠ 0)
    (hh : ∀ i, h i ≠ 0) (hg : ∀ i, 0 < G i) (i : T) :
    0 < G i * |a i*h i|/2 :=
  half_pos (mul_pos (hg i) (abs_pos.mpr (mul_ne_zero (ha i) (hh i))))

end Triangulation

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `Triangulation)
  unless names.contains `Triangulation.grounded && names.contains `Triangulation.assembly do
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
    IO.println ("MECHTRIANGULATION " ++ record.compress)

#print axioms Triangulation.assembly
#print axioms Triangulation.metric_pos
#print axioms Triangulation.grounded
#print axioms Triangulation.area_pos
