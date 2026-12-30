import Elasticity
import Mathlib.Tactic.FinCases

/- Linear antiplane triangle, constant gradient and element reactions per unit thickness. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Triangle
open Matrix Elasticity

abbrev Nodal := Fin 3 → ℝ

def gradient (a h : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![-a⁻¹,a⁻¹,0],![-h⁻¹,0,h⁻¹]]

def affine (a h : ℝ) (u : Nodal) (x y : ℝ) :=
  u 0+(u 1-u 0)/a*x+(u 2-u 0)/h*y

def metric (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun _ => c)

def element (a h c : ℝ) := stiffness (gradient a h) (metric c)

variable {a h c : ℝ} {u : Nodal}

theorem interpolate (ha : a ≠ 0) (hh : h ≠ 0) (u : Nodal) :
    affine a h u 0 0 = u 0 ∧ affine a h u a 0 = u 1 ∧ affine a h u 0 h = u 2 := by
  simp [affine,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hh]

theorem reproduce (ha : a ≠ 0) (hh : h ≠ 0) (r s t x y : ℝ) :
    affine a h ![r,r+s*a,r+t*h] x y = r+s*x+t*y := by
  simp [affine,mul_div_cancel_right₀ _ ha,mul_div_cancel_right₀ _ hh]

theorem components (a h : ℝ) (u : Nodal) :
    gradient a h *ᵥ u = ![(u 1-u 0)/a,(u 2-u 0)/h] := by
  funext i
  fin_cases i <;> simp [gradient,mulVec,dotProduct,Fin.sum_univ_three,div_eq_mul_inv] <;> ring

theorem element_work (a h c : ℝ) (u v : Nodal) :
    v ⬝ᵥ (element a h c *ᵥ u) =
      c/a^2*(v 1-v 0)*(u 1-u 0) + c/h^2*(v 2-v 0)*(u 2-u 0) := by
  rw [element,internal_work,components,components]
  simp [metric,mulVec,dotProduct,Fin.sum_univ_two,div_eq_mul_inv]
  ring

theorem internal_force (a h c : ℝ) (u : Nodal) :
    let r := c/a^2*(u 1-u 0)
    let s := c/h^2*(u 2-u 0)
    element a h c *ᵥ u = ![-r-s,r,s] := by
  dsimp only
  funext i
  have hw := element_work a h c u (Pi.single i 1)
  rw [single_dotProduct,one_mul] at hw
  rw [hw]
  fin_cases i <;> norm_num [Pi.single_apply] ; ring

theorem rigid (ha : a ≠ 0) (hh : h ≠ 0) (hc : 0 < c) :
    element a h c *ᵥ u = 0 ↔ (∀ i, u i = u 0) := by
  rw [internal_force]
  constructor
  · intro he
    have h1 : c/a^2*(u 1-u 0) = 0 := congrFun he 1
    have h2 : c/h^2*(u 2-u 0) = 0 := congrFun he 2
    have e1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
      (div_ne_zero hc.ne' (pow_ne_zero _ ha)))
    have e2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (div_ne_zero hc.ne' (pow_ne_zero _ hh)))
    intro i
    fin_cases i <;> simp [e1,e2]
  · intro hu
    funext i
    fin_cases i <;> simp [hu 1,hu 2]

theorem floating (a h c : ℝ) : ¬(element a h c).PosDef := by
  intro hf
  let one : Nodal := fun _ => 1
  have hz : element a h c *ᵥ one = 0 := by
    rw [internal_force]
    funext i
    fin_cases i <;> simp [one]
  have he := hf.mulVec_injective (hz.trans (mulVec_zero _).symm)
  exact one_ne_zero (show (1:ℝ) = 0 from congrFun he 0)

end Triangle

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `Triangle)
  unless names.contains `Triangle.internal_force && names.contains `Triangle.floating do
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
    IO.println ("MECHTRIANGLE " ++ record.compress)

#print axioms Triangle.interpolate
#print axioms Triangle.reproduce
#print axioms Triangle.components
#print axioms Triangle.element_work
#print axioms Triangle.internal_force
#print axioms Triangle.rigid
#print axioms Triangle.floating
