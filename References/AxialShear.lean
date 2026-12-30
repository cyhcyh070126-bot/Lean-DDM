import Antiplane
import Elasticity

/- Isothermal small-strain isotropic elasticity under an axial kinematic constraint. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace AxialShear
open Matrix Antiplane MeasureTheory Set

abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

def sym (B : Tensor) : Tensor := Matrix.of fun i j => (B i j+B j i)/2

def gradient (x y : ℝ) : Tensor := !![0,0,0;0,0,0;x,y,0]

def law (G l : ℝ) (e : Tensor) : Tensor := (2*G) • e + (l*e.trace) • (1:Tensor)

def work (S e : Tensor) : ℝ := ∑ i, ∑ j, S i j * e i j

def shear (E ν : ℝ) := E/(2*(1+ν))

theorem modulus {E ν : ℝ} (hE : 0 < E) (hp : -1 < ν) (hq : ν < 1/2) :
    0 < shear E ν ∧ 2*shear E ν = E/(1+ν) ∧
    2*shear E ν*ν/(1-2*ν) = E*ν/((1+ν)*(1-2*ν)) := by
  have h₁ : 0 < 1+ν := by linarith
  have h₂ : 0 < 1-2*ν := by linarith
  unfold shear
  refine ⟨by positivity,?_,?_⟩ <;> field_simp

theorem strain (x y : ℝ) :
    sym (gradient x y) = !![0,0,x/2; 0,0,y/2; x/2,y/2,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym,gradient]

theorem isochoric (x y : ℝ) : (sym (gradient x y)).trace = 0 := by
  rw [strain]
  simp [Matrix.trace,Fin.sum_univ_succ]

theorem stress (G l x y : ℝ) :
    law G l (sym (gradient x y)) = !![0,0,G*x;0,0,G*y;G*x,G*y,0] := by
  rw [law,isochoric,strain]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem traction (G l x y n m : ℝ) :
    law G l (sym (gradient x y)) *ᵥ ![n,m,0] = ![0,0,G*x*n+G*y*m] := by
  rw [stress]
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_succ]

theorem contraction (G l x y s t : ℝ) :
    work (law G l (sym (gradient x y))) (sym (gradient s t)) = G*(s*x+t*y) := by
  rw [stress,strain]
  simp [work, Fin.sum_univ_succ]
  ring

def jacobian (w : Point → ℝ) (p : Point) :=
  gradient (fderiv ℝ w p (1,0)) (fderiv ℝ w p (0,1))

def field (G l w : Point → ℝ) (p : Point) := law (G p) (l p) (sym (jacobian w p))

theorem equilibrium {a b : Point} {f v w G : Point → ℝ} {dv dw dX dY : Point → Grad}
    (l : Point → ℝ) (hab : a ≤ b) (hv : regular (Icc a b) v dv)
    (hw : regular (Icc a b) w dw)
    (hx : regular (Icc a b) (fun p => field G l w p 0 2) dX)
    (hy : regular (Icc a b) (fun p => field G l w p 1 2) dY)
    (he : ∀ p ∈ Icc a b, -(dX p (1,0)+dY p (0,1)) = f p) :
    (∫ p in Icc a b, work (field G l w p) (sym (jacobian v p))) =
      (∫ p in Icc a b, v p*f p) +
      shearWork a b v (fun p => field G l w p 0 2) (fun p => field G l w p 1 2) := by
  have hm : ∀ p ∈ Icc a b, field G l w p 0 2 = G p*dw p (1,0) ∧
      field G l w p 1 2 = G p*dw p (0,1) := by
    intro p hp
    simp [field,jacobian,stress,(hw.1 p hp).fderiv]
  rw [← weak_form hab hv hw hx hy he hm]
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  simp only [field,jacobian,contraction,(hv.1 p hp).fderiv]

end AxialShear

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `AxialShear)
  unless names.contains `AxialShear.equilibrium && names.contains `AxialShear.stress do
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
    IO.println ("MECHAXIALSHEAR " ++ record.compress)

#print axioms AxialShear.modulus
#print axioms AxialShear.strain
#print axioms AxialShear.isochoric
#print axioms AxialShear.stress
#print axioms AxialShear.traction
#print axioms AxialShear.contraction
#print axioms AxialShear.equilibrium
