import Elasticity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/- Resultants from exact virtual work on affine edges and triangles. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace ConsistentLoad
open Matrix MeasureTheory

theorem quadratic (a b c L : ℝ) :
    (∫ x in (0:ℝ)..L, a + b*x + c*x^2) = a*L + (b/2)*L^2 + (c/3)*L^3 := by
  let F := fun x : ℝ => a*x+(b/2)*x^2+(c/3)*x^3
  have hf (x : ℝ) : HasDerivAt F (a+b*x+c*x^2) x := by
    have h := (((hasDerivAt_id' x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul (b/2))).add
      ((hasDerivAt_pow 3 x).const_mul (c/3))
    convert h using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hf x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]

def line (v w x : ℝ) := v + (w-v)*x

def force (l t u : ℝ) := l*(2*t+u)/6

theorem edge (l t u v w : ℝ) :
    (∫ x in (0:ℝ)..1, l * line t u x * line v w x) = v*force l t u+w*force l u t := by
  have h : (fun x => l * line t u x * line v w x) =
      fun x => l*t*v + (l*t*(w-v) + l*(u-t)*v)*x + (l*(u-t)*(w-v))*x^2 := by
    funext x
    unfold line
    ring
  rw [h,quadratic,force,force]
  ring

theorem constant_edge (l t v w : ℝ) :
    (∫ x in (0:ℝ)..1, l*t*line v w x) = l*t/2*(v+w) := by
  have h := edge l t t v w
  simp only [line,sub_self,zero_mul,add_zero,force] at h
  unfold line
  rw [h]
  ring

def shape (u v w x y : ℝ) := u+(v-u)*x+(w-u)*y

theorem body (A b u v w : ℝ) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), (2*A*b)*shape u v w x y) =
    A*b/3*(u+v+w) := by
  have inner (x : ℝ) :
      (∫ y in (0:ℝ)..(1-x), (2*A*b)*shape u v w x y) =
        A*b*(u+w) + (2*A*b*(v-u-w))*x + (A*b*(u-2*v+w))*x^2 := by
    have h : (fun y => (2*A*b)*shape u v w x y) =
        fun y => 2*A*b*(u+(v-u)*x) + 2*A*b*(w-u)*y + 0*y^2 := by
      funext y
      unfold shape
      ring
    rw [h,quadratic]
    ring
  simp_rw [inner]
  rw [quadratic]
  ring

theorem density_iff {I J : Type*} [Fintype I] [Fintype J] (P : Matrix I J ℝ)
    (M : Matrix I I ℝ) (N : Matrix J J ℝ) (u : I → ℝ) (v : J → ℝ) :
    (∀ w, w ⬝ᵥ (N *ᵥ v) = (P *ᵥ w) ⬝ᵥ (M *ᵥ u)) ↔
    N *ᵥ v = Pᴴ *ᵥ (M *ᵥ u) := Elasticity.transfer_iff _ _ _

end ConsistentLoad

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `ConsistentLoad)
  unless names.contains `ConsistentLoad.edge && names.contains `ConsistentLoad.body do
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
    IO.println ("MECHCONSISTENTLOAD " ++ record.compress)

#print axioms ConsistentLoad.quadratic
#print axioms ConsistentLoad.edge
#print axioms ConsistentLoad.constant_edge
#print axioms ConsistentLoad.body
#print axioms ConsistentLoad.density_iff
