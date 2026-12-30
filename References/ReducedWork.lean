import Elasticity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/- Hold the interior nodes fixed or re-equilibrate them during a trace variation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace ReducedWork
open Matrix DDM DDM.Schur DDM.MatrixEnergy Elasticity

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

def minimumValue (A : Matrix I I ℝ) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (f : I → ℝ) (g v : J → ℝ) :=
  potential A B D f (recover A B f v) g v

theorem shift (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (f : I → ℝ) (v w : J → ℝ) (t : ℝ) :
    recover A B f v - recover A B f (v+t • w) = t • (A⁻¹ *ᵥ (B *ᵥ w)) := by
  rw [recover,recover,mulVec_add,mulVec_smul,← mulVec_sub,sub_sub_sub_cancel_left,
    add_sub_cancel_left,mulVec_smul]

theorem loss (hk : (fromBlocks A B Bᴴ D).PosDef) (w : J → ℝ) :
    Q D w - Q (S A B D) w = Q A (A⁻¹ *ᵥ (B *ᵥ w)) := by
  have hv : A *ᵥ (A⁻¹ *ᵥ (B *ᵥ w)) = B *ᵥ w := by
    rw [mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp (interior_unit hk)),one_mulVec]
  rw [Q,Q,Q,hv,S,sub_mulVec,dotProduct_sub,sub_sub_cancel,
    ← mulVec_mulVec, ← mulVec_mulVec,transpose_work,dotProduct_comm]

theorem relaxes (hk : (fromBlocks A B Bᴴ D).PosDef) (w : J → ℝ) :
    Q (S A B D) w ≤ Q D w ∧ (Q (S A B D) w = Q D w ↔ B *ᵥ w = 0) := by
  rw [← sub_nonneg,eq_comm,← sub_eq_zero,loss hk]
  refine ⟨nonneg (interior_pos hk).posSemidef _, ?_⟩
  constructor
  · intro e
    by_contra h
    have hv : A⁻¹ *ᵥ (B *ᵥ w) ≠ 0 := by
      intro hn
      apply h
      have he := congrArg (fun x => A *ᵥ x) hn
      rw [mulVec_mulVec,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp (interior_unit hk)),
          one_mulVec,mulVec_zero] at he
      exact he
    exact (SharpDN.positive (interior_pos hk) hv).ne' e
  · intro h
    simp [h,Q]

theorem increment (hk : (fromBlocks A B Bᴴ D).PosDef)
    (f : I → ℝ) (g v w : J → ℝ) (t : ℝ) :
    minimumValue A B D f g (v+t • w) - minimumValue A B D f g v =
      t*(w ⬝ᵥ Interface.reaction (S A B D) (rhs A B f g) v) +
        t^2*Q (S A B D) w/2 := by
  have a := loaded_gap hk f (recover A B f v) g (v+t • w)
  rw [shift,SharpDN.scale,← loss hk] at a
  unfold minimumValue
  linarith only [a, trace_variation hk f g v w t]

theorem derivative (hk : (fromBlocks A B Bᴴ D).PosDef)
    (f : I → ℝ) (g v w : J → ℝ) :
    HasDerivAt (fun t : ℝ => minimumValue A B D f g (v+t • w))
      (w ⬝ᵥ Interface.reaction (S A B D) (rhs A B f g) v) 0 := by
  let b := w ⬝ᵥ Interface.reaction (S A B D) (rhs A B f g) v
  let c := Q (S A B D) w / 2
  have heq : (fun t : ℝ => minimumValue A B D f g (v+t • w)) =
      fun t => (t*b + t^2*c) + minimumValue A B D f g v := by
    funext t
    rw [sub_eq_iff_eq_add.mp (increment hk f g v w t)]
    unfold b c
    ring
  rw [heq]
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const b).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const c))
  norm_num at h
  exact h.add_const (minimumValue A B D f g v)

end ReducedWork

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `ReducedWork)
  unless names.contains `ReducedWork.increment && names.contains `ReducedWork.derivative do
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
    IO.println ("MECHREDUCEDWORK " ++ record.compress)

#print axioms ReducedWork.shift
#print axioms ReducedWork.loss
#print axioms ReducedWork.relaxes
#print axioms ReducedWork.increment
#print axioms ReducedWork.derivative
