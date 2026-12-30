import Lean
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Strong equilibrium, stress work and the outward sign on each face of a rectangle. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Antiplane
open MeasureTheory Set

abbrev Point := ℝ × ℝ
abbrev Grad := Point →L[ℝ] ℝ

def regular (D : Set Point) (f : Point → ℝ) (df : Point → Grad) : Prop :=
  (∀ x ∈ D, HasFDerivAt f (df x) x) ∧ ∀ h, ContinuousOn (fun x => df x h) D

def shearWork (a b : Point) (v X Y : Point → ℝ) :=
  (((∫ x in a.1..b.1, v (x,b.2)*Y (x,b.2)) -
    ∫ x in a.1..b.1, v (x,a.2)*Y (x,a.2)) +
    ∫ y in a.2..b.2, v (b.1,y)*X (b.1,y)) -
    ∫ y in a.2..b.2, v (a.1,y)*X (a.1,y)

variable {a b : Point} {f v X Y w G : Point → ℝ} {dv dX dY dw : Point → Grad}

theorem smooth {D : Set Point} {u : Point → ℝ} {du : Point → Grad}
    (hu : regular D u du) : ContinuousOn u D :=
  fun p hp => (hu.1 p hp).continuousAt.continuousWithinAt

theorem stress_work (hab : a ≤ b) (hv : regular (Icc a b) v dv)
    (hx : regular (Icc a b) X dX) (hy : regular (Icc a b) Y dY)
    (he : ∀ p ∈ Icc a b, -(dX p (1,0)+dY p (0,1)) = f p) :
    (∫ p in Icc a b, dv p (1,0)*X p+dv p (0,1)*Y p) =
      (∫ p in Icc a b, v p*f p) + shearWork a b v X Y := by
  let A := fun p => v p • dX p + X p • dv p
  let B := fun p => v p • dY p + Y p • dv p
  have hc := smooth hv
  have cont : ContinuousOn f (Icc a b) :=
    ((hx.2 (1,0)).add (hy.2 (0,1))).neg.congr (fun p hp => (he p hp).symm)
  have hi : IntegrableOn (fun p => dv p (1,0)*X p + dv p (0,1)*Y p) (Icc a b) := (((hv.2 (1,0)).mul (smooth hx)).add
    ((hv.2 (0,1)).mul (smooth hy))).integrableOn_Icc (μ := volume)
  have hb : IntegrableOn (fun p => v p * f p) (Icc a b) := (hc.mul cont).integrableOn_Icc (μ := volume)
  have eq : EqOn (fun p => A p (1,0)+B p (0,1))
      (fun p => dv p (1,0)*X p+dv p (0,1)*Y p - v p*f p) (Icc a b) := by
    intro p hp
    simp only [A,B,add_apply,smul_apply,
      smul_eq_mul,← he p hp]
    ring
  have incl : Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 ⊆ Icc a b :=
    fun _ h => ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩
  have ht := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (v*X) (v*Y) A B a b hab
    (hc.mul (smooth hx)) (hc.mul (smooth hy))
    (fun p h => (hv.1 p (incl h)).mul (hx.1 p (incl h)))
    (fun p h => (hv.1 p (incl h)).mul (hy.1 p (incl h)))
    ((hi.sub hb).congr_fun eq.symm measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc eq,integral_sub hi hb] at ht
  exact (sub_eq_iff_eq_add'.mp ht)

theorem weak_form (hab : a ≤ b) (hv : regular (Icc a b) v dv)
    (hw : regular (Icc a b) w dw)
    (hx : regular (Icc a b) X dX) (hy : regular (Icc a b) Y dY)
    (he : ∀ p ∈ Icc a b, -(dX p (1,0)+dY p (0,1)) = f p)
    (hm : ∀ p ∈ Icc a b, X p = G p * dw p (1,0) ∧ Y p = G p * dw p (0,1)) :
    (∫ p in Icc a b, G p * (dv p (1,0)*fderiv ℝ w p (1,0)+
      dv p (0,1)*fderiv ℝ w p (0,1))) =
        (∫ p in Icc a b, v p*f p) + shearWork a b v X Y := by
  rw [← stress_work hab hv hx hy he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  dsimp only
  rw [(hw.1 p hp).fderiv,(hm p hp).1,(hm p hp).2]
  ring


/-- The bottom traction is minus the second shear component. -/
theorem mixed_boundary {top bottom right : ℝ → ℝ} (hab : a ≤ b)
    (hl : ∀ y ∈ Icc a.2 b.2, v (a.1,y) = 0)
    (hr : ∀ y ∈ Icc a.2 b.2, X (b.1,y) = right y)
    (ht : ∀ x ∈ Icc a.1 b.1, Y (x,b.2) = top x)
    (hb : ∀ x ∈ Icc a.1 b.1, -Y (x,a.2) = bottom x) :
    shearWork a b v X Y =
      (∫ x in a.1..b.1, v (x,b.2)*top x) +
      (∫ x in a.1..b.1, v (x,a.2)*bottom x) +
      ∫ y in a.2..b.2, v (b.1,y)*right y := by
  have eq₁ : (∫ x in a.1..b.1, v (x,b.2)*Y (x,b.2)) =
      ∫ x in a.1..b.1, v (x,b.2)*top x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.1]
    exact fun x hx => congrArg (_ * ·) (ht x hx)
  have eq₂ : (∫ x in a.1..b.1, v (x,a.2)*bottom x) =
      -(∫ x in a.1..b.1, v (x,a.2)*Y (x,a.2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.1]
    intro x hx
    dsimp
    rw [← hb x hx,mul_neg]
  have eq₃ : (∫ y in a.2..b.2, v (b.1,y)*X (b.1,y)) =
      ∫ y in a.2..b.2, v (b.1,y)*right y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.2]
    exact fun y hy => congrArg (_ * ·) (hr y hy)
  have eq₄ : (∫ y in a.2..b.2, v (a.1,y)*X (a.1,y)) = 0 := by
    rw [show (0:ℝ) = (∫ _ in a.2..b.2, (0:ℝ)) by simp]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.2]
    intro y hy
    dsimp
    rw [hl y hy,zero_mul]
  rw [shearWork,eq₁,eq₂,eq₃,eq₄,sub_zero,sub_eq_add_neg]

/-- Left and right stresses use a common coordinate system but opposite outward normals. -/
theorem cancel_face (a b c : ℝ) (hab : a ≤ b) (v w X Z : Point → ℝ)
    (hc : ∀ y ∈ Icc a b, v (c,y) = w (c,y))
    (hf : ∀ y ∈ Icc a b, X (c,y) + -Z (c,y) = 0) :
    (∫ y in a..b, v (c,y)*X (c,y)) + (∫ y in a..b, w (c,y)* -Z (c,y)) = 0 := by
  simp only [mul_neg,intervalIntegral.integral_neg,← sub_eq_add_neg,sub_eq_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro y hy
  dsimp
  rw [hc y hy,sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hf y hy : X (c,y)-Z (c,y)=0)]

end Antiplane

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `Antiplane)
  unless names.contains `Antiplane.weak_form && names.contains `Antiplane.mixed_boundary do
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
    IO.println ("MECHANTIPLANE " ++ record.compress)

#print axioms Antiplane.smooth
#print axioms Antiplane.stress_work
#print axioms Antiplane.weak_form
#print axioms Antiplane.mixed_boundary
#print axioms Antiplane.cancel_face
