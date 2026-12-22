import Lean
import DDM.Projection
import Mathlib.Analysis.Real.Sqrt

/- A companion calculation for the two stopping lines cited in FieldStop.md.
   The L² input is the exact affine element mass, not a quadrature estimate. -/
set_option autoImplicit false
set_option warningAsError true

namespace FieldStop

noncomputable def mass (h a b : ℝ) : ℝ := h / 3 * (a^2 + a*b + b^2)

theorem split (h a b : ℝ) :
    mass h a b = h/4*a^2 + h/12*(a+2*b)^2 := by
  unfold mass
  ring

theorem sharp (h a : ℝ) : mass h a (-a/2) = h/4*a^2 := by
  rw [split]
  ring

theorem observe {h a b d e : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hm : mass h a b ≤ d^2) : |a| ≤ 2*(d+e)/Real.sqrt h := by
  have hs := Real.sqrt_pos.mpr hh
  apply (le_div_iff₀ hs).mpr
  refine le_trans ?_ (show 2*d ≤ 2*(d+e) by linarith)
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hs.le) (by positivity : 0 ≤ 2*d)).mp
  rw [mul_pow, sq_abs, Real.sq_sqrt hh.le]
  rw [split] at hm
  linarith [mul_nonneg hh.le (sq_nonneg (a+2*b))]

theorem current {h x y z b d e q δ : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hm : mass h (y-x) b ≤ d^2) (hq : 0 ≤ q) (hq' : q < 1)
    (step : |y-z| ≤ q*|x-z|+δ) :
    |y-z| ≤ (q*(2*(d+e)/Real.sqrt h)+δ)/(1-q) := by
  have ht : |x-z| ≤ |y-x| + |y-z| := by
    rw [abs_sub_comm y x]
    exact abs_sub_le x y z
  have hu := add_le_add_left (observe hh hd he hm) |y-z|
  apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
  linarith [mul_le_mul_of_nonneg_left (ht.trans hu) hq]

theorem total {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {h x y z b d e q δ : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hm : mass h (y-x) b ≤ d^2) (hq : 0 ≤ q) (hq' : q < 1)
    (step : |y-z| ≤ q*|x-z|+δ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (f : V → ℝ) (W : Submodule ℝ V)
    {u w g : V} (hu : ∀ r, A u r = f r) (hw : ∀ r ∈ W, A w r = f r) (hw' : w ∈ W)
    {α M L η : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (coercive : ∀ r, α * ‖r‖ * ‖r‖ ≤ A r r)
    (bounded : ∀ r s, A r s ≤ M * ‖r‖ * ‖s‖)
    (hL : 0 ≤ L) (lift : ‖w-g‖ ≤ L*|y-z| + η) (v : V) (hv : v ∈ W) :
    ‖u-g‖ ≤ M/α * ‖u-v‖ + L*((q*(2*(d+e)/Real.sqrt h)+δ)/(1-q)) + η := by
  have htr := current hh hd he hm hq hq' step
  have hgal := DDM.Projection.cea A f W hu hw hw' hα hM coercive bounded v hv
  linarith [norm_sub_le_norm_sub_add_norm_sub u w g, mul_le_mul_of_nonneg_left htr hL]

theorem small_mass {ε H : ℝ} (hε : 0 < ε) (hH : 0 < H) :
    ∃ h d e x y : ℝ, 0 < h ∧ h ≤ H ∧ 0 ≤ d ∧ 0 ≤ e ∧
      d^2 = mass h (y-x) 0 ∧ e^2 = mass h (y-x) 0 ∧ d+e < ε ∧
      y = x/2 ∧ |y-0| = 1 := by
  let t := min (ε/4) (Real.sqrt (H/3))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hu : t ≤ ε/4 := min_le_left _ _
  have hv : t^2 ≤ H/3 := by
    have h := pow_le_pow_left₀ ht.le (show t ≤ Real.sqrt (H/3) from min_le_right _ _) 2
    rwa [Real.sq_sqrt (by positivity : 0 ≤ H/3)] at h
  refine ⟨3*t^2, t, t, 2, 1, by positivity, by linarith, ht.le, ht.le, ?_, ?_,
    by linarith, by norm_num, by norm_num⟩ <;> unfold mass <;> ring

end FieldStop

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `FieldStop)
  unless names.contains `FieldStop.total && names.contains `FieldStop.small_mass do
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
    IO.println ("FIELD " ++ record.compress)

#print axioms FieldStop.total
#print axioms FieldStop.small_mass
