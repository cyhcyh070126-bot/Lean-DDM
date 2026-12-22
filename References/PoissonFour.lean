import Lean
import TwoPass

/- The zero-transmission example of TwoPass.md. One simultaneous RAS update
   on four Poisson sites, with each three-site residual solved exactly. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PoissonFour

abbrev Sites := (ℂ × ℂ) × (ℂ × ℂ)
abbrev Triple := ℂ × ℂ × ℂ

def stencil (z : Triple) : Triple :=
  (2*z.1-z.2.1, 2*z.2.1-z.1-z.2.2, 2*z.2.2-z.2.1)

def solve (z : Triple) : Triple :=
  ((3*z.1+2*z.2.1+z.2.2)/4, (z.1+2*z.2.1+z.2.2)/2, (z.1+2*z.2.1+3*z.2.2)/4)

theorem inverse (z : Triple) : stencil (solve z) = z ∧ solve (stencil z) = z := by
  rcases z with ⟨x,y,w⟩
  constructor <;> simp only [stencil, solve, Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

def residual (z : Sites) : Sites :=
  ((2*z.1.1-z.1.2, 2*z.1.2-z.1.1-z.2.1), (2*z.2.1-z.1.2-z.2.2, 2*z.2.2-z.2.1))

def ras (z : Sites) : Sites :=
  let r := residual z
  let l := solve (r.1.1, r.1.2, r.2.1)
  let h := solve (r.1.2, r.2.1, r.2.2)
  ((z.1.1-l.1, z.1.2-l.2.1), (z.2.1-h.2.1, z.2.2-h.2.2))

def scale (a : ℂ) : ℂ →L[ℂ] ℂ := a • ContinuousLinearMap.id ℂ ℂ
def leftLift := (scale (1/4)).prod (scale (1/2))
def rightLift := (scale (1/2)).prod (scale (1/4))
def lastSite := ContinuousLinearMap.snd ℂ ℂ ℂ
def firstSite := ContinuousLinearMap.fst ℂ ℂ ℂ
def T := TwoPass.step leftLift rightLift lastSite firstSite
def product : ℝ := ‖lastSite.comp rightLift‖ * ‖firstSite.comp leftLift‖

theorem explicit (z : Sites) :
    T z = ((z.2.2/4, z.2.2/2), (z.1.1/2, z.1.1/4)) := by
  change (((1/4:ℂ)*z.2.2, (1/2:ℂ)*z.2.2), ((1/2:ℂ)*z.1.1, (1/4:ℂ)*z.1.1)) = _
  simp only [Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem assemble (z : Sites) : ras z = T z := by
  rw [explicit]
  simp only [ras, residual, solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem factors : lastSite.comp rightLift = scale (1/4) ∧
    firstSite.comp leftLift = scale (1/4) := ⟨rfl, rfl⟩

theorem value : product = 1/16 := by
  rw [product, factors.1, factors.2, scale, norm_smul, ContinuousLinearMap.norm_id]
  norm_num [norm_div]

def mode : Sites := ((1,2),(2,1))
theorem eigen : T mode = (1/4 : ℂ) • mode := by
  rw [explicit]
  change (((1:ℂ)/4, 1/2), ((1:ℂ)/2, 1/4)) =
    (((1/4:ℂ)*1, (1/4:ℂ)*2), ((1/4:ℂ)*2, (1/4:ℂ)*1))
  norm_num

theorem power (n : ℕ) : ras^[n] mode = ((1/4 : ℂ)^n) • mode := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, assemble, map_smul, eigen, smul_smul, pow_succ]

theorem exact_radius : spectralRadius ℂ T = ENNReal.ofReal (1/4) := by
  have h : spectralRadius ℂ T ≤ ENNReal.ofReal (Real.sqrt product) :=
    TwoPass.radius leftLift rightLift lastSite firstSite
  have h0 : mode ≠ 0 := by
    intro he
    have h1 : (1:ℂ) = 0 := congrArg (fun z : Sites => z.1.1) he
    exact one_ne_zero h1
  have h2 := TwoPass.lower leftLift rightLift lastSite firstSite h0 eigen
  have he : Real.sqrt product = 1/4 := by
    rw [value, Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num
  rw [he] at h
  have h3 : ‖(1/4:ℂ)‖ = (1:ℝ)/4 := by norm_num [norm_div]
  rw [h3] at h2
  exact le_antisymm h h2

theorem one_step : ENNReal.ofReal product < spectralRadius ℂ T := by
  rw [exact_radius, value]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

theorem two_steps : spectralRadius ℂ (T ^ 2) = ENNReal.ofReal product := by
  have h0 : mode ≠ 0 := by
    intro he
    have h1 : (1:ℂ) = 0 := congrArg (fun z : Sites => z.1.1) he
    exact one_ne_zero h1
  have h2 := TwoPass.pair_lower leftLift rightLift lastSite firstSite h0 eigen
  have h3 : ‖(1/4:ℂ)^2‖ = product := by rw [value, norm_pow]; norm_num [norm_div]
  rw [h3] at h2
  exact le_antisymm (TwoPass.paired leftLift rightLift lastSite firstSite) h2

end PoissonFour

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `PoissonFour)
  unless names.contains `PoissonFour.one_step && names.contains `PoissonFour.two_steps do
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
    IO.println ("GRID " ++ record.compress)

#print axioms PoissonFour.one_step
#print axioms PoissonFour.two_steps
