import ModeRange
import ConsistentLoad

/- A line force on the middle edge of a clamped, layered strip. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StripTest
open Matrix Filter Topology DDM Strip StripModes DDM.MatrixEnergy DDM.SharpDN

variable {N M : Block} {f g z v w : Trace} {r s : ℝ}

theorem two_modes (hn : N.PosDef) (hz : (N+M) *ᵥ z = f+g)
    (hv : (N+M) *ᵥ v = r • (N *ᵥ v)) (hw : (N+M) *ᵥ w = s • (N *ᵥ w))
    (u t ω : ℝ) (k : ℕ) :
    (update N M f g ω)^[k] (u • v + t • w + z) - z =
      ((1-ω*r)^k*u) • v + ((1-ω*s)^k*t) • w := by
  induction k with
  | zero => simp
  | succ n ih =>
    apply hn.mulVec_injective
    rw [Function.iterate_succ_apply', link hn hz, ih]
    simp only [mulVec_add,mulVec_smul,hv,hw]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
    ring

def receiver := sliceMatrix 1 1 1 5 1
def sender := sliceMatrix 1 1 1 1 5
def load : Trace := ![ConsistentLoad.force 1 2 0,ConsistentLoad.force 1 0 2]
def solution : Trace := (3/5:ℝ) • even + (3/149:ℝ) • odd

theorem right_hand_side (a b : ℝ) :
    (∫ x in (0:ℝ)..1, 1 * ConsistentLoad.line 2 0 x * ConsistentLoad.line a b x) =
      a*load 0+b*load 1 := ConsistentLoad.edge 1 2 0 a b

theorem receiver_modes : receiver.PosDef ∧ modes receiver (5/12) (53/36) := by
  have h := physical (a:=1) (b:=1) (h:=1) (g:=5) (k:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [inPhase,antiPhase,s2] at h
  exact h

theorem sender_modes : sender.PosDef ∧ modes sender (5/12) (245/36) := by
  have h := physical (a:=1) (b:=1) (h:=1) (g:=1) (k:=5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [inPhase,antiPhase,s2] at h
  exact h

theorem balance : (receiver+sender) *ᵥ solution = load+0 := by
  rcases receiver_modes.2 with ⟨ha,hb⟩
  rcases sender_modes.2 with ⟨hc,hd⟩
  rw [solution,add_mulVec,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,
    mulVec_smul,ha,hb,hc,hd]
  funext i
  fin_cases i <;> norm_num [even,odd,load,ConsistentLoad.force]

theorem interval : ModeRange.band receiver sender 2 (298/53) := by
  have h := ModeRange.two_strips (a:=1) (b:=1) (h:=1) (g:=5) (k:=1)
    (A:=1) (B:=1) (G:=1) (K:=5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [inPhase,antiPhase,s2,min_def,max_def] at h
  exact h

theorem best_step :
    (∀ ω : ℝ, (∀ x, Tendsto (fun k : ℕ =>
      (update receiver sender load 0 ω)^[k] x) atTop (𝓝 solution)) ↔
        0 < ω ∧ ω < 53/149) ∧
    Uniform receiver sender load 0 solution (53/202) (48/101) ∧
    ∀ ω R : ℝ, 0 ≤ R → Uniform receiver sender load 0 solution ω R → 48/101 ≤ R := by
  obtain ⟨x,_,hx,h⟩ := interval load 0
  have he := hx _ balance
  subst x
  norm_num at h
  exact h

theorem errors (u t ω : ℝ) (k : ℕ) :
    (update receiver sender load 0 ω)^[k] (u • even + t • odd + solution) - solution =
      ((1-ω*2)^k*u) • even + ((1-ω*(298/53))^k*t) • odd := by
  apply two_modes receiver_modes.1 balance
  · rw [add_mulVec,receiver_modes.2.1,sender_modes.2.1,← add_smul,smul_smul]
    norm_num
  · rw [add_mulVec,receiver_modes.2.2,sender_modes.2.2,← add_smul,smul_smul]
    norm_num

theorem edge_cycle (k : ℕ) :
    (update receiver sender load 0 (53/149))^[k] (odd + solution) - solution =
    ((-1:ℝ)^k) • odd := by
  have h := errors 0 1 (53/149) k
  norm_num at h
  exact h

theorem half_step (k : ℕ) :
    (update receiver sender load 0 (1/2))^[k] (odd + solution) - solution =
    ((-(96/53:ℝ))^k) • odd := by
  have h := errors 0 1 (1/2) k
  norm_num at h
  exact h

end StripTest

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `StripTest)
  unless names.contains `StripTest.interval && names.contains `StripTest.half_step do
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
    IO.println ("MECHSTRIPTEST " ++ record.compress)

#print axioms StripTest.two_modes
#print axioms StripTest.right_hand_side
#print axioms StripTest.receiver_modes
#print axioms StripTest.sender_modes
#print axioms StripTest.balance
#print axioms StripTest.interval
#print axioms StripTest.best_step
#print axioms StripTest.errors
#print axioms StripTest.edge_cycle
#print axioms StripTest.half_step
