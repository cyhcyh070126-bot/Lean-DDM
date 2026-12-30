import Elasticity
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/- Conforming affine planar displacements on an edge-connected patch. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace RigidPatch
open Matrix Elasticity Relation

abbrev Point := ℝ × ℝ
abbrev Motion := ℝ × ℝ × ℝ

def move (m : Motion) (x : Point) : Point := (m.1 - m.2.2*x.2,m.2.1 + m.2.2*x.1)

def field (a dx dy : Point) (x : Point) : Point :=
  (a.1+dx.1*x.1+dy.1*x.2, a.2+dx.2*x.1+dy.2*x.2)

def engineering (dx dy : Point) : Fin 3 → ℝ := ![dx.1,dy.2,dx.2+dy.1]

theorem shear_kernel {dx dy : Point} (h : engineering dx dy = 0) (a : Point) :
    field a dx dy = move (a.1,a.2,dx.2) := by
  have hx : dx.1 = 0 := congrFun h 0
  have hy : dy.2 = 0 := congrFun h 1
  have hs : dx.2+dy.1 = 0 := congrFun h 2
  have hh : dy.1 = -dx.2 := by linarith
  funext x
  simp [field,move,hx,hy,hh,sub_eq_add_neg]

theorem rotation (x : Point) :
    ∃ m : Motion, move m x = (0,0) ∧ ∀ y, y ≠ x → move m y ≠ (0,0) := by
  refine ⟨(x.2,-x.1,1),by simp [move],?_⟩
  intro y hy hz
  simp [move] at hz
  apply hy
  exact Prod.ext (by linarith) (by linarith)

theorem unisolvent {m n : Motion} {x y : Point} (hne : x ≠ y)
    (hx : move m x = move n x) (hy : move m y = move n y) : m = n := by
  obtain ⟨hx₁,hx₂⟩ := Prod.mk.inj hx
  obtain ⟨hy₁,hy₂⟩ := Prod.mk.inj hy
  have hw : m.2.2 = n.2.2 := by
    by_contra h
    have f : m.2.2-n.2.2 ≠ 0 := sub_ne_zero.mpr h
    apply hne
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (m.2.2-n.2.2)*(x.1-y.1) = 0 by
        linear_combination hx₂ - hy₂)).resolve_left f
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (m.2.2-n.2.2)*(x.2-y.2) = 0 by
        linear_combination hy₁ - hx₁)).resolve_left f
  rw [hw] at hx₁ hx₂
  exact Prod.ext (by linarith [hx₁]) (Prod.ext (add_right_cancel hx₂) hw)

variable {T : Type*}
def shares (cells : T → Set Point) (i j : T) :=
  ∃ x y, x ≠ y ∧ x ∈ cells i ∧ x ∈ cells j ∧ y ∈ cells i ∧ y ∈ cells j

def connected (cells : T → Set Point) := ∀ i j, ReflTransGen (shares cells) i j

variable {cells : T → Set Point} {u : Point → Point}

theorem joint {m : T → Motion} (hm : ∀ i x, x ∈ cells i → u x = move (m i) x)
    {i j} (h : ReflTransGen (shares cells) i j) : m i = m j := by
  induction h with
  | refl => rfl
  | @tail a b _ e ih =>
    obtain ⟨x,y,hne,xi,xj,yi,yj⟩ := e
    exact ih.trans (unisolvent hne ((hm a x xi).symm.trans (hm b x xj))
      ((hm a y yi).symm.trans (hm b y yj)))

theorem rigid (hc : connected cells) {a dx dy : T → Point}
    (hf : ∀ i x, x ∈ cells i → u x = field (a i) (dx i) (dy i) x)
    (he : ∀ i, engineering (dx i) (dy i) = 0) (i : T) :
    ∀ j x, x ∈ cells j → u x = move ((a i).1,(a i).2,(dx i).2) x := by
  let m : T → Motion := fun j => ((a j).1,(a j).2,(dx j).2)
  have hm : ∀ j x, x ∈ cells j → u x = move (m j) x := by
    intro j x hx
    rw [hf j x hx,shear_kernel (he j)]
  intro j x hx
  exact (hm j x hx).trans (congrArg (fun n => move n x) (joint hm (hc j i)))

theorem supported (hc : connected cells) {a dx dy : T → Point}
    (hf : ∀ i x, x ∈ cells i → u x = field (a i) (dx i) (dy i) x)
    (he : ∀ i, engineering (dx i) (dy i) = 0)
    {x y : Point} (hne : x ≠ y) {i j : T} (hi : x ∈ cells i) (hj : y ∈ cells j)
    (hx : u x = 0) (hy : u y = 0) : ∀ k z, z ∈ cells k → u z = 0 := by
  have hr := rigid hc hf he i
  have hm := unisolvent (n := (0,0,0)) hne
    ((hr i x hi).symm.trans (hx.trans (by simp [move]; rfl)))
    ((hr j y hj).symm.trans (hy.trans (by simp [move]; rfl)))
  intro k z hz
  rw [hr k z hz,hm]
  simp [move]

theorem constrained [Fintype T] {V : Type*} [Fintype V] (hc : connected cells)
    (B : Matrix (T × Fin 3) V ℝ) {C : Matrix (T × Fin 3) (T × Fin 3) ℝ} (hp : C.PosDef)
    (w : (V → ℝ) → Point → Point) (a dx dy : (V → ℝ) → T → Point)
    (he : ∀ v i k, (B *ᵥ v) (i,k) = engineering (dx v i) (dy v i) k)
    (hf : ∀ v i z, z ∈ cells i → w v z = field (a v i) (dx v i) (dy v i) z)
    (hd : ∀ v, (∀ k z, z ∈ cells k → w v z = 0) → v = 0)
    {x y : Point} (hne : x ≠ y) {i j : T} (hi : x ∈ cells i) (hj : y ∈ cells j)
    (hx : ∀ v, w v x = 0) (hy : ∀ v, w v y = 0) : (stiffness B C).PosDef := by
  apply (stiffness_pos_iff B hp).mpr
  intro v hv
  apply hd v
  refine supported hc (hf v) ?_ hne hi hj (hx v) (hy v)
  intro k
  funext t
  rw [← he,hv]
  rfl

end RigidPatch

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `RigidPatch)
  unless names.contains `RigidPatch.supported && names.contains `RigidPatch.constrained do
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
    IO.println ("MECHRIGIDPATCH " ++ record.compress)

#print axioms RigidPatch.shear_kernel
#print axioms RigidPatch.rotation
#print axioms RigidPatch.unisolvent
#print axioms RigidPatch.joint
#print axioms RigidPatch.rigid
#print axioms RigidPatch.supported
#print axioms RigidPatch.constrained
