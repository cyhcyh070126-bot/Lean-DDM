import Elasticity
import Mathlib.Logic.Relation

/- The null space of assembled, sampled differences, with arbitrary incidence and essential constraints. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace LegMesh
open Matrix Elasticity Relation

variable {V Q : Type*}

def extend (u : V → ℝ) (i : Option V) := i.elim 0 u

def basis [DecidableEq V] (i : Option V) : V → ℝ :=
  i.elim 0 (fun j => Pi.single j 1)

def rows [DecidableEq V] (l r : Q → Option V) (length : Q → ℝ) : Matrix Q V ℝ :=
  Matrix.of fun i => (length i)⁻¹ • (basis (r i) - basis (l i))

def adjacent (l r : Q → Option V) (j k : Option V) : Prop :=
  ∃ i, (l i = j ∧ r i = k) ∨ (r i = j ∧ l i = k)

def anchored (l r : Q → Option V) :=
  ∀ j : V, ReflTransGen (adjacent l r) none (some j)

variable {l r : Q → Option V} {length weight : Q → ℝ}

theorem follow {u : V → ℝ} (he : ∀ i, extend u (r i) = extend u (l i))
    {j : Option V} (h : ReflTransGen (adjacent l r) none j) : extend u j = 0 := by
  induction h with
  | refl => rfl
  | tail _ a ih =>
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := a
    · exact (he i).trans ih
    · exact (he i).symm.trans ih

theorem kernel_iff :
    (∀ u : V → ℝ, (∀ i, extend u (r i) = extend u (l i)) → u = 0) ↔ anchored l r := by
  classical
  constructor
  · intro hu j
    let ok := ReflTransGen (adjacent l r) none
    let u := fun i : V => if ok (some i) then (0:ℝ) else 1
    have ht (i : Option V) : extend u i = if ok i then 0 else 1 := by
      cases i with
      | none => rw [ite_eq_left (show ok none from .refl)]; rfl
      | some i => rfl
    have he (i : Q) : ok (r i) ↔ ok (l i) :=
      ⟨fun h => h.tail ⟨i,Or.inr ⟨rfl,rfl⟩⟩,fun h => h.tail ⟨i,Or.inl ⟨rfl,rfl⟩⟩⟩
    have hz := congrFun (hu u (fun i => by rw [ht,ht,he i])) j
    by_contra hj
    change (if ok (some j) then (0:ℝ) else 1) = 0 at hz
    rw [ite_eq_right hj] at hz
    exact one_ne_zero hz
  · intro hc u he
    funext j
    exact follow he (hc j)

variable [DecidableEq V] [Fintype V]

theorem restricted (j : Option V) (u : V → ℝ) : basis j ⬝ᵥ u = extend u j := by
  cases j with
  | none => exact zero_dotProduct u
  | some j => exact (single_dotProduct _ _ _).trans (one_mul _)

theorem difference (l r : Q → Option V) (length : Q → ℝ) (u : V → ℝ) (i : Q) :
    (rows l r length *ᵥ u) i = (extend u (r i)-extend u (l i))/length i := by
  change ((length i)⁻¹ • (basis (r i)-basis (l i))) ⬝ᵥ u = _
  rw [smul_dotProduct,sub_dotProduct,restricted,restricted,smul_eq_mul,div_eq_inv_mul]

theorem free_iff (hl : ∀ i, length i ≠ 0) (u : V → ℝ) :
    rows l r length *ᵥ u = 0 ↔ ∀ i, extend u (r i) = extend u (l i) := by
  constructor
  · intro h i
    have he := congrFun h i
    rw [difference,Pi.zero_apply] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (hl i))
  · intro h
    funext i
    rw [difference,h i,sub_self,zero_div,Pi.zero_apply]

theorem positive_iff [Fintype Q] [DecidableEq Q] (hl : ∀ i, length i ≠ 0)
    (hw : ∀ i, 0 < weight i) :
    (stiffness (rows l r length) (diagonal weight)).PosDef ↔ anchored l r := by
  rw [stiffness_pos_iff _ (PosDef.diagonal hw),← kernel_iff]
  simp_rw [free_iff hl]

omit [DecidableEq V] in
theorem lifting [Fintype Q] (B : Matrix Q V ℝ) (C : Matrix Q Q ℝ)
    (a : Q → ℝ) (u f : V → ℝ) :
    (∀ v, (B *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ u + a)) = v ⬝ᵥ f) ↔
      stiffness B C *ᵥ u = f - Bᴴ *ᵥ (C *ᵥ a) := by
  rw [← galerkin_iff]
  simp only [mulVec_add,dotProduct_add,dotProduct_sub,transpose_work,eq_sub_iff_add_eq]

end LegMesh

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `LegMesh)
  unless names.contains `LegMesh.positive_iff && names.contains `LegMesh.lifting do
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
    IO.println ("MECHLEGMESH " ++ record.compress)

#print axioms LegMesh.follow
#print axioms LegMesh.kernel_iff
#print axioms LegMesh.restricted
#print axioms LegMesh.difference
#print axioms LegMesh.free_iff
#print axioms LegMesh.positive_iff
#print axioms LegMesh.lifting
