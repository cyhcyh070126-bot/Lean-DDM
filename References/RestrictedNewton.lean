import Lean
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/- Restriction of the Newton iteration. See RestrictedNewton.md for the
   correspondence with Chaouqui et al., Theorem 4.2. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace RestrictedNewton
open Filter Topology

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {F : E → E} {G : S → S} {R : E →L[ℝ] S} {P : S →L[ℝ] E}

def reduction (R : E →L[ℝ] S) (P : S →L[ℝ] E) (F : E → E) (v : S) : S :=
  R (F (P v))

def agrees (R : E →L[ℝ] S) (F : E → E) (G : S → S) : Prop :=
  ∀ u, R (F u) = G (R u)

theorem fiber_iff (rp : ∀ v, R (P v) = v) :
    agrees R F (reduction R P F) ↔ ∀ u w, R u = R w → R (F u) = R (F w) := by
  constructor
  · intro h u w e
    exact (h u).trans ((congrArg (reduction R P F) e).trans (h w).symm)
  · intro h u
    exact h u (P (R u)) (rp _).symm

theorem reduced_derivative {v : S} {A : E →L[ℝ] E} (hf : HasFDerivAt F A (P v)) :
    HasFDerivAt (reduction R P F) (R.comp (A.comp P)) v :=
  R.hasFDerivAt.comp v (hf.comp v P.hasFDerivAt)

theorem commute {u : E} {A : E →L[ℝ] E} {B : S →L[ℝ] S}
    (h : agrees R F G) (hf : HasFDerivAt F A u) (hg : HasFDerivAt G B (R u)) :
    R.comp A = B.comp R := by
  have eq : R ∘ F = G ∘ R := funext h
  have ha : HasFDerivAt (R ∘ F) (R.comp A) u := R.hasFDerivAt.comp u hf
  rw [eq] at ha
  exact ha.unique (hg.comp u R.hasFDerivAt)

theorem correction {u s : E} {t : S} {A : E →L[ℝ] E} {B : S →L[ℝ] S}
    (h : agrees R F G) (hf : HasFDerivAt F A u) (hg : HasFDerivAt G B (R u))
    (hi : Function.Injective B) (hs : A s = F u) (ht : B t = G (R u)) :
    R s = t := by
  apply hi
  have he := congrArg (fun L : E →L[ℝ] S => L s) (commute h hf hg)
  change R (A s) = B (R s) at he
  rw [← he, hs, h u, ht]

theorem iterates {u s : ℕ → E} {v t : ℕ → S}
    {A : ℕ → E →L[ℝ] E} {B : ℕ → S →L[ℝ] S} (h : agrees R F G)
    (h0 : R (u 0) = v 0)
    (hf : ∀ n, HasFDerivAt F (A n) (u n)) (hg : ∀ n, HasFDerivAt G (B n) (v n))
    (hi : ∀ n, Function.Injective (B n))
    (hs : ∀ n, A n (s n) = F (u n)) (ht : ∀ n, B n (t n) = G (v n))
    (hu : ∀ n, u (n+1) = u n - s n) (hv : ∀ n, v (n+1) = v n - t n) :
    ∀ n, R (u n) = v n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hg' := hg n
    have ht' := ht n
    rw [← ih] at hg' ht'
    rw [hu, hv, map_sub, ih, correction h (hf n) hg' (hi n) (hs n) ht']

theorem inverse_commutes {u : E} {A : E ≃L[ℝ] E} {B : S ≃L[ℝ] S} (h : agrees R F G)
    (hf : HasFDerivAt F (A : E →L[ℝ] E) u)
    (hg : HasFDerivAt G (B : S →L[ℝ] S) (R u)) (b : E) :
    R (A.symm b) = B.symm (R b) := by
  have he := congrArg (fun L : E →L[ℝ] S => L (A.symm b)) (commute h hf hg)
  change R (A (A.symm b)) = B (R (A.symm b)) at he
  rw [A.apply_symm_apply] at he
  exact B.injective (he.symm.trans (B.apply_symm_apply _).symm)

theorem newton_steps {u : ℕ → E} {v : ℕ → S}
    {A : ℕ → E ≃L[ℝ] E} {B : ℕ → S ≃L[ℝ] S} (h : agrees R F G)
    (h0 : R (u 0) = v 0)
    (hf : ∀ n, HasFDerivAt F (A n : E →L[ℝ] E) (u n))
    (hg : ∀ n, HasFDerivAt G (B n : S →L[ℝ] S) (v n))
    (hu : ∀ n, u (n+1) = u n - (A n).symm (F (u n)))
    (hv : ∀ n, v (n+1) = v n - (B n).symm (G (v n))) :
    ∀ n, R (u n) = v n :=
  iterates h h0 hf hg (fun n => (B n).injective)
    (fun n => (A n).apply_symm_apply _) (fun n => (B n).apply_symm_apply _) hu hv

end RestrictedNewton

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `RestrictedNewton)
  unless names.contains `RestrictedNewton.newton_steps && names.contains `RestrictedNewton.commute do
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
    IO.println ("NEWTON " ++ record.compress)

#print axioms RestrictedNewton.newton_steps
#print axioms RestrictedNewton.commute
