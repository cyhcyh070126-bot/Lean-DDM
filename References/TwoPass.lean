import Lean
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- The two interface factors in Gander, Loisel and Szyld (2012), (3.16).
   See TwoPass.md for the factorization and the unit of iteration. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace TwoPass

variable {E F U V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : U →L[ℂ] E) (B : V →L[ℂ] F) (C : F →L[ℂ] U) (D : E →L[ℂ] V)

def step : Module.End ℂ (E × F) where
  toFun z := (A (C z.2), B (D z.1))
  map_add' x y := by simp
  map_smul' k z := by simp

theorem interface {z : E × F} {k : ℂ} (he : step A B C D z = k • z) :
    (C.comp B) (D z.1) = k • C z.2 ∧ (D.comp A) (C z.2) = k • D z.1 := by
  have hx : A (C z.2) = k • z.1 := congrArg Prod.fst he
  have hy : B (D z.1) = k • z.2 := congrArg Prod.snd he
  exact ⟨by rw [ContinuousLinearMap.comp_apply, hy, map_smul],
         by rw [ContinuousLinearMap.comp_apply, hx, map_smul]⟩

theorem eigen_bound {z : E × F} {k : ℂ} (hz : z ≠ 0) (he : step A B C D z = k • z) :
    ‖k‖ ^ 2 ≤ ‖C.comp B‖ * ‖D.comp A‖ := by
  by_cases hk : k = 0
  · rw [hk, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hu, hv⟩ := interface A B C D he
  have h : C z.2 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    have h1 := (smul_eq_zero.mp hv.symm).resolve_left hk
    have h2 : step A B C D z = 0 := by
      change (A (C z.2), B (D z.1)) = (0, 0)
      rw [h0, h1, map_zero, map_zero]
    exact hz ((smul_eq_zero.mp (he.symm.trans h2)).resolve_left hk)
  have h3 : C.comp B ((D.comp A) (C z.2)) = (k * k) • C z.2 := by
    rw [hv, map_smul, hu, mul_smul]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  calc
    _ = ‖C.comp B ((D.comp A) (C z.2))‖ := by rw [h3, norm_smul, norm_mul, sq]
    _ ≤ ‖C.comp B‖ * ‖D.comp A (C z.2)‖ := (C.comp B).le_opNorm _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((D.comp A).le_opNorm _) (norm_nonneg _)

theorem radius [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    spectralRadius ℂ (step A B C D) ≤ ENNReal.ofReal (Real.sqrt (‖C.comp B‖ * ‖D.comp A‖)) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun k hk => ?_
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hk).exists_hasEigenvector
  have hn := Module.End.hasEigenvector_iff.mp hz
  have hm := eigen_bound A B C D hn.2 (Module.End.mem_eigenspace_iff.mp hn.1)
  refine le_trans (b := ENNReal.ofReal ‖k‖) (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg k)).ge ?_
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hm)

theorem lower [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {z : E × F} {k : ℂ} (hz : z ≠ 0) (he : step A B C D z = k • z) :
    ENNReal.ofReal ‖k‖ ≤ spectralRadius ℂ (step A B C D) := by
  have hm : k ∈ spectrum ℂ (step A B C D) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hz⟩))
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le k hm (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg k)).le

theorem compressed (P : V →L[ℂ] U) (Q : U →L[ℂ] V) {k : ℂ} {u : U}
    (hu : u ≠ 0) (he : P (Q u) = k • u) : ‖k‖ ≤ ‖P‖ * ‖Q‖ := by
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  calc
    _ = ‖P (Q u)‖ := by rw [he, norm_smul]
    _ ≤ ‖P‖ * ‖Q u‖ := P.le_opNorm _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)

theorem squared_eigen {z : E × F} {k : ℂ} (hz : z ≠ 0)
    (he : (step A B C D ^ 2) z = k • z) : ‖k‖ ≤ ‖C.comp B‖ * ‖D.comp A‖ := by
  have hx : A (C (B (D z.1))) = k • z.1 := by
    rw [sq] at he
    exact congrArg Prod.fst he
  have hy : B (D (A (C z.2))) = k • z.2 := by
    rw [sq] at he
    exact congrArg Prod.snd he
  by_cases hu : C z.2 = 0
  · by_cases hv : D z.1 = 0
    · have he0 : step A B C D z = 0 := by
        change (A (C z.2), B (D z.1)) = (0, 0)
        rw [hu, hv, map_zero, map_zero]
      rw [sq, mul_apply_eq_comp, he0, map_zero] at he
      rw [(smul_eq_zero.mp he.symm).resolve_right hz, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · rw [mul_comm]
      exact compressed (D.comp A) (C.comp B) hv ((congrArg D hx).trans (map_smul D _ _))
  · exact compressed (C.comp B) (D.comp A) hu ((congrArg C hy).trans (map_smul C _ _))

theorem paired [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    spectralRadius ℂ (step A B C D ^ 2) ≤ ENNReal.ofReal (‖C.comp B‖ * ‖D.comp A‖) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun k hk => ?_
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hk).exists_hasEigenvector
  have hn := Module.End.hasEigenvector_iff.mp hz
  have hm := squared_eigen A B C D hn.2 (Module.End.mem_eigenspace_iff.mp hn.1)
  exact le_trans (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg k)).ge (ENNReal.ofReal_le_ofReal hm)

theorem pair_lower [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {z : E × F} {k : ℂ} (hz : z ≠ 0) (he : step A B C D z = k • z) :
    ENNReal.ofReal ‖k^2‖ ≤ spectralRadius ℂ (step A B C D ^ 2) := by
  have h2 : (step A B C D ^ 2) z = k^2 • z := by
    rw [sq, mul_apply_eq_comp, he, map_smul, he, smul_smul, sq]
  have hm : k^2 ∈ spectrum ℂ (step A B C D ^ 2) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h2, hz⟩))
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le (k^2) hm (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).le

end TwoPass

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `TwoPass)
  unless names.contains `TwoPass.radius && names.contains `TwoPass.paired do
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
    IO.println ("PAIR " ++ record.compress)

#print axioms TwoPass.radius
#print axioms TwoPass.paired
