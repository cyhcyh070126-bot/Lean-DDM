module
public import DDM.Sensitivity
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace DDM.HybridNewton

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : E → E} {L : E →L[ℝ] E} {x : E} {t : ℝ}

/-- The unrelaxed interface return map G may itself contain subdomain solves. -/
def gap (G : E → E) (x : E) := x - G x

def relaxed (G : E → E) (t : ℝ) (x : E) := (1-t) • x + t • G x

theorem residual (G : E → E) (t : ℝ) :
    gap (relaxed G t) = t • gap G := by
  funext v
  simp only [gap,relaxed,Pi.smul_apply,sub_smul,one_smul,smul_sub]
  abel

theorem tangent (h : HasFDerivAt G L x) (t : ℝ) :
    HasFDerivAt (gap (relaxed G t)) (t • (ContinuousLinearMap.id ℝ E - L)) x := by
  rw [residual]
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub h).const_smul t

theorem correction (ht : t ≠ 0) (J : E →L[ℝ] E) (b p : E) :
    (t • J) p = t • b ↔ J p = b := by
  rw [smul_apply,smul_right_inj ht]

def pass (J : E →L[ℝ] E) (b p : E) (eta : ℝ) :=
  ‖J p - b‖ ≤ eta * ‖b‖

theorem relative (ht : t ≠ 0) (J : E →L[ℝ] E) (b p : E) (eta : ℝ) :
    pass (t • J) (t • b) p eta ↔ pass J b p eta := by
  rw [pass,pass,smul_apply,← smul_sub,norm_smul,norm_smul,
    mul_left_comm eta,Real.norm_eq_abs,mul_le_mul_iff_right₀ (abs_pos.mpr ht)]

theorem dn_inner (ht : t ≠ 0) (h : HasFDerivAt G L x)
    (J : E →L[ℝ] E) (hj : HasFDerivAt (gap (relaxed G t)) J x)
    (p : E) (eta : ℝ) :
    (J p = gap (relaxed G t) x ↔ (ContinuousLinearMap.id ℝ E - L) p = gap G x) ∧
    (pass J (gap (relaxed G t) x) p eta ↔
      pass (ContinuousLinearMap.id ℝ E - L) (gap G x) p eta) := by
  rw [hj.unique (tangent h t),residual,Pi.smul_apply]
  exact ⟨correction ht _ _ _,relative ht _ _ _ _⟩

theorem outer_bound {J : E →L[ℝ] E} {p : E} {eta c : ℝ}
    (hp : pass J (gap G x) p eta)
    (hr : ‖gap G (x-p) - (gap G x-J p)‖ ≤ c*‖p‖^2) :
    ‖gap G (x-p)‖ ≤ eta*‖gap G x‖ + c*‖p‖^2 := by
  have ht := norm_add_le (gap G x-J p) (gap G (x-p)-(gap G x-J p))
  rw [add_sub_cancel,norm_sub_rev (gap G x)] at ht
  exact ht.trans (add_le_add hp hr)

theorem absolute_changes :
    ‖(1/4:ℝ) • ((0:ℝ)-1)‖ ≤ 1/2 ∧ ¬ ‖(0:ℝ)-1‖ ≤ 1/2 := by
  norm_num [Real.norm_eq_abs,smul_eq_mul]

theorem state_dependent :
    HasDerivAt (fun y : ℝ => y) 1 1 ∧
    HasDerivAt (fun y : ℝ => y*y) 2 1 ∧
    (1:ℝ) - 1/1 ≠ 1 - (1*1)/2 := by
  refine ⟨hasDerivAt_id' _,?_,by norm_num⟩
  have hx := (hasDerivAt_id' (1:ℝ)).mul (hasDerivAt_id' (1:ℝ))
  norm_num at hx
  exact hx

end DDM.HybridNewton
