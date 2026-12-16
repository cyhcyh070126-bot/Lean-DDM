module
public import SchurLine

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.SchurLine
namespace DDM.LineBarrier

abbrev V := Fin 2 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def part (a b : ℝ) : M := diagonal ![a-1,b-1]
def rhs (a b : ℝ) : V := ![Real.sqrt b,Real.sqrt a]
def trial (a b : ℝ) : V := ![rho a b * Real.sqrt b,-rho a b * Real.sqrt a]

theorem energy (x : V) : Q (1 : M) x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [Q,dotProduct,Fin.sum_univ_two,pow_two]

theorem schur (a b : ℝ) (x : V) :
    Q (1 + part a b) x = a*x 0 ^ 2 + b*x 1 ^ 2 := by
  simp [Q,part,add_mulVec,dotProduct,Fin.sum_univ_two,mulVec_diagonal]
  ring

variable {a b d : ℝ}

theorem model (ha : 1 ≤ a) (hab : a ≤ b) :
    (part a b).PosSemidef ∧ SharpDN.Ends 1 (1+part a b) a b := by
  refine ⟨PosSemidef.diagonal ?_, by linarith,hab,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · intro x
    rw [schur,energy]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg (x 1))]
    · linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg (x 0))]
  · refine ⟨![1,0],fun h => ?_,by simp [energy,schur]⟩
    simpa using congrFun h 0
  · refine ⟨![0,1],fun h => ?_,by simp [energy,schur]⟩
    simpa using congrFun h 1

theorem measured (ha : 1 ≤ a) (hab : a ≤ b) :
    Q 1 (rhs a b) = a+b ∧
    Q 1 (rhs a b - trial a b) = (1-(rho a b)^2)*Q 1 (rhs a b) := by
  have hp : 0 ≤ a := by linarith
  have hq := hp.trans hab
  have e : Q 1 (rhs a b) = a+b := by
    simp [energy,rhs,Real.sq_sqrt hp,Real.sq_sqrt hq,add_comm]
  refine ⟨e,?_⟩
  rw [e,energy]
  simp [rhs,trial]
  rw [show Real.sqrt b - rho a b * Real.sqrt b = (1-rho a b)*Real.sqrt b by ring,
      show Real.sqrt a + rho a b * Real.sqrt a = (1+rho a b)*Real.sqrt a by ring,
      mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
  have h : 0 < a+b := by linarith
  unfold rho
  field_simp
  ring

theorem perpendicular (ha : 1 ≤ a) (hab : a ≤ b) :
    image 1 (part a b) a b (trial a b) ⬝ᵥ ((1 : M) *ᵥ rhs a b) = 0 := by
  have hp : 0 ≤ a := by linarith
  have hq := hp.trans hab
  rw [symmetric PosDef.one (model ha hab).1,image_eq PosDef.one,dotProduct_smul]
  suffices trial a b ⬝ᵥ ((1+part a b) *ᵥ rhs a b) = 0 by rw [this,smul_zero]
  simp [rhs,trial,add_mulVec,part,dotProduct,Fin.sum_univ_two,mulVec_diagonal]
  linear_combination a * rho a b * Real.sq_sqrt hq - b * rho a b * Real.sq_sqrt hp

theorem obstruction (ha : 1 ≤ a) (hab : a ≤ b) (hd : 4*a*b/(a+b)^2 ≤ d) :
    ∃ (D : M) (r p : V), D.PosSemidef ∧ SharpDN.Ends 1 (1+D) a b ∧
      0 < Q 1 r ∧ Q 1 (r-p) ≤ d * Q 1 r ∧
      ∀ t : ℝ, Q 1 r ≤ Q 1 (r - t • image 1 D a b p) := by
  obtain ⟨hs,he⟩ := model ha hab
  obtain ⟨hr,hp⟩ := measured ha hab
  have hpos : 0 < Q 1 (rhs a b) := by rw [hr]; linarith
  refine ⟨part a b,rhs a b,trial a b,hs,he,hpos,?_,?_⟩
  · rw [hp,threshold he.1 hab]
    exact mul_le_mul_of_nonneg_right hd hpos.le
  · intro t
    rw [expand PosDef.one,perpendicular ha hab,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg t)
      (nonneg PosDef.one.posSemidef _))

end DDM.LineBarrier
