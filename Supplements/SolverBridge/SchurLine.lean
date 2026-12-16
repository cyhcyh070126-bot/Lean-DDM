module
public import NoisyTrace

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.MortarWork
namespace DDM.SchurLine

variable {I : Type} [Fintype I] [DecidableEq I]
variable {N D : Matrix I I ℝ} {a b d : ℝ} {r p : I → ℝ}

def image (N D : Matrix I I ℝ) (a b : ℝ) (p : I → ℝ) :=
  (2/(a+b)) • (project N (N+D) *ᵥ p)

def rho (a b : ℝ) := (b-a)/(a+b)
def margin (a b d : ℝ) := 1 - (rho a b)^2 - d
def factor (a b d : ℝ) := 1 - (margin a b d)^2 / 64

theorem image_eq (hn : N.PosDef) (D : Matrix I I ℝ) (a b : ℝ) (p : I → ℝ) :
    N *ᵥ image N D a b p = (2/(a+b)) • ((N+D) *ᵥ p) := by
  rw [image,mulVec_smul,mass_equation hn]

theorem symmetric (hn : N.PosDef) (hd : D.PosSemidef) (a b : ℝ) (r p : I → ℝ) :
    image N D a b p ⬝ᵥ (N *ᵥ r) = p ⬝ᵥ (N *ᵥ image N D a b r) := by
  rw [cross hn,image_eq hn,image_eq hn,dotProduct_smul,dotProduct_smul,
      cross (hn.add_posSemidef hd)]

theorem comparison (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (x : I → ℝ) :
    Q N (x - image N D a b x) ≤ (rho a b)^2 * Q N x := by
  have ha := h.1
  have hab := h.2.1
  have hp : 0 < a+b := by linarith
  have hr : 0 ≤ rho a b := div_nonneg (sub_nonneg.mpr hab) hp.le
  have hz : (N+D) *ᵥ (0 : I → ℝ) = 0+0 := by simp
  have good := (SharpDN.optimal hn hd h hz).1
  have form := (SharpDN.uniform_iff hn hd hz hr).mp good
  exact SharpDN.step_bound hn (hn.add_posSemidef hd) hr form (by rw [mulVec_sub,image_eq hn])

theorem threshold (ha : 0 < a) (hab : a ≤ b) :
    1 - (rho a b)^2 = 4*a*b/(a+b)^2 := by
  have hp : 0 < a+b := by linarith
  unfold rho
  field_simp
  ring

theorem factor_range (hd : 0 ≤ d) (hc : 0 < margin a b d) :
    0 ≤ factor a b d ∧ factor a b d < 1 := by
  have hu : margin a b d ≤ 1 := by unfold margin; nlinarith [sq_nonneg (rho a b)]
  unfold factor
  constructor <;> nlinarith

omit [DecidableEq I] in
theorem coarse (hn : N.PosDef) (x y : I → ℝ) :
    Q N y ≤ 2*Q N x + 2*Q N (x-y) := by
  have h := nonneg hn.posSemidef (y - (2:ℝ) • x)
  rw [expand hn,cross hn] at h
  rw [diff hn]
  linarith

theorem size_bound (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (hu : 0 ≤ d) (hc : 0 < margin a b d)
    (hp : Q N (r-p) ≤ d*Q N r) : Q N (image N D a b p) ≤ 16*Q N r := by
  unfold margin at hc
  have hr := nonneg hn.posSemidef r
  have h1 : d ≤ 1 := by linarith [sq_nonneg (rho a b)]
  have h2 : (rho a b)^2 ≤ 1 := by linarith
  have h3 := mul_le_of_le_one_left hr h1
  have h4 := mul_le_of_le_one_left (nonneg hn.posSemidef p) h2
  linarith only [coarse hn r p,coarse hn p (image N D a b p),
    comparison hn hd h p,hp,h3,h4]

omit [DecidableEq I] in
theorem gap (hn : N.PosDef) (r p v : I → ℝ) :
    Q N r - Q N (r-v) - Q N (r-p) ≤ 2*(p ⬝ᵥ (N *ᵥ v)) := by
  have h := nonneg hn.posSemidef ((r-p)-v)
  rw [diff hn,mulVec_sub,dotProduct_sub,cross hn v p] at h
  rw [diff hn r v]
  linarith only [h]

theorem alignment (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (hp : Q N (r-p) ≤ d*Q N r) :
    margin a b d * Q N r ≤ 2 * (image N D a b p ⬝ᵥ (N *ᵥ r)) := by
  rw [symmetric hn hd]
  unfold margin
  linarith only [gap hn r p (image N D a b r),comparison hn hd h r,hp]

theorem decrease (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (hu : 0 ≤ d) (hc : 0 < margin a b d)
    (hp : Q N (r-p) ≤ d*Q N r) :
    Q N (r - (margin a b d / 32) • image N D a b p) ≤ factor a b d * Q N r := by
  rw [expand hn,factor]
  have hi := mul_le_mul_of_nonneg_left (alignment hn hd h hp) hc.le
  have hj := mul_le_mul_of_nonneg_left (size_bound hn hd h hu hc hp)
    (sq_nonneg (margin a b d))
  linarith only [hi,hj]

end DDM.SchurLine
