module

public import DDM.Robust

@[expose] public section

/-! Single trace component, one unfiltered history column.
Residual r(x) = G(x)-x. The IQN column W is the output difference,
not the difference of the two inputs. See Degroote et al. (2010), §4.
No conclusion about the convergence of multicolumn or truncated algorithms. -/
noncomputable section
namespace DDM.Acceleration

def residual (G : ℝ → ℝ) (x : ℝ) := G x - x

def coeff (r d : ℝ) := -r / d

def iqn (G : ℝ → ℝ) (x y : ℝ) :=
  G y + (G y - G x) * coeff (residual G y) (residual G y - residual G x)

def secant (r : ℝ → ℝ) (x y : ℝ) := y - r y * (y-x)/(r y - r x)

def aitken (G : ℝ → ℝ) (x : ℝ) :=
  x - (G x-x)^2/(G (G x) - 2*G x + x)

theorem scalar_ls {d : ℝ} (hd : d ≠ 0) (r c : ℝ) :
    (r+d*c)^2 = d^2*(c-coeff r d)^2 := by
  unfold coeff
  field_simp
  ring

theorem unique_ls {d : ℝ} (hd : d ≠ 0) (r c : ℝ) :
    (r+d*c)^2 = 0 ↔ c = coeff r d := by
  rw [scalar_ls hd]
  simp [hd, sub_eq_zero]

theorem iqn_eq_secant {G : ℝ → ℝ} {x y : ℝ} (h : residual G y ≠ residual G x) :
    iqn G x y = secant (residual G) x y := by
  have hd := sub_ne_zero.mpr h
  unfold iqn secant coeff
  field_simp
  unfold residual
  ring

theorem aitken_eq_iqn {G : ℝ → ℝ} {x : ℝ} (h : residual G (G x) ≠ residual G x) :
    aitken G x = iqn G x (G x) := by
  have hd : G (G x) - 2*G x + x ≠ 0 := by
    unfold residual at h
    exact fun he => h (by linarith)
  rw [iqn_eq_secant h]
  unfold aitken secant residual
  rw [show G (G x)-G x-(G x-x) = G (G x)-2*G x+x by ring]
  apply mul_right_cancel₀ hd
  rw [sub_mul, div_mul_cancel₀ _ hd, sub_mul (G x) (_ / _), div_mul_cancel₀ _ hd]
  ring

def affine (a c x : ℝ) := a*x+c

theorem affine_exact {a c x y : ℝ} (ha : a ≠ 1) (hxy : y ≠ x) :
    iqn (affine a c) x y = c/(1-a) := by
  have hd : residual (affine a c) y - residual (affine a c) x ≠ 0 := by
    unfold residual affine
    rw [show a*y+c-y-(a*x+c-x) = (a-1)*(y-x) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hxy)
  rw [iqn_eq_secant (sub_ne_zero.mp hd)]
  unfold secant
  have hz := sub_ne_zero.mpr (Ne.symm ha)
  field_simp
  unfold residual affine
  ring

/-- A small residual difference can amplify noise in a secant column. -/
theorem inverse_error {d δ : ℝ} (hd : d ≠ 0) (hp : d+δ ≠ 0) :
    (d+δ)⁻¹ - d⁻¹ = -δ / (d*(d+δ)) := by
  field_simp
  ring

/-- At the accelerated point the *true* residual is minus the surrogate defect. -/
theorem bias_survives {a c b x y : ℝ} (ha : a ≠ 1) (hxy : y ≠ x) :
    residual (affine a c) (iqn (affine a (c+b)) x y) = -b := by
  rw [affine_exact ha hxy]
  have hz := sub_ne_zero.mpr (Ne.symm ha)
  unfold residual affine
  field_simp
  ring

/-- Scalar stale inverse correction. With one nonzero direction the full
secant constraint determines the inverse uniquely, irrespective of its seed. -/
theorem inverse_update {d : ℝ} (hd : d ≠ 0) (s old : ℝ) :
    old + (s-old*d)*d/(d*d) = s/d := by
  field_simp
  ring

end DDM.Acceleration
