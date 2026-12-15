module

public import DDM.Error
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Sharp scalar perturbation estimates for the two interface exchanges.
All bounds on field differences are uniform, not empirical training errors. -/
open Filter Topology
noncomputable section
namespace DDM.Robust

def Slope (L : ℝ) (f : ℝ → ℝ) := ∀ x y, |f x - f y| ≤ L * |x-y|

def mix (q g c : ℝ) (b : ℝ → ℝ) (x : ℝ) := q*x + c - g*b x

def radius (q g L : ℝ) := |q| + |g| * L

variable {q g c L : ℝ} {b : ℝ → ℝ}

theorem upper (q g c : ℝ) (hb : Slope L b) :
    Slope (radius q g L) (mix q g c b) := by
  intro x y
  unfold radius mix
  rw [show q*x+c-g*b x-(q*y+c-g*b y) = q*(x-y)-g*(b x-b y) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb x y) (abs_nonneg g))

theorem linear_slope (a : ℝ) : Slope |a| (fun x => a*x) := by
  intro x y
  rw [← mul_sub, abs_mul]

/-- The same q and g must work for every perturbation in the class.
Two affine witnesses force the proposed radius. -/
theorem sharp (q g c : ℝ) (hL : 0 ≤ L) (r : ℝ) :
    (∀ b, Slope L b → Slope r (mix q g c b)) ↔ radius q g L ≤ r := by
  constructor
  · intro h
    have hp := h (fun x => L*x) (by simpa [abs_of_nonneg hL] using linear_slope L) 1 0
    have hn := h (fun x => -L*x) (by simpa [abs_of_nonneg hL] using linear_slope (-L)) 1 0
    simp only [mix, mul_one, mul_zero, sub_zero, zero_add, abs_one] at hp hn
    rw [abs_le] at hp hn
    unfold radius
    rcases le_total 0 q with hq | hq <;> rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hq, abs_of_nonneg hg]; linarith
    · rw [abs_of_nonneg hq, abs_of_nonpos hg]; linarith
    · rw [abs_of_nonpos hq, abs_of_nonneg hg]; linarith
    · rw [abs_of_nonpos hq, abs_of_nonpos hg]; linarith
  · intro hr f hf x y
    exact (upper q g c hf x y).trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))

/-- A pointwise error at the true solution causes a separate additive forcing. -/
theorem orbit_bound (q g c : ℝ) (hb : Slope L b) (hL : 0 ≤ L)
    {z : ℝ} (hz : q*z+c = z) (hs : radius q g L < 1) (x : ℝ) (n : ℕ) :
    |(mix q g c b)^[n] x - z| ≤ (radius q g L)^n * |x-z| +
      |g*b z|/(1-radius q g L)*(1-(radius q g L)^n) := by
  have hr : 0 ≤ radius q g L := by unfold radius; positivity
  have one (y : ℝ) : |mix q g c b y - z| ≤ radius q g L * |y-z| + |g*b z| := by
    have he : mix q g c b y - z = (mix q g c b y - mix q g c b z) - g*b z := by
      unfold mix
      rw [hz]
      ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (upper q g c hb y z) le_rfl)
  apply DDM.Error.tube (e := fun k => |(mix q g c b)^[k] x-z|) hr hs _ n
  intro k
  rw [Function.iterate_succ_apply']
  exact one _

theorem anchored (q g c : ℝ) (hb : Slope L b) (hL : 0 ≤ L)
    {z : ℝ} (hz : q*z+c = z) (hzero : b z = 0) (hs : radius q g L < 1) (x : ℝ) :
    Tendsto (fun n : ℕ => |(mix q g c b)^[n] x - z|) atTop (𝓝 0) := by
  have hr : 0 ≤ radius q g L := by unfold radius; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hs).mul_const |x-z|
  rw [zero_mul] at ht
  apply squeeze_zero (fun _ => abs_nonneg _) _ ht
  intro n
  simpa [hzero] using orbit_bound q g c hb hL hz hs x n

/-- D–N with total stiffness K and normalized gain g = ω/N. -/
theorem dn_region {K : ℝ} (hg : 0 < g) :
    radius (1-g*K) g L < 1 ↔ L < K ∧ g*(K+L) < 2 := by
  rw [radius, abs_of_pos hg, ← lt_sub_iff_add_lt, abs_lt]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨(mul_lt_mul_iff_right₀ hg).mp ?_, ?_⟩ <;> linarith
  · rintro ⟨h₁,h₂⟩
    have h := mul_lt_mul_of_pos_left h₁ hg
    constructor <;> linarith

/-- Minimax gain in the admissible regime. -/
theorem dn_optimum {K : ℝ} (hk : 0 < K) (hL : 0 ≤ L) (h : L < K) (hg : 0 ≤ g) :
    radius (1-(1/K)*K) (1/K) L = L/K ∧ L/K ≤ radius (1-g*K) g L := by
  constructor
  · rw [radius, one_div, inv_mul_cancel₀ hk.ne', sub_self, abs_zero, zero_add,
      abs_of_pos (inv_pos.mpr hk), div_eq_inv_mul]
  · rw [radius, abs_of_nonneg hg, div_le_iff₀ hk]
    rcases le_total 0 (1-g*K) with he | he
    · rw [abs_of_nonneg he]
      linarith only [mul_nonneg he (sub_nonneg.mpr h.le)]
    · rw [abs_of_nonpos he]
      linarith only [mul_nonpos_of_nonpos_of_nonneg he (add_nonneg hk.le hL)]

/-- For the overlapping sweep, α and β are the affine transfer coefficients.
The first trace is perturbed by +b, then the second is solved exactly. -/
theorem overlap_region {α β : ℝ} (ha : 0 ≤ α) (hb : 0 < β) :
    radius (β*α) (-β) L < 1 ↔ L < 1/β - α := by
  rw [radius, abs_of_nonneg (mul_nonneg hb.le ha), abs_neg, abs_of_pos hb,
      lt_sub_iff_add_lt, lt_div_iff₀ hb]
  constructor <;> intro h <;> linarith

end DDM.Robust
