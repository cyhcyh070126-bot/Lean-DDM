module

public import DDM.Robust
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
/-! Exact uniform factor over uncoupled real modal problems. The interval
parameter is supplied, not inferred from arbitrary assembled matrices. -/
noncomputable section
namespace DDM.Modes
open DDM.Robust

def worst (a b L g : ℝ) := max (1-g*(a-L)) (g*(b+L)-1)

variable {a b L g : ℝ}

theorem modal_iff (hab : a ≤ b) (hl : 0 ≤ L) (hg : 0 ≤ g) (r : ℝ) :
    (∀ t, a ≤ t → t ≤ b → ∀ e, Slope L e → Slope r (mix (1-g*t) g 0 e)) ↔
    worst a b L g ≤ r := by
  simp only [sharp _ _ _ hl, radius, abs_of_nonneg hg, worst, max_le_iff,
    ← le_sub_iff_add_le, abs_le]
  constructor
  · intro h
    constructor <;> linarith only [(h a le_rfl hab).2, (h b hab le_rfl).1]
  · rintro ⟨ha,hb⟩ t h₁ h₂
    constructor <;> linarith only [ha, hb, mul_le_mul_of_nonneg_left h₁ hg,
      mul_le_mul_of_nonneg_left h₂ hg]

theorem admissible (hab : a ≤ b) (hl : 0 ≤ L) (hg : 0 < g) :
    (∃ r : ℝ, r < 1 ∧ ∀ t, a ≤ t → t ≤ b → ∀ e, Slope L e →
      Slope r (mix (1-g*t) g 0 e)) ↔ L < a ∧ g*(b+L) < 2 := by
  simp only [modal_iff hab hl hg.le]
  have reduce (x : ℝ) : (∃ r, r < (1:ℝ) ∧ x ≤ r) ↔ x < 1 :=
    ⟨fun ⟨_,h,k⟩ => lt_of_le_of_lt k h, fun h => ⟨_,h,le_rfl⟩⟩
  rw [reduce, worst, max_lt_iff]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(mul_lt_mul_iff_right₀ hg).mp (by linarith), by linarith⟩
  · rintro ⟨h,k⟩
    exact ⟨by linarith [mul_lt_mul_of_pos_left h hg], by linarith⟩

theorem optimum (hab : a ≤ b) (hl : 0 ≤ L) (h : L < a) (g : ℝ) :
    worst a b L (2/(a+b)) = (b-a+2*L)/(a+b) ∧
    (b-a+2*L)/(a+b) ≤ worst a b L g := by
  have hp : 0 < a+b := by linarith
  have E : 1-2/(a+b)*(a-L) = (b-a+2*L)/(a+b) := by field_simp; ring
  have F : 2/(a+b)*(b+L)-1 = (b-a+2*L)/(a+b) := by field_simp; ring
  refine ⟨by rw [worst, E, F, max_self], ?_⟩
  unfold worst
  rcases le_total g (2/(a+b)) with hg | hg
  · rw [← E]
    exact le_max_of_le_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr h.le)) _)
  · rw [← F]
    exact le_max_of_le_right (sub_le_sub_right (mul_le_mul_of_nonneg_right hg (by linarith)) _)

def reflect (p t : ℝ) := (p-t)/(p+t)

def robin (a b p : ℝ) := max (reflect p a) (-reflect p b)

theorem antitone {p t u : ℝ} (hp : 0 < p) (ht : 0 < t) (h : t ≤ u) :
    reflect p u ≤ reflect p t := by
  unfold reflect
  rw [div_le_div_iff₀ (by linarith : 0 < p+u) (by linarith : 0 < p+t)]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

theorem monotone {p s t : ℝ} (ht : 0 < t) (hp : 0 < p) (h : p ≤ s) :
    reflect p t ≤ reflect s t := by
  unfold reflect
  rw [div_le_div_iff₀ (by linarith : 0 < p+t) (by linarith : 0 < s+t)]
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

theorem robin_iff {p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) (r : ℝ) :
    (∀ t, a ≤ t → t ≤ b → |reflect p t| ≤ r) ↔ robin a b p ≤ r := by
  simp only [abs_le, robin, max_le_iff]
  constructor
  · intro h
    exact ⟨(h a le_rfl hab).2, neg_le.mp (h b hab le_rfl).1⟩
  · rintro ⟨h,k⟩ t h₁ h₂
    exact ⟨(neg_le.mp k).trans (antitone hp (ha.trans_le h₁) h₂),
      (antitone hp ha h₁).trans h⟩

theorem robin_optimum {p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    robin a b (Real.sqrt (a*b)) ≤ robin a b p := by
  have hb := ha.trans_le hab
  have hs := Real.sqrt_pos.mpr (mul_pos ha hb)
  have he : reflect (Real.sqrt (a*b)) a = -reflect (Real.sqrt (a*b)) b := by
    unfold reflect
    rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    linarith only [Real.sq_sqrt (mul_pos ha hb).le]
  rw [robin, he, max_self, robin]
  rcases le_total p (Real.sqrt (a*b)) with h | h
  · exact le_max_of_le_right (neg_le_neg (monotone hb hp h))
  · rw [← he]
    exact le_max_of_le_left (monotone ha hs h)

end DDM.Modes
