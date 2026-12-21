module
public import OneQuery

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {B : Form V} {d w : V} {q l u m h : ℝ}

def lo (q : ℝ) := (q+1)/2
def hi (q : ℝ) := q * lo q
def spread (l u : ℝ) := l⁻¹ - u⁻¹

/-- The two zero discriminants and the compliance recurrence. -/
def Step (q l u m h : ℝ) : Prop :=
  0 < m ∧ l < m ∧ m < u ∧
  (m-l)*(lo q - 1) = m*l*h^2 ∧
  (u-m)*(q^2-hi q) = m*u*h^2 ∧
  h^2*spread (lo q) (hi q) = rate q^2 * spread l u

theorem first_step (hq : 1 < q) :
    ∃ h, Step q 1 (q^2) q h := by
  let r := (q-1)^2/(2*q)
  have hp : 0 < q := by linarith
  have ha : 0 < q+1 := by linarith
  have hr : 0 ≤ r := div_nonneg (sq_nonneg _) (by linarith)
  refine ⟨Real.sqrt r,hp,hq,by nlinarith,?_,?_,?_⟩ <;>
    rw [Real.sq_sqrt hr] <;>
    simp only [r,hi,lo,rate,spread] <;> field_simp <;> ring

theorem later_step (hq : 1 < q) :
    Step q (lo q) (hi q) (lo q ^ 2) (rate q) := by
  have hp : 0 < q+1 := by linarith
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · unfold lo
    exact sq_pos_of_pos (by linarith)
  · unfold lo
    nlinarith
  · unfold hi lo
    nlinarith
  all_goals
    simp only [hi,lo,rate]
    field_simp
    ring

theorem Step.squares (hs : Step q l u m h) (x y : ℝ) :
    l*x^2+y^2 ≤ m*(x+h*y)^2+lo q*y^2 ∧
    m*(x+h*y)^2+hi q*y^2 ≤ u*x^2+q^2*y^2 := by
  obtain ⟨_,a,b,c,e,_⟩ := hs
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr a)
    linarith only [congrArg (fun r => r*y^2) c, sq_nonneg ((m-l)*x+m*h*y)]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr b)
    linarith only [congrArg (fun r => r*y^2) e, sq_nonneg ((u-m)*x-m*h*y)]

end DDM.Probes.Game
