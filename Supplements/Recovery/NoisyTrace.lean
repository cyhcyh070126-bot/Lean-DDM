module
public import TraceReturn
public import DiagonalPatch

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.MortarWork DDM.TraceRatio DDM.TraceReturn
namespace DDM.NoisyTrace

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : Matrix I I ℝ} {d r : ℝ}

/-- A guarantee against every admissible datum. Both budgets are squared norms. -/
def Safe (A B C : Matrix I I ℝ) (d : ℝ) (D : (I → ℝ) → I → ℝ) (r : ℝ) : Prop :=
  ∀ x y, Q B x ≤ 1 → Q A (y - project A C *ᵥ x) ≤ d → Q B (D y - x) ≤ r

def level (s d : ℝ) : ℝ := if s ≤ d then 1 else d / s

def achievable (A B C : Matrix I I ℝ) (d : ℝ) : Set ℝ :=
  {r | ∃ D, Safe A B C d D r}

theorem opposite (hb : B.PosDef) {C : Matrix I I ℝ} {D : (I → ℝ) → I → ℝ}
    (h : Safe A B C d D r) (x : I → ℝ) (hx : Q B x ≤ 1)
    (hy : Q A (project A C *ᵥ x) ≤ d) : Q B x ≤ r := by
  have neg (M : Matrix I I ℝ) (v : I → ℝ) : Q M (-v) = Q M v := by
    rw [Q,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,Q]
  have hp := h x 0 hx (by rw [zero_sub,neg]; exact hy)
  have hm := h (-x) 0 (by rw [neg]; exact hx)
    (by rw [mulVec_neg,zero_sub,neg_neg]; exact hy)
  rw [diff hb] at hp
  rw [diff hb,neg_dotProduct,neg] at hm
  linarith only [hp,hm,nonneg hb.posSemidef (D 0)]

theorem budget (s : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    0 ≤ level s d ∧ level s d ≤ 1 ∧ s * level s d ≤ d := by
  unfold level
  split
  · rename_i h
    simpa using h
  · rename_i h
    have hp := hd.trans_lt (lt_of_not_ge h)
    refine ⟨div_nonneg hd hs,(div_le_iff₀ hp).mpr ?_,?_⟩
    · simpa using (lt_of_not_ge h).le
    · rw [mul_div_cancel₀ _ hp.ne']

variable [Nonempty I]

theorem witness (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ x, Q B x = r ∧ Q A (project A C *ᵥ x) = (gain A B C)^2 * r := by
  obtain ⟨u,hu,he⟩ := minimum ha hb C
  have hu' := pos hb hu
  let t := Real.sqrt (r / Q B u)
  have ht : Q B (t • u) = r := by
    rw [DDM.SharpDN.scale,show t^2 = _ from Real.sq_sqrt (div_nonneg hr hu'.le),
      div_mul_cancel₀ _ hu'.ne']
  refine ⟨t • u,ht,?_⟩
  have h : cycle A B C (t • u) = (gain A B C)^2 • (t • u) := by
    rw [smul_comm _ t,← he]
    simp only [cycle,mulVec_smul]
  rw [← gram_value ha,Q,← equation hb,h,mulVec_smul,dotProduct_smul,smul_eq_mul]
  exact congrArg ((gain A B C)^2 * ·) ht

theorem lower (ha : A.PosDef) (hb : B.PosDef) (hd : 0 ≤ d)
    (C : Matrix I I ℝ) (h : r ∈ achievable A B C d) :
    level ((gain A B C)^2) d ≤ r := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨h0,h1,h2⟩ := budget _ (sq_nonneg (gain A B C)) hd
  obtain ⟨x,hx,hy⟩ := witness ha hb C _ h0
  exact hx.symm.trans_le (opposite hb hD x (hx.trans_le h1) (hy.trans_le h2))

theorem stable (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ) (x : I → ℝ) :
    (gain A B C)^2 * Q B x ≤ Q A (project A C *ᵥ x) := by
  rw [← gram_value ha]
  exact floor_bound ha hb C x

theorem invertible (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ)
    (hs : 0 < (gain A B C)^2) : IsUnit (project A C) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  by_contra ne
  have hp := (mul_pos hs (pos hb (sub_ne_zero.mpr ne))).trans_le (stable ha hb C (x-y))
  rw [mulVec_sub,hxy,sub_self] at hp
  simp [Q] at hp

theorem upper (ha : A.PosDef) (hb : B.PosDef) (hd : 0 ≤ d) (C : Matrix I I ℝ) :
    level ((gain A B C)^2) d ∈ achievable A B C d := by
  unfold level
  split
  · refine ⟨fun _ => 0,fun x _ hx _ => ?_⟩
    change Q B (0 - x) ≤ 1
    rw [zero_sub,Q,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
    exact hx
  · rename_i h
    have hp := hd.trans_lt (lt_of_not_ge h)
    have hu := invertible ha hb C hp
    refine ⟨fun y => (project A C)⁻¹ *ᵥ y,fun x y _ hy => ?_⟩
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    refine (stable ha hb C _).trans ?_
    rw [mulVec_sub,DDM.TraceChange.onto hu]
    exact hy

theorem minimax (ha : A.PosDef) (hb : B.PosDef) (hd : 0 ≤ d) (C : Matrix I I ℝ) :
    IsLeast (achievable A B C d) (level ((gain A B C)^2) d) :=
  ⟨upper ha hb hd C, fun _ h => lower ha hb hd C h⟩

open DDM.DiagonalPatch DDM.CellTransfer DDM.PatchSupport DDM.PatchSpectrum

theorem localized_minimax {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {p : K → Fin 9 → Option (X ⊕ Y)} {f : K → Bool}
    (hp : Covers p) (hf : Active p f) :
    ∃ l r, factor (reduced (target p) (target p)) l ∧
      factor (reduced (target p) (source p f)) r ∧
      ∀ e : ℝ, 0 ≤ e →
        IsLeast (achievable (target p) (source p f) (mixed p f) e)
          (level ((min 1 (least (white l (reduced (target p) (mixed p f)) r)))^2) e) := by
  obtain ⟨ha,hb⟩ := masses hp f
  obtain ⟨hB,hC⟩ := support_pair hf
  obtain ⟨l,r,hl,hr,he⟩ := reduction_exists ha hb hB hC
  refine ⟨l,r,hl,hr,fun e hd => ?_⟩
  rw [← he]
  exact minimax ha hb hd _

end DDM.NoisyTrace
