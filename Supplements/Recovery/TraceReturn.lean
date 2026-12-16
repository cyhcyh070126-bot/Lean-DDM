module
public import TraceChange
public import DDM.SharpDN

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.MortarWork DDM.TraceRatio DDM.TraceChange
namespace DDM.TraceReturn

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : Matrix I I ℝ}

def cycle (A B C : Matrix I I ℝ) (x : I → ℝ) :=
  project B Cᴴ *ᵥ (project A C *ᵥ x)

theorem work (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ)
    (x y : I → ℝ) :
    y ⬝ᵥ (B *ᵥ cycle A B C x) =
      (project A C *ᵥ y) ⬝ᵥ (A *ᵥ (project A C *ᵥ x)) := by
  apply (density_iff hb (project A C) A (project A C *ᵥ x) _).mpr
  exact (reverse_projection B ha C _).symm

theorem equation (hb : B.PosDef) (A C : Matrix I I ℝ) (x : I → ℝ) :
    B *ᵥ cycle A B C x = gram A C *ᵥ x := by
  rw [cycle,mass_equation hb,gram,mulVec_mulVec]

theorem psd (ha : A.PosDef) (C : Matrix I I ℝ) :
    (gram A C).PosSemidef := by
  have h : gram A C = (project A C)ᴴ * A * project A C := by
    have t := congrArg Matrix.conjTranspose (projection ha C)
    rw [conjTranspose_mul,ha.isHermitian.eq] at t
    rw [t,gram]
  rw [h]
  exact ha.posSemidef.conjTranspose_mul_mul_same _

variable [Nonempty I]

theorem floor_bound (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ) :
    Bound B (gram A C) ((gain A B C)^2) :=
  (pairing_iff ha hb).mp ((exact_threshold ha hb).mp le_rfl)

theorem minimum (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ) :
    ∃ u, u ≠ 0 ∧ cycle A B C u = (gain A B C)^2 • u := by
  have hg := psd ha C
  obtain ⟨a,_,_,h⟩ := DDM.SharpDN.extrema hb hg
  obtain ⟨u,hu,he⟩ := h.2.2.2.1
  have add (x : I → ℝ) :
      Q (B + gram A C) x = Q B x + Q (gram A C) x := by
    rw [Q,add_mulVec,dotProduct_add]
    rfl
  have lo : Bound B (gram A C) (a-1) := by
    intro x
    have t := (h.2.2.1 x).1
    rw [add] at t
    linarith only [t]
  rw [add] at he
  have eq : Q (gram A C) u = (gain A B C)^2 * Q B u := by
    have hl := (exact_threshold ha hb).mpr ((pairing_iff ha hb).mpr lo)
    have hq := mul_le_mul_of_nonneg_right hl (pos hb hu).le
    exact le_antisymm (by linarith only [he,hq]) (floor_bound ha hb C u)
  have hd : (gram A C - (gain A B C)^2 • B).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,fun x => ?_⟩
    · unfold IsHermitian
      rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hb.1.eq,hg.1.eq]
    · rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      exact sub_nonneg.mpr (floor_bound ha hb C x)
  have hz : star u ⬝ᵥ ((gram A C - (gain A B C)^2 • B) *ᵥ u) = 0 := by
    rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr eq
  have ht := hd.dotProduct_mulVec_zero_iff.mp hz
  rw [sub_mulVec,smul_mulVec,sub_eq_zero] at ht
  refine ⟨u,hu,hb.mulVec_injective ?_⟩
  rw [equation hb,mulVec_smul,ht]

theorem sharp_bound (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ) (x : I → ℝ) :
    ((gain A B C)^2)^2 * Q B x ≤ Q B (cycle A B C x) := by
  by_cases hx : x = 0
  · simpa only [hx,Q,dotProduct_zero,mulVec_zero,mul_zero] using
      nonneg hb.posSemidef (cycle A B C x)
  have hs := DDM.Equilibration.q_cauchy hb.posSemidef x (cycle A B C x)
  rw [equation hb] at hs
  have ht := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (pos hb hx).le)
    (floor_bound ha hb C x) 2
  apply le_of_mul_le_mul_left _ (pos hb hx)
  rw [show Q B x * (((gain A B C)^2)^2 * Q B x) =
      ((gain A B C)^2 * Q B x)^2 by ring]
  exact ht.trans hs

theorem repeated (ha : A.PosDef) (hb : B.PosDef) (C : Matrix I I ℝ) (n : ℕ) :
    (∀ x, (((gain A B C)^2)^2)^n * Q B x ≤ Q B ((cycle A B C)^[n] x)) ∧
    ∃ u, u ≠ 0 ∧ (cycle A B C)^[n] u = ((gain A B C)^2)^n • u := by
  constructor
  · intro x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (sharp_bound ha hb C _)
  · obtain ⟨u,hu,h⟩ := minimum ha hb C
    refine ⟨u,hu,?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ _ n,mul_smul,← h]
      simp only [cycle,mulVec_smul]

end DDM.TraceReturn
