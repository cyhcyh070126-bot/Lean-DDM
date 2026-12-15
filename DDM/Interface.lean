module

public import DDM.Schur

@[expose] public section
/-! One shared trace, two independently condensed subdomains. Force signs are
outward on each side, and loads have already been condensed. -/
open Matrix
noncomputable section
namespace DDM.Interface
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def reaction (N : Matrix J J ℝ) (b x : J → ℝ) := N *ᵥ x - b

omit [DecidableEq J] in
theorem recovered_reaction {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}
    (hk : (fromBlocks A B Bᴴ D).PosDef) (f u : I → ℝ) (g v : J → ℝ)
    (hu : A *ᵥ u + B *ᵥ v = f) :
    Bᴴ *ᵥ u + D *ᵥ v - g = reaction (Schur.S A B D) (Schur.rhs A B f g) v := by
  rw [(Schur.inner_row hk f u v).mp hu, reaction, Schur.S, Schur.rhs, Schur.recover,
    sub_mulVec, mulVec_sub, mulVec_sub]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  abel

omit [DecidableEq J] in
theorem balance_iff (N D : Matrix J J ℝ) (b c x : J → ℝ) :
    reaction N b x + reaction D c x = 0 ↔ (N+D) *ᵥ x = b+c := by
  rw [reaction, reaction, add_mulVec,
    show N *ᵥ x - b + (D *ᵥ x - c) = (N *ᵥ x + D *ᵥ x) - (b+c) by abel,
    sub_eq_zero]

theorem wellposed {N D : Matrix J J ℝ} (hn : N.PosDef) (hd : D.PosSemidef)
    (b c : J → ℝ) : ∃! x, reaction N b x + reaction D c x = 0 := by
  have h := hn.add_posSemidef hd
  let x := (N+D)⁻¹ *ᵥ (b+c)
  have he : (N+D) *ᵥ x = b+c := by
    dsimp [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((N+D).isUnit_iff_isUnit_det.mp h.isUnit), one_mulVec]
  refine ⟨x, (balance_iff _ _ _ _ _).mpr he, ?_⟩
  intro y hy
  exact h.mulVec_injective (((balance_iff _ _ _ _ _).mp hy).trans he.symm)

def step (N D : Matrix J J ℝ) (b c x δ : J → ℝ) (ω : ℝ) :=
  x - ω • (N⁻¹ *ᵥ (reaction N b x + reaction D c x + δ))

theorem fixed_iff {N D : Matrix J J ℝ} (hn : N.PosDef) (b c x δ : J → ℝ)
    {ω : ℝ} (hw : ω ≠ 0) :
    step N D b c x δ ω = x ↔ reaction N b x + reaction D c x = -δ := by
  rw [step, sub_eq_self, smul_eq_zero, or_iff_right hw]
  have hinv := hn.inv.mulVec_injective
  have h := hinv.eq_iff (a := reaction N b x + reaction D c x + δ) (b := 0)
  rw [mulVec_zero] at h
  exact h.trans add_eq_zero_iff_eq_neg

theorem physical_fixed {N D : Matrix J J ℝ} (hn : N.PosDef)
    (b c x : J → ℝ) {ω : ℝ} (hw : ω ≠ 0) :
    step N D b c x 0 ω = x ↔ (N+D) *ᵥ x = b+c := by
  rw [fixed_iff hn _ _ _ _ hw, neg_zero, balance_iff]

theorem schur_fixed {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}
    (hk : (fromBlocks A B Bᴴ D).PosDef) (R : Matrix J J ℝ) (f : I → ℝ)
    (g c v : J → ℝ) {ω : ℝ} (hw : ω ≠ 0) :
    step (Schur.S A B D) R (Schur.rhs A B f g) c v 0 ω = v ↔
    (fromBlocks A B Bᴴ D) *ᵥ Sum.elim (Schur.recover A B f v) v =
      Sum.elim f (g - reaction R c v) := by
  rw [physical_fixed (Schur.positive hk) _ _ _ hw, Schur.condensation hk, and_iff_right rfl,
    add_mulVec, Schur.rhs, Schur.rhs, reaction]
  rw [← eq_sub_iff_add_eq]
  abel

end DDM.Interface
