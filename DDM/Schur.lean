module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Static condensation for real matrices with arbitrary finite index types.
The internal block is obtained from the full stiffness by restriction.
Schur notation follows Matrix.schur_complement_eq₁₁ in Mathlib. -/
open Matrix
noncomputable section
namespace DDM.Schur
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

def S (A : Matrix I I ℝ) (B : Matrix I J ℝ) (D : Matrix J J ℝ) :=
  D - Bᴴ * A⁻¹ * B

def recover (A : Matrix I I ℝ) (B : Matrix I J ℝ) (f : I → ℝ) (v : J → ℝ) :=
  A⁻¹ *ᵥ (f - B *ᵥ v)

def rhs (A : Matrix I I ℝ) (B : Matrix I J ℝ) (f : I → ℝ) (g : J → ℝ) :=
  g - Bᴴ *ᵥ (A⁻¹ *ᵥ f)

def energy {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  star x ⬝ᵥ (M *ᵥ x)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem interior_pos (hk : (fromBlocks A B Bᴴ D).PosDef) : A.PosDef := by
  exact hk.submatrix (e := Sum.inl) Sum.inl_injective

omit [Fintype J] in
theorem interior_unit (hk : (fromBlocks A B Bᴴ D).PosDef) : IsUnit A :=
  (interior_pos hk).isUnit

theorem energy_split (hk : (fromBlocks A B Bᴴ D).PosDef) (u : I → ℝ) (v : J → ℝ) :
    energy (fromBlocks A B Bᴴ D) (Sum.elim u v) =
    energy A (u + (A⁻¹ * B) *ᵥ v) + energy (S A B D) v := by
  let _ := (interior_unit hk).invertible
  unfold energy S
  simp only [dotProduct_mulVec]
  exact Matrix.schur_complement_eq₁₁ B D u v (interior_pos hk).1

theorem harmonic_value (hk : (fromBlocks A B Bᴴ D).PosDef) (v : J → ℝ) :
    energy (fromBlocks A B Bᴴ D) (Sum.elim (-((A⁻¹ * B) *ᵥ v)) v) =
      energy (S A B D) v := by
  rw [energy_split hk, neg_add_cancel]
  simp [energy]

theorem minimum (hk : (fromBlocks A B Bᴴ D).PosDef) (v : J → ℝ) :
    IsLeast (Set.range (fun u => energy (fromBlocks A B Bᴴ D) (Sum.elim u v)))
      (energy (S A B D) v) := by
  refine ⟨⟨-((A⁻¹ * B) *ᵥ v), harmonic_value hk v⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [energy_split hk]
  exact le_add_of_nonneg_left ((interior_pos hk).posSemidef.dotProduct_mulVec_nonneg _)

theorem unique_minimum (hk : (fromBlocks A B Bᴴ D).PosDef) (u : I → ℝ) (v : J → ℝ) :
    energy (fromBlocks A B Bᴴ D) (Sum.elim u v) = energy (S A B D) v ↔
      u = -((A⁻¹ * B) *ᵥ v) := by
  constructor
  · intro he
    rw [energy_split hk, add_eq_right] at he
    by_contra h
    have hn : u + (A⁻¹ * B) *ᵥ v ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)
    exact (ne_of_gt ((interior_pos hk).dotProduct_mulVec_pos hn)) he
  · rintro rfl
    exact harmonic_value hk v

theorem positive (hk : (fromBlocks A B Bᴴ D).PosDef) : (S A B D).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.IsHermitian.fromBlocks₁₁ B D (interior_pos hk).1).mp hk.1) ?_
  intro v hv
  change 0 < energy (S A B D) v
  rw [← harmonic_value hk]
  apply hk.dotProduct_mulVec_pos
  intro h
  apply hv
  funext j
  exact congrFun h (Sum.inr j)

theorem inner_row (hk : (fromBlocks A B Bᴴ D).PosDef) (f u : I → ℝ) (v : J → ℝ) :
    A *ᵥ u + B *ᵥ v = f ↔ u = recover A B f v := by
  have hr : A *ᵥ recover A B f v = f - B *ᵥ v := by
    rw [recover, mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp (interior_unit hk)),
        one_mulVec]
  rw [← eq_sub_iff_add_eq, ← hr]
  exact (interior_pos hk).mulVec_injective.eq_iff

theorem condensed_row (A : Matrix I I ℝ) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (f : I → ℝ) (g v : J → ℝ) :
    Bᴴ *ᵥ recover A B f v + D *ᵥ v = g ↔ (S A B D) *ᵥ v = rhs A B f g := by
  rw [recover, S, rhs, sub_mulVec, mulVec_sub, mulVec_sub, eq_sub_iff_add_eq]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [show (Bᴴ * A⁻¹) *ᵥ f - (Bᴴ * (A⁻¹ * B)) *ᵥ v + D *ᵥ v =
      D *ᵥ v - (Bᴴ * (A⁻¹ * B)) *ᵥ v + (Bᴴ * A⁻¹) *ᵥ f by abel]

theorem condensation (hk : (fromBlocks A B Bᴴ D).PosDef) (f u : I → ℝ) (g v : J → ℝ) :
    (fromBlocks A B Bᴴ D) *ᵥ Sum.elim u v = Sum.elim f g ↔
      u = recover A B f v ∧ (S A B D) *ᵥ v = rhs A B f g := by
  rw [fromBlocks_mulVec]
  constructor
  · intro h
    have hu := (inner_row hk f u v).mp (funext fun i => congrFun h (Sum.inl i))
    have hv : Bᴴ *ᵥ u + D *ᵥ v = g := funext fun i => congrFun h (Sum.inr i)
    rw [hu, condensed_row] at hv
    exact ⟨hu,hv⟩
  · rintro ⟨rfl,hv⟩
    funext i
    cases i with
    | inl i => exact congrFun ((inner_row hk f _ v).mpr rfl) i
    | inr j => exact congrFun ((condensed_row A B D f g v).mpr hv) j

end DDM.Schur
