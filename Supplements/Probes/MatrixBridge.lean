module
public import EnergyMinimax
public import DDM.SharpDN

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy
namespace DDM.Probes
variable {I J : Type*} [Fintype I] [Fintype J]
variable {L U D : Matrix J J ℝ} {α κ : ℝ}

def force (f : J → ℝ) : Load (J → ℝ) where
  toFun w := w ⬝ᵥ f
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

def stiffness (M : Matrix J J ℝ) : Form (J → ℝ) where
  toFun x := force (M *ᵥ x)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change v ⬝ᵥ (M *ᵥ (x+y)) = v ⬝ᵥ (M *ᵥ x) + v ⬝ᵥ (M *ᵥ y)
    rw [mulVec_add,dotProduct_add]
  map_smul' r x := by
    apply LinearMap.ext
    intro v
    change v ⬝ᵥ (M *ᵥ (r • x)) = r * (v ⬝ᵥ (M *ᵥ x))
    rw [mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem stiff_pos (hl : L.PosDef) : Pos (stiffness L) :=
  ⟨⟨fun x y => cross hl y x⟩, nonneg hl.posSemidef⟩

theorem stiff_gap (hl : L.PosDef) (hu : U.PosDef) (hd : (U-L).PosSemidef) :
    Pos (stiffness U - stiffness L) := by
  constructor
  · constructor
    intro x y
    simp only [LinearMap.sub_apply,(stiff_pos hl).1.eq x y,(stiff_pos hu).1.eq x y]
  intro x
  change 0 ≤ Q U x - Q L x
  simpa only [Q,sub_mulVec,dotProduct_sub] using nonneg hd x

theorem endpoint_solve [DecidableEq J] (hl : L.PosDef) (f : J → ℝ) :
    stiffness L (L⁻¹ *ᵥ f) = force f := by
  change force (L *ᵥ (L⁻¹ *ᵥ f)) = _
  rw [mulVec_mulVec,mul_nonsing_inv _ (L.isUnit_iff_isUnit_det.mp hl.isUnit),one_mulVec]

def weight (κ : ℝ) := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

theorem weight_facts (hk : 1 < κ) :
    0 < weight κ ∧ weight κ < 1 ∧ (1+weight κ)^2 = (1-weight κ)^2*κ := by
  have h : 1 < Real.sqrt κ := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hk
  have d : 0 < Real.sqrt κ + 1 := by positivity
  unfold weight
  refine ⟨div_pos (sub_pos.mpr h) d,(div_lt_one d).mpr (by linarith),?_⟩
  have he := Real.sq_sqrt (show 0 ≤ κ by linarith)
  field_simp
  linarith only [he]

theorem spectral_slack (hl : L.PosDef) (hu : U.PosDef)
    (he : SharpDN.Ends L U α κ) (hk : 1 < κ) :
    Pos (slack (weight κ) (stiffness L) (stiffness U)) ∧
    ∃ h, slack (weight κ) (stiffness L) (stiffness U) h h = 0 ∧
        0 < (stiffness U - stiffness L) h h := by
  have hw := (weight_facts hk).2.2
  have e (x : J → ℝ) : slack (weight κ) (stiffness L) (stiffness U) x x =
      (1-weight κ)^2*(κ*Q L x - Q U x) := by
    change (1+weight κ)^2*Q L x - (1-weight κ)^2*Q U x = _
    rw [hw]
    ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · constructor
    intro x y
    simp only [slack, LinearMap.sub_apply, LinearMap.smul_apply,(stiff_pos hl).1.eq x y,
      (stiff_pos hu).1.eq x y]
  · intro x
    rw [e]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (he.2.2.1 x).2)
  obtain ⟨h,hn,heq⟩ := he.2.2.2.2
  refine ⟨h,by rw [e,heq,sub_self,mul_zero],?_⟩
  change 0 < Q U h - Q L h
  rw [heq]
  exact sub_pos.mpr (lt_mul_of_one_lt_left (SharpDN.positive hl hn) hk)

end DDM.Probes
