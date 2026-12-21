module
public import MatrixBridge

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy
namespace DDM.Probes
variable {I J : Type*} [Fintype I] [Fintype J]
variable {L U D : Matrix J J ℝ} {α κ : ℝ}


theorem attained [Nonempty J] (hl : L.PosDef) (hd : (U-L).PosSemidef) :
    ∃ a k, 1 ≤ k ∧ SharpDN.Ends L U a k := by
  obtain ⟨a,k,ha,h⟩ := SharpDN.extrema hl hd
  rw [show L + (U-L) = U by abel] at h
  exact ⟨a,k,ha.trans h.2.1,h⟩

theorem unit_end (hl : L.PosDef) (hu : U.PosDef) (hd : (U-L).PosSemidef)
    (he : SharpDN.Ends L U α 1) : stiffness U = stiffness L := by
  have hp := stiff_gap hl hu hd
  apply LinearMap.ext
  intro x
  have hz : (stiffness U - stiffness L) x x = 0 := by
    change Q U x - Q L x = 0
    have h : Q U x ≤ Q L x := by simpa only [one_mul] using (he.2.2.1 x).2
    exact sub_eq_zero.mpr (le_antisymm h (hp.bounds x))
  have e := hp.zero_action hz
  rw [LinearMap.sub_apply] at e
  exact sub_eq_zero.mp e

theorem matrix_energy (hl : L.PosDef) (hu : U.PosDef) (hd : (U-L).PosSemidef)
    (he : SharpDN.Ends L U α κ) (hk : 1 ≤ κ) {a b : J → ℝ} {f : Load (J → ℝ)}
    (ha : stiffness L a = f) (hb : stiffness U b = f) :
    Sharp (Fits (stiffness L) (stiffness U)) (stiffness L) f
      (blend (weight κ) a b) (weight κ*f (a-b)) := by
  rcases hk.eq_or_lt with rfl | hk'
  · have eq := unit_end hl hu hd he
    rw [eq] at hb ⊢
    have ec : stiffness L (blend (weight 1) a b) = f := by
      rw [blend,map_add,map_smul,map_smul,ha,hb,←add_smul]
      rw [show (1-weight 1)/2+(1+weight 1)/2 = 1 by ring,one_smul]
    rw [show weight 1*f (a-b) = 0 by simp [weight]]
    exact collapsed ec
  obtain ⟨ht,h1,_⟩ := weight_facts hk'
  obtain ⟨hp,h,hh,hm⟩ := spectral_slack hl hu he hk'
  exact minimax_energy (stiff_pos hl) (stiff_gap hl hu hd) ha hb ht h1 hp hh hm

/-- The order of the two bounds is preserved under elimination. The two
interior minimizers need not coincide. -/
theorem schur_order [DecidableEq I] {A C : Matrix I I ℝ} {B E : Matrix I J ℝ}
    (hl : (fromBlocks A B Bᴴ L).PosDef) (hu : (fromBlocks C E Eᴴ U).PosDef)
    (hd : (fromBlocks C E Eᴴ U - fromBlocks A B Bᴴ L).PosSemidef) :
    (Schur.S C E U - Schur.S A B L).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨(Schur.positive hu).1.sub
    (Schur.positive hl).1,?_⟩
  intro v
  rw [sub_mulVec,dotProduct_sub,sub_nonneg]
  let u := -((C⁻¹ * E) *ᵥ v)
  let w := Sum.elim u v
  have h1 : Schur.energy (Schur.S A B L) v ≤ Schur.energy (fromBlocks A B Bᴴ L) w :=
    (Schur.minimum hl v).2 ⟨u,rfl⟩
  have h2 : Schur.energy (fromBlocks A B Bᴴ L) w ≤ Schur.energy (fromBlocks C E Eᴴ U) w := by
    have e := hd.dotProduct_mulVec_nonneg w
    rw [sub_mulVec,dotProduct_sub,sub_nonneg] at e
    exact e
  exact (h1.trans h2).trans_eq (Schur.harmonic_value hu v)

def centerSol [DecidableEq J] (L U : Matrix J J ℝ) (k : ℝ) (f : J → ℝ) :=
  blend (weight k) (L⁻¹ *ᵥ f) (U⁻¹ *ᵥ f)

def budgetSol [DecidableEq J] (L U : Matrix J J ℝ) (k : ℝ) (f : J → ℝ) :=
  weight k * force f (L⁻¹ *ᵥ f - U⁻¹ *ᵥ f)

/-- One spectral pair works for all condensed loads, including the zero
load. Sharpness is over the interval of trace forms. -/
theorem schur_minimax [DecidableEq I] [Nonempty J] [DecidableEq J]
    {A C : Matrix I I ℝ} {B E : Matrix I J ℝ}
    (hl : (fromBlocks A B Bᴴ L).PosDef) (hu : (fromBlocks C E Eᴴ U).PosDef)
    (hd : (fromBlocks C E Eᴴ U - fromBlocks A B Bᴴ L).PosSemidef) :
    let N := Schur.S A B L
    let M := Schur.S C E U
    ∃ a k, 1 ≤ k ∧ SharpDN.Ends N M a k ∧ ∀ f,
      Sharp (Fits (stiffness N) (stiffness M)) (stiffness N) (force f)
        (centerSol N M k f) (budgetSol N M k f) := by
  have h := schur_order hl hu hd
  have p := Schur.positive hl
  have q := Schur.positive hu
  obtain ⟨a,k,hk,he⟩ := attained p h
  exact ⟨a,k,hk,he,fun f => matrix_energy p q h he hk (endpoint_solve p f) (endpoint_solve q f)⟩

end DDM.Probes
