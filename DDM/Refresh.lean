module

public import DDM.MatrixEnergy

@[expose] public section
/-! Exact reaction caches with a separately certified linear approximation.
An accepted step does not evaluate the exact current reaction in its decision.
The shadow error is solely for the proof. -/
open Matrix Filter Topology
noncomputable section
namespace DDM.Refresh
open DDM.MatrixEnergy DDM.Interface

variable {J : Type*} [Fintype J]
variable {N D P : Matrix J J ℝ} {β η ω Λ : ℝ}

theorem two_terms (hn : N.PosDef) (s u : J → ℝ) :
    Q N (s+u) ≤ 2*(Q N s + Q N u) := by
  have h := nonneg hn.posSemidef (s-u)
  rw [MatrixEnergy.diff hn] at h
  have he := expand hn s u (-1)
  rw [neg_one_smul, sub_neg_eq_add] at he
  linarith only [h,he]

variable [DecidableEq J]

def Certified (N D P : Matrix J J ℝ) (β : ℝ) : Prop :=
  ∀ y, Q N (N⁻¹ *ᵥ ((P-D) *ᵥ y)) ≤ β^2 * Q N y

def bound (N P : Matrix J J ℝ) (β : ℝ) (x a h : J → ℝ) :=
  2 * (Q N (N⁻¹ *ᵥ (h - P *ᵥ (x-a))) + β^2 * Q N (x-a))

def defect (D : Matrix J J ℝ) (x a h : J → ℝ) := h - D *ᵥ (x-a)

theorem dominates (hn : N.PosDef) (cert : Certified N D P β) (x a h : J → ℝ) :
    Q N (N⁻¹ *ᵥ defect D x a h) ≤ bound N P β x a h := by
  have eq : defect D x a h = (h - P *ᵥ (x-a)) + (P-D) *ᵥ (x-a) := by
    rw [defect,sub_mulVec]
    abel
  rw [eq,mulVec_add,bound]
  exact (two_terms hn _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (cert _)) (by norm_num))

/-- Current trace, last exact trace, and cached exact reaction. -/
abbrev State (J : Type*) := (J → ℝ) × (J → ℝ) × (J → ℝ)

def valid (D : Matrix J J ℝ) (c : J → ℝ) (p : State J) :=
  p.2.2 = reaction D c p.2.1

def candidate (N : Matrix J J ℝ) (b : J → ℝ) (p : State J) (h : J → ℝ) :=
  N⁻¹ *ᵥ (reaction N b p.1 + p.2.2 + h)

def passes (N P : Matrix J J ℝ) (b : J → ℝ) (β η : ℝ) (p : State J) (h : J → ℝ) :=
  bound N P β p.1 p.2.1 h ≤ η^2 * Q N (candidate N b p h)

theorem proposal_eq (b c : J → ℝ) (p : State J) (h : J → ℝ) (ok : valid D c p) :
    proposal N D b c p.1 (defect D p.1 p.2.1 h) = candidate N b p h := by
  unfold valid at ok
  rw [proposal, candidate, ok, defect, mulVec_sub]
  congr 1
  unfold reaction
  abel

open scoped Classical

def advance (N D P : Matrix J J ℝ) (b c : J → ℝ) (β η ω : ℝ) (p : State J) (h : J → ℝ) :
    State J :=
  if passes N P b β η p h then
    (p.1 - ω • candidate N b p h,p.2)
  else
    (Interface.step N D b c p.1 0 ω,p.1,reaction D c p.1)

def shadow (N D P : Matrix J J ℝ) (b : J → ℝ) (β η : ℝ) (p : State J) (h : J → ℝ) :=
  if passes N P b β η p h then defect D p.1 p.2.1 h else 0

theorem transition (hn : N.PosDef) (cert : Certified N D P β)
    (b c : J → ℝ) (η ω : ℝ) (p : State J) (h : J → ℝ) (ok : valid D c p) :
    valid D c (advance N D P b c β η ω p h) ∧
    accepts N D b c p.1 (shadow N D P b β η p h) η ∧
    (advance N D P b c β η ω p h).1 = Interface.step N D b c p.1 (shadow N D P b β η p h) ω := by
  rw [advance,shadow]
  by_cases test : passes N P b β η p h
  · rw [ite_eq_left test,ite_eq_left test]
    have eq := proposal_eq (N:=N) b c p h ok
    refine ⟨ok, ?_, ?_⟩
    · rw [accepts,eq]
      exact (dominates hn cert p.1 p.2.1 h).trans test
    · change p.1 - ω • candidate N b p h =
        p.1 - ω • proposal N D b c p.1 (defect D p.1 p.2.1 h)
      rw [eq]
  · rw [ite_eq_right test,ite_eq_right test]
    exact ⟨rfl, fallback hn _ _ _ _ _,rfl⟩

def run (N D P : Matrix J J ℝ) (b c : J → ℝ) (β η ω : ℝ)
    (predict : ℕ → State J → J → ℝ) (x : J → ℝ) : ℕ → State J
  | 0 => (x,x,reaction D c x)
  | k+1 =>
    let p := run N D P b c β η ω predict x k
    advance N D P b c β η ω p (predict k p)

theorem cached_limit (hn : N.PosDef) (hd : D.PosSemidef) (hΛ : 1 ≤ Λ)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u) (cert : Certified N D P β)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b c : J → ℝ) (predict : ℕ → State J → J → ℝ) (x : J → ℝ) :
    ∃! z, reaction N b z + reaction D c z = 0 ∧
      Tendsto (fun k => Q (N+D) ((run N D P b c β η ω predict x k).1 - z)) atTop (𝓝 0) := by
  let p := run N D P b c β η ω predict x
  have next (k : ℕ) : p (k+1) = advance N D P b c β η ω (p k) (predict k (p k)) := by
    unfold p
    rw [run]
  have inv (k : ℕ) : valid D c (p k) := by
    induction k with
    | zero => unfold p; rw [run]; rfl
    | succ k ih =>
      rw [next]
      exact (transition hn cert b c η ω (p k) _ ih).1
  have step (k : ℕ) := transition hn cert b c η ω (p k) (predict k (p k)) (inv k)
  obtain ⟨z,hz,uniq⟩ := Interface.wellposed hn hd b c
  refine ⟨z, ⟨hz,?_⟩, fun y hy => uniq y hy.1⟩
  apply MatrixEnergy.converge hn hd hΛ upper hη hw hs b c z
    ((balance_iff _ _ _ _ _).mp hz) (fun k => (p k).1)
    (fun k => shadow N D P b β η (p k) (predict k (p k)))
  · exact fun k => (step k).2.1
  · intro k
    rw [next]
    exact (step k).2.2


/-- A positive semidefinite block matrix certifies the offline inequality.
The linear surrogate P need not be symmetric. -/
theorem block_certified (hn : N.PosDef)
    (h : (fromBlocks N (P-D) (P-D)ᴴ (β^2 • N)).PosSemidef) :
    Certified N D P β := by
  intro y
  let u := N⁻¹ *ᵥ ((P-D) *ᵥ y)
  have hu : N *ᵥ u = (P-D) *ᵥ y := by
    unfold u
    rw [mulVec_mulVec, mul_nonsing_inv _ (N.isUnit_iff_isUnit_det.mp hn.isUnit), one_mulVec]
  have ht : (P-D)ᴴ = (P-D)ᵀ := by simp
  have hh := nonneg h (Sum.elim (-u) y)
  rw [Q,fromBlocks_mulVec,sumElim_dotProduct_sumElim] at hh
  change 0 ≤ (-u) ⬝ᵥ (N *ᵥ (-u) + (P-D) *ᵥ y) +
      y ⬝ᵥ ((P-D)ᴴ *ᵥ (-u) + (β^2 • N) *ᵥ y) at hh
  rw [mulVec_neg,hu,
      neg_add_cancel,dotProduct_zero,zero_add,mulVec_neg,smul_mulVec,
      dotProduct_add,dotProduct_neg,ht,dotProduct_transpose_mulVec,
      dotProduct_smul,smul_eq_mul] at hh
  change Q N u ≤ β^2 * Q N y
  rw [Q,Q,hu]
  linarith only [hh]

theorem gram_certified {K : Type*} [Fintype K] (hn : N.PosDef)
    (G : Matrix K (J ⊕ J) ℝ)
    (fact : fromBlocks N (P-D) (P-D)ᴴ (β^2 • N) = Gᴴ * G) :
    Certified N D P β := by
  apply block_certified hn
  rw [fact]
  exact posSemidef_conjTranspose_mul_self G

end DDM.Refresh
