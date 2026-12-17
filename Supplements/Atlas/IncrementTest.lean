module

public import HistoryGuard

@[expose] public section
/-! Feasibility of the two-term cached reaction test at a fixed state. -/
open Matrix Filter Topology
noncomputable section
namespace DDM.IncrementTest
open DDM.MatrixEnergy DDM.Refresh DDM.HistoryGuard

variable {J : Type*} [Fintype J]
variable {N D P : Matrix J J ℝ} {β η ω Λ : ℝ}

/-- Clearing the positive denominator leaves the squared distance to the
best correction and a term independent of the proposed increment. -/
theorem square (hn : N.PosDef) (r u : J → ℝ) (t B : ℝ) :
    (2-t) * (2*(Q N u + B) - t * Q N (r+u)) =
      Q N ((2-t) • u - t • r) + 2*((2-t)*B - t*Q N r) := by
  have plus := expand hn u r (-1)
  rw [neg_one_smul, sub_neg_eq_add, add_comm u r] at plus
  rw [plus, expand hn]
  simp only [Q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem necessary (hn : N.PosDef) (r u : J → ℝ) {t B : ℝ} (ht : t < 2)
    (pass : 2*(Q N u + B) ≤ t * Q N (r+u)) :
    (2-t)*B ≤ t*Q N r := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) (sub_nonpos.mpr pass)
  rw [square hn] at h
  linarith only [h, nonneg hn.posSemidef ((2-t) • u - t • r)]

theorem attained (hn : N.PosDef) (r : J → ℝ) {t B : ℝ} (ht : t < 2)
    (test : (2-t)*B ≤ t*Q N r) :
    2*(Q N ((t/(2-t)) • r) + B) ≤ t * Q N (r+(t/(2-t)) • r) := by
  have hpos : 0 < 2-t := sub_pos.mpr ht
  apply sub_nonpos.mp
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_zero]
  rw [square hn, smul_smul, mul_div_cancel₀ _ hpos.ne', sub_self]
  have hzero : Q N 0 = 0 := by simp [Q]
  rw [hzero]
  linarith only [test]

variable [DecidableEq J]

def linearJump (P : Matrix J J ℝ) (p : State J) := P *ᵥ (p.1-p.2.1)
def center (N P : Matrix J J ℝ) (b : J → ℝ) (p : State J) :=
  candidate N b p (linearJump P p)
def radiusSq (N : Matrix J J ℝ) (β : ℝ) (p : State J) :=
  β^2 * Q N (p.1-p.2.1)

theorem split (N P : Matrix J J ℝ) (b : J → ℝ) (p : State J) (h : J → ℝ) :
    candidate N b p h = center N P b p + N⁻¹ *ᵥ (h-linearJump P p) := by
  unfold center candidate
  rw [← mulVec_add]
  congr 1
  abel

/-- The quantifier ranges over all possible increments at this state.
It does not ask what a particular trained model will output. -/
theorem feasible_iff (hn : N.PosDef) (P : Matrix J J ℝ) (b : J → ℝ)
    (p : State J) (β : ℝ) (ht : η^2 < 2) :
    (∃ h, passes N P b β η p h) ↔
      (2-η^2) * radiusSq N β p ≤ η^2 * Q N (center N P b p) := by
  constructor
  · rintro ⟨h,hp⟩
    rw [passes, split N P] at hp
    exact necessary hn (center N P b p) (N⁻¹ *ᵥ (h-linearJump P p)) ht hp
  · intro cut
    let u := (η^2/(2-η^2)) • center N P b p
    refine ⟨linearJump P p + N *ᵥ u, ?_⟩
    rw [passes, split N P, bound]
    change 2*(Q N (N⁻¹ *ᵥ (linearJump P p + N *ᵥ u - linearJump P p)) +
      radiusSq N β p) ≤ _
    rw [add_sub_cancel_left, mulVec_mulVec,
        nonsing_inv_mul _ (N.isUnit_iff_isUnit_det.mp hn.isUnit), one_mulVec]
    exact attained hn _ ht cut

def linearPass (N P : Matrix J J ℝ) (b : J → ℝ) (β η : ℝ) (p : State J) :=
  radiusSq N β p ≤ η^2 * Q N (center N P b p)

theorem implies_linear (hn : N.PosDef) (ht : η^2 ≤ 1)
    (b : J → ℝ) (p : State J) (h : J → ℝ) (pass : passes N P b β η p h) :
    linearPass N P b β η p := by
  have hcut := (feasible_iff hn P b p β (show η^2 < 2 by linarith)).mp ⟨h,pass⟩
  have hr : 0 ≤ radiusSq N β p := mul_nonneg (sq_nonneg _) (nonneg hn.posSemidef _)
  exact (le_mul_of_one_le_left hr (by linarith : 1 ≤ 2-η^2)).trans hcut

theorem linear_safe (cert : Certified N D P β)
    (b c : J → ℝ) (p : State J) (ok : valid D c p)
    (test : linearPass N P b β η p) :
    accepts N D b c p.1 (defect D p.1 p.2.1 (linearJump P p)) η := by
  rw [accepts, proposal_eq b c p _ ok, defect, linearJump, ← sub_mulVec]
  exact (cert _).trans test

/-- A scalar state with exact offline gap, for which the linear test passes
at equality and every increment fails the two-term test. -/
theorem strict_example :
    (1/16 : ℝ) ≤ (1/4)^2 * 1^2 ∧
    ∀ u : ℝ, (1/4)^2 * (1+u)^2 < 2*(u^2+1/16) := by
  constructor
  · norm_num
  · intro u
    nlinarith [sq_nonneg (31*u-1)]

open scoped Classical

def guarded (N D P : Matrix J J ℝ) (b c : J → ℝ) (β η : ℝ) (p : State J) :=
  if linearPass N P b β η p then center N P b p else proposal N D b c p.1 0

theorem guarded_spec (hn : N.PosDef) (cert : Certified N D P β)
    (b c : J → ℝ) (p : State J) (ok : valid D c p) (η : ℝ) :
    ∃ δ, accepts N D b c p.1 δ η ∧ guarded N D P b c β η p = proposal N D b c p.1 δ := by
  unfold guarded
  split
  · rename_i test
    exact ⟨_,linear_safe cert b c p ok test,(proposal_eq b c p (linearJump P p) ok).symm⟩
  · exact ⟨0, fallback hn D b c p.1 η, rfl⟩

theorem linear_stopping (hn : N.PosDef) (hd : D.PosSemidef) (hΛ : 1 ≤ Λ)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u) (cert : Certified N D P β)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b c z : J → ℝ) (hz : (N+D) *ᵥ z = b+c)
    (p : ℕ → State J) (v : ℕ → J → ℝ)
    (ok : ∀ n, valid D c (p n))
    (act : ∀ n, v n = guarded N D P b c β η (p n))
    (step : ∀ n, (p (n+1)).1 = (p n).1 - ω • v n) :
    Tendsto (fun n => Q (N+D) ((p n).1-z)) atTop (𝓝 0) ∧
    (∀ n, Q (N+D) ((p n).1-z) ≤ score N η (v n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n, score N η (v n) ≤ ε^2 := by
  have spec (n : ℕ) := guarded_spec hn cert b c (p n) (ok n) η
  let δ := fun n => Classical.choose (spec n)
  have check (n : ℕ) : accepts N D b c (p n).1 (δ n) η :=
    (Classical.choose_spec (spec n)).1
  have eq (n : ℕ) : v n = proposal N D b c (p n).1 (δ n) :=
    (act n).trans (Classical.choose_spec (spec n)).2
  have next (n : ℕ) : (p (n+1)).1 = Interface.step N D b c (p n).1 (δ n) ω := by
    rw [step, eq]
    rfl
  have lim := MatrixEnergy.converge hn hd hΛ upper hη hw hs b c z hz
    (fun n => (p n).1) δ check next
  refine ⟨lim,?_,?_⟩
  · intro n
    rw [eq]
    exact error_bound hn hd hη b c _ _ _ hz (check n)
  · intro ε hε
    have sl := score_limit hn hd upper hη hw hs b c z hz (fun n => (p n).1) δ check lim
    obtain ⟨i,hi⟩ := (sl.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))).exists
    exact ⟨i,by rw [eq]; exact le_of_lt hi⟩


namespace Example

abbrev IdMat := (1 : Matrix (Fin 1) (Fin 1) ℝ)
def col (x : ℝ) : Fin 1 → ℝ := fun _ => x
def tangent := (9/8 : ℝ) • IdMat
def predictor (x : ℝ) := x + x*(1-x)/8

theorem conditions :
    IdMat.PosDef ∧ Certified IdMat IdMat tangent (1/8) ∧
    (∀ u, Q (IdMat+IdMat) u ≤ 2*Q IdMat u) ∧
    (IdMat+IdMat) *ᵥ col (1/2) = col 1 + 0 ∧
    (1/2 : ℝ)*2 < 2*(1-1/4) := by
  refine ⟨Matrix.PosDef.one, ?_, ?_, ?_, by norm_num⟩
  · intro u
    simp [tangent, IdMat, Q, sub_mulVec, Matrix.smul_mulVec, dotProduct]
    apply le_of_eq
    ring
  · intro u
    simp only [Q, add_mulVec, dotProduct_add]
    exact le_of_eq (by ring)
  · funext i
    norm_num [IdMat, col, add_mulVec]

/-- Return the stop flag, trace, stored input and cumulative reference calls.
The scalar input a represents the exact pair (a, a) for this fixed D. -/
def trial (linear : Bool) (x a : ℝ) (calls : ℕ) : Bool × ℝ × ℝ × ℕ :=
  let p : State (Fin 1) := (col x, col a, col a)
  let h := col (predictor x - predictor a)
  let pass := if linear then linearPass IdMat tangent (col 1) (1/8) (1/4) p
              else passes IdMat tangent (col 1) (1/8) (1/4) p h
  let v := if linear then guarded IdMat IdMat tangent (col 1) 0 (1/8) (1/4) p
           else direction IdMat IdMat tangent (col 1) 0 (1/8) (1/4) p h
  let total := if pass then calls else calls + 1
  let stored := if pass then a else x
  if score IdMat (1/4) v ≤ (1/10)^2 then (true, x, stored, total)
  else (false, x - (1/2)*v 0, stored, total)

theorem more_calls :
    (∀ p h, passes IdMat tangent (col 1) (1/8) (1/4) p h →
      linearPass IdMat tangent (col 1) (1/8) (1/4) p) ∧
    trial false 1 0 0 = (false, 1/2, 0, 0) ∧
    trial false (1/2) 0 0 = (true, 1/2, 1/2, 1) ∧
    trial true 1 0 0 = (false, 7/16, 0, 0) ∧
    trial true (7/16) 0 0 = (false, 1/2, 7/16, 1) ∧
    trial true (1/2) (7/16) 1 = (true, 1/2, 1/2, 2) := by
  refine ⟨fun p h hp => implies_linear conditions.1 (by norm_num : (1/4 : ℝ)^2 ≤ 1)
    (col 1) p h hp, ?_⟩
  norm_num [trial, guarded, direction, linearPass, center, radiusSq,
    linearJump, passes, candidate, bound, proposal, Interface.reaction,
    score, Q, tangent, IdMat, col, predictor, Matrix.smul_mulVec, dotProduct,
    Fin.sum_univ_one]

end Example

end DDM.IncrementTest
