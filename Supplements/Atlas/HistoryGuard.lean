module

public import DDM.Refresh

@[expose] public section
/-! Exact reaction samples for a fixed linear subdomain.
The shadow defect is used only in the analysis. -/
open Matrix Filter Topology
noncomputable section
namespace DDM.HistoryGuard
open DDM.MatrixEnergy DDM.Refresh

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {N D P : Matrix J J ℝ} {β η ω Λ : ℝ}

/-- The stored columns are actions of D before subtracting the load. -/
def sample (x c : J → ℝ) (s : Finset ℕ) (w y : ℕ → J → ℝ)
    (θ : ℕ → ℝ) : State J :=
  (x, ∑ i ∈ s, θ i • w i, (∑ i ∈ s, θ i • y i) - c)

omit [DecidableEq J] in
theorem sample_valid (x c : J → ℝ) (s : Finset ℕ) (w y : ℕ → J → ℝ)
    (θ : ℕ → ℝ) (data : ∀ i ∈ s, y i = D *ᵥ w i) :
    valid D c (sample x c s w y θ) := by
  change (∑ i ∈ s, θ i • y i) - c = D *ᵥ (∑ i ∈ s, θ i • w i) - c
  rw [mulVec_sum]
  exact congrArg (fun r => r - c) (Finset.sum_congr rfl fun i hi => by
    rw [data i hi, mulVec_smul])

open scoped Classical

/-- Only the rejected branch evaluates the reference action at the current trace. -/
def direction (N D P : Matrix J J ℝ) (b c : J → ℝ) (β η : ℝ)
    (p : State J) (h : J → ℝ) :=
  if passes N P b β η p h then candidate N b p h else proposal N D b c p.1 0

theorem direction_eq (b c : J → ℝ) (p : State J) (h : J → ℝ) (ok : valid D c p) :
    direction N D P b c β η p h =
      proposal N D b c p.1 (shadow N D P b β η p h) := by
  unfold direction shadow
  split
  · exact (proposal_eq b c p h ok).symm
  · rfl

theorem on_span (hn : N.PosDef) (P : Matrix J J ℝ) (b : J → ℝ)
    (β η : ℝ) (p : State J) (hx : p.1 = p.2.1) :
    passes N P b β η p 0 := by
  have h : 0 ≤ η^2 * Q N (candidate N b p 0) :=
    mul_nonneg (sq_nonneg _) (nonneg hn.posSemidef _)
  unfold passes
  suffices bound N P β p.1 p.2.1 0 = 0 by rw [this]; exact h
  simp [bound, hx, Q]

/-- The score uses the actual proposed or fallback correction, before relaxation. -/
def score (N : Matrix J J ℝ) (η : ℝ) (v : J → ℝ) := (1+η)^2 * Q N v

theorem error_bound (hn : N.PosDef) (hd : D.PosSemidef) (hη : 0 ≤ η)
    (b c x z δ : J → ℝ) (hz : (N+D) *ᵥ z = b+c)
    (ok : accepts N D b c x δ η) :
    Q (N+D) (x-z) ≤ score N η (proposal N D b c x δ) :=
  MatrixEnergy.compare hn hd hη ok (correction hn b c x z δ hz)

omit [DecidableEq J] in
/-- Quantitative decrease, retaining the size of the correction. -/
theorem decrease (hn : N.PosDef) (hd : D.PosSemidef)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u)
    (hη : 0 ≤ η) (hw : 0 < ω) {e t v : J → ℝ}
    (check : Q N t ≤ η^2 * Q N v) (link : N *ᵥ (v-t) = (N+D) *ᵥ e) :
    Q (N+D) (e - ω • v) + ω*(2*(1-η)-ω*Λ)*Q N v ≤ Q (N+D) e := by
  have hcross : (1-η)*Q N v ≤ v ⬝ᵥ ((N+D) *ᵥ e) := by
    rw [← link, mulVec_sub, dotProduct_sub]
    change (1-η)*Q N v ≤ Q N v - _
    linarith only [(abs_le.mp (relative hn hη check)).2]
  rw [expand (hn.add_posSemidef hd)]
  linarith only [mul_le_mul_of_nonneg_left hcross hw.le,
    mul_le_mul_of_nonneg_left (upper v) (sq_nonneg ω)]

theorem score_limit (hn : N.PosDef) (hd : D.PosSemidef)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b c z : J → ℝ) (hz : (N+D) *ᵥ z = b+c)
    (x δ : ℕ → J → ℝ) (ok : ∀ n, accepts N D b c (x n) (δ n) η)
    (lim : Tendsto (fun n => Q (N+D) (x n-z)) atTop (𝓝 0)) :
    Tendsto (fun n => score N η (proposal N D b c (x n) (δ n))) atTop (𝓝 0) := by
  let k := ω*(2*(1-η)-ω*Λ)
  have hk : 0 < k := mul_pos hw (sub_pos.mpr hs)
  have hl : Tendsto (fun n => (1+η)^2 * (Q (N+D) (x n-z) / k)) atTop (𝓝 0) := by
    simpa using (lim.div_const k).const_mul ((1+η)^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl ?_ ?_
  · intro n
    exact mul_nonneg (sq_nonneg _) (nonneg hn.posSemidef _)
  · intro n
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (le_div_iff₀ hk).mpr
    have h := decrease hn hd upper hη hw (ok n) (correction hn b c (x n) z (δ n) hz)
    rw [mul_comm]
    exact (le_add_of_nonneg_left (nonneg (hn.add_posSemidef hd).posSemidef _)).trans h

/-- A trajectory may change its sample set, coefficients and prediction at
each step. The score is evaluated at the trace returned by the stopping test. -/
theorem converges_and_stops (hn : N.PosDef) (hd : D.PosSemidef) (hΛ : 1 ≤ Λ)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u) (cert : Certified N D P β)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b c z : J → ℝ) (hz : (N+D) *ᵥ z = b+c)
    (x v h : ℕ → J → ℝ) (s : ℕ → Finset ℕ)
    (w y : ℕ → ℕ → J → ℝ) (θ : ℕ → ℕ → ℝ)
    (data : ∀ n, ∀ i ∈ s n, y n i = D *ᵥ w n i)
    (act : ∀ n, v n = direction N D P b c β η
      (sample (x n) c (s n) (w n) (y n) (θ n)) (h n))
    (step : ∀ n, x (n+1) = x n - ω • v n) :
    Tendsto (fun n => Q (N+D) (x n-z)) atTop (𝓝 0) ∧
    Tendsto (fun n => score N η (v n)) atTop (𝓝 0) ∧
    (∀ n, Q (N+D) (x n-z) ≤ score N η (v n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n, (∀ j < n, ε^2 < score N η (v j)) ∧
      score N η (v n) ≤ ε^2 ∧ Q (N+D) (x n-z) ≤ ε^2 := by
  let p := fun n => sample (x n) c (s n) (w n) (y n) (θ n)
  let δ := fun n => shadow N D P b β η (p n) (h n)
  have validAt (n : ℕ) : valid D c (p n) :=
    sample_valid (x n) c _ _ _ _ (data n)
  have eq (n : ℕ) : v n = proposal N D b c (x n) (δ n) :=
    (act n).trans (direction_eq b c (p n) (h n) (validAt n))
  have ok (n : ℕ) : accepts N D b c (x n) (δ n) η :=
    (transition hn cert b c η ω (p n) (h n) (validAt n)).2.1
  have next (n : ℕ) : x (n+1) = Interface.step N D b c (x n) (δ n) ω := by
    rw [step, eq]
    rfl
  have lim := MatrixEnergy.converge hn hd hΛ upper hη hw hs b c z hz x δ ok next
  have sl : Tendsto (fun n => score N η (v n)) atTop (𝓝 0) := by
    simp_rw [eq]
    exact score_limit hn hd upper hη hw hs b c z hz x δ ok lim
  have boundAt (n : ℕ) : Q (N+D) (x n-z) ≤ score N η (v n) := by
    rw [eq]
    exact error_bound hn hd hη b c _ _ _ hz (ok n)
  refine ⟨lim, sl, boundAt, ?_⟩
  intro ε hε
  have hit : ∃ n, score N η (v n) ≤ ε^2 := by
    obtain ⟨i,hi⟩ := (sl.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))).exists
    exact ⟨i, le_of_lt hi⟩
  refine ⟨Nat.find hit, ?_, Nat.find_spec hit, (boundAt _).trans (Nat.find_spec hit)⟩
  exact fun j hj => lt_of_not_ge (Nat.find_min hit hj)

end DDM.HistoryGuard
