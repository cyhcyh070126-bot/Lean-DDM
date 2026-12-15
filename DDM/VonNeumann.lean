module

public import DDM.Projection
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section
/-! Alternating orthogonal projections in a real Hilbert space.
We group half-steps into pairs and work on B after the first full sweep.
See Bauschke et al. (2004), Theorem 3.1. No positive angle is assumed. -/
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace DDM.VonNeumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (A B : Submodule ℝ V) [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]

def step (x : V) : V := B.starProjection (A.starProjection x)

theorem member (x : V) : step A B x ∈ B :=
  B.starProjection_apply_mem _

theorem inner_keep (x y : V) (hy : y ∈ A) :
    inner ℝ (A.starProjection x) y = inner ℝ x y := by
  have h := A.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

theorem symmetric (x y : V) (hx : x ∈ B) (hy : y ∈ B) :
    inner ℝ (step A B x) y = inner ℝ (step A B y) x := by
  unfold step
  rw [inner_keep B _ _ hy, inner_keep B _ _ hx, real_inner_comm y,
      ← inner_keep A y _ (A.starProjection_apply_mem x), real_inner_comm,
      inner_keep A x _ (A.starProjection_apply_mem y), real_inner_comm]

theorem energy_le (x : V) : ‖step A B x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((B.norm_starProjection_apply_le _).trans
    (A.norm_starProjection_apply_le x)) 2

theorem adjacent (x : V) (hx : x ∈ B) : ‖step A B x‖ ^ 2 ≤ inner ℝ (step A B x) x := by
  unfold step
  rw [inner_keep B _ _ hx, real_inner_comm x,
      ← inner_keep A x _ (A.starProjection_apply_mem x), real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.norm_starProjection_apply_le _) 2

theorem inner_bound (j : ℕ) (x : V) (hx : x ∈ B) :
    ‖(step A B)^[j] x‖ ^ 2 ≤ inner ℝ ((step A B)^[j] x) x := by
  induction j using Nat.twoStepInduction generalizing x with
  | zero => simp
  | one => exact adjacent A B x hx
  | more j ih _ =>
    have h := ih (step A B x) (member A B x)
    rw [← Function.iterate_succ_apply] at h
    have hb : (step A B)^[j+1] x ∈ B := by
      rw [Function.iterate_succ_apply']
      exact member A B _
    rw [Function.iterate_succ_apply' _ (j+1), symmetric A B _ _ hb hx, real_inner_comm]
    exact (energy_le A B _).trans h

theorem distance_sq (x : V) {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    dist ((step A B)^[m] x) ((step A B)^[n] x) ^ 2 ≤
    ‖(step A B)^[n] x‖ ^ 2 - ‖(step A B)^[m] x‖ ^ 2 := by
  have hb : (step A B)^[n] x ∈ B := by
    cases n with
    | zero => exact False.elim (by omega)
    | succ k => rw [Function.iterate_succ_apply']; exact member A B _
  have h := inner_bound A B (m-n) _ hb
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm] at h
  rw [dist_eq_norm, norm_sub_sq_real]
  linarith only [h]

theorem cauchy (x : V) : CauchySeq (fun n : ℕ => (step A B)^[n] x) := by
  let E (n : ℕ) := ‖(step A B)^[n] x‖ ^ 2
  have ha : Antitone E := antitone_nat_of_succ_le fun n => by
    unfold E
    rw [Function.iterate_succ_apply']
    exact energy_le A B _
  have hb : BddBelow (Set.range E) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact sq_nonneg _⟩
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε he
  have ht := tendsto_atTop_ciInf ha hb
  have hl := ht.eventually (gt_mem_nhds (show (⨅ i, E i) < (⨅ i, E i) + ε ^ 2 from
    lt_add_of_pos_right _ (pow_pos he 2)))
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop 1).and hl).exists
  refine ⟨n, fun m hm => (sq_lt_sq₀ dist_nonneg he.le).mp ?_⟩
  apply lt_of_le_of_lt (distance_sq A B x hn hm)
  change E n - E m < ε ^ 2
  change E n < _ at h
  linarith only [h, ciInf_le hb m]

theorem fixed_mem (z : V) (h : step A B z = z) : z ∈ A ⊓ B := by
  have he := A.norm_sq_eq_add_norm_sq_starProjection z
  rw [Submodule.starProjection_orthogonal_val] at he
  have hq : ‖z‖ ^ 2 ≤ ‖A.starProjection z‖ ^ 2 := by
    calc
      _ = ‖step A B z‖ ^ 2 := by rw [h]
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (B.norm_starProjection_apply_le _) 2
  have hz : ‖z - A.starProjection z‖ ^ 2 = 0 := by
    linarith only [sq_nonneg ‖z - A.starProjection z‖, he, hq]
  have hm := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  exact ⟨Submodule.starProjection_eq_self_iff.mp hm.symm, h ▸ member A B z⟩

theorem invariant (x y : V) (hy : y ∈ A ⊓ B) (n : ℕ) :
    inner ℝ ((step A B)^[n] x) y = inner ℝ x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, inner_keep B _ _ hy.2, inner_keep A _ _ hy.1, ih]

theorem closed : IsClosed (A : Set V) := by
  have he : (A : Set V) = {x : V | A.starProjection x = x} :=
    Set.ext fun _ => Submodule.starProjection_eq_self_iff.symm
  rw [he]
  exact isClosed_eq A.starProjection.continuous continuous_id

variable [CompleteSpace V]

theorem projectable : (A ⊓ B).HasOrthogonalProjection := by
  have hc : IsClosed ((A ⊓ B : Submodule ℝ V) : Set V) := (closed A).inter (closed B)
  let : CompleteSpace ↥(A ⊓ B : Submodule ℝ V) := hc.completeSpace_coe
  infer_instance

attribute [local instance] projectable

theorem convergence (x : V) :
    Tendsto (fun n : ℕ => (step A B)^[n] x) atTop (𝓝 ((A ⊓ B).starProjection x)) ∧
    Tendsto (fun n : ℕ => A.starProjection ((step A B)^[n] x)) atTop
      (𝓝 ((A ⊓ B).starProjection x)) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchy A B x)
  have hp := (A.starProjection.continuous.tendsto z).comp hz
  have hstep := (B.starProjection.continuous.tendsto _).comp hp
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hz
  simp only [Function.iterate_succ_apply'] at hshift
  have hf : step A B z = z := tendsto_nhds_unique hstep hshift
  have hm := fixed_mem A B z hf
  have he : (A ⊓ B).starProjection x = z := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm ?_
    intro y hy
    have ht := hz.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
    simp only [invariant A B x y hy] at ht
    rw [inner_sub_left, sub_eq_zero]
    exact tendsto_nhds_unique tendsto_const_nhds ht
  rw [he]
  rw [Submodule.starProjection_eq_self_iff.mpr hm.1] at hp
  exact ⟨hz,hp⟩

theorem schwarz_limit (x : V) :
    Tendsto (fun n : ℕ => (Projection.sweep A B)^[n] x) atTop
      (𝓝 ((Aᗮ ⊓ Bᗮ).starProjection x)) := by
  have h : Projection.sweep A B = step Aᗮ Bᗮ := by
    funext y
    simp only [Projection.sweep, Projection.correct, step, Submodule.starProjection_orthogonal_val]
  rw [h]
  exact (convergence Aᗮ Bᗮ x).1

theorem schwarz_zero_iff :
    (∀ x : V, Tendsto (fun n : ℕ => (Projection.sweep A B)^[n] x) atTop (𝓝 0)) ↔
      Aᗮ ⊓ Bᗮ = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro z hz
    have he := tendsto_nhds_unique (schwarz_limit A B z) (h z)
    rw [Submodule.starProjection_eq_self_iff.mpr hz] at he
    exact he
  · intro h x
    have hm := (Aᗮ ⊓ Bᗮ).starProjection_apply_mem x
    have he : (Aᗮ ⊓ Bᗮ).starProjection x = 0 :=
      (show (Aᗮ ⊓ Bᗮ).starProjection x ∈ (⊥ : Submodule ℝ V) from
        (le_of_eq h) hm)
    rw [← he]
    exact schwarz_limit A B x

/-- The updated state y lies in x + A and minimizes the norm there. -/
def Best (A : Submodule ℝ V) (x y : V) : Prop :=
  y - x ∈ A ∧ ∀ v ∈ A, ‖y‖ ≤ ‖x + v‖

omit [CompleteSpace V] in
theorem splitting (x v : V) (hv : v ∈ A) :
    ‖x + v‖ ^ 2 = ‖Projection.correct A x‖ ^ 2 + ‖A.starProjection x + v‖ ^ 2 := by
  have h := A.starProjection_inner_eq_zero x _ (A.add_mem (A.starProjection_apply_mem x) hv)
  have he := norm_add_sq_real (x - A.starProjection x) (A.starProjection x + v)
  rw [h, mul_zero, add_zero, ← add_assoc, sub_add_cancel] at he
  exact he

omit [CompleteSpace V] in
theorem best_iff (x y : V) : Best A x y ↔ y = Projection.correct A x := by
  constructor
  · rintro ⟨hv, h⟩
    have hu := h _ (A.neg_mem (A.starProjection_apply_mem x))
    rw [← sub_eq_add_neg] at hu
    have he := splitting A x _ hv
    rw [add_sub_cancel] at he
    have hsq : ‖y‖^2 ≤ ‖Projection.correct A x‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h0 : ‖A.starProjection x + (y - x)‖ ^ 2 = 0 := by
      linarith only [he, hsq, sq_nonneg ‖A.starProjection x + (y - x)‖]
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    unfold Projection.correct
    rw [← add_sub_assoc, sub_eq_zero] at hz
    exact eq_sub_of_add_eq (by rw [add_comm]; exact hz)
  · rintro rfl
    refine ⟨?_, fun v hv => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
    · simpa only [Projection.correct, sub_right_comm, sub_self, zero_sub] using
        A.neg_mem (A.starProjection_apply_mem x)
    · rw [splitting A x v hv]
      exact le_add_of_nonneg_right (sq_nonneg _)

theorem minimizing_limit (x y : ℕ → V) (ha : ∀ n, Best A (x n) (y n))
    (hb : ∀ n, Best B (y n) (x (n+1))) :
    Tendsto x atTop (𝓝 ((Aᗮ ⊓ Bᗮ).starProjection (x 0))) ∧
    Tendsto y atTop (𝓝 ((Aᗮ ⊓ Bᗮ).starProjection (x 0))) := by
  have he (n : ℕ) : x n = (step Aᗮ Bᗮ)^[n] (x 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [(best_iff B _ _).mp (hb n), (best_iff A _ _).mp (ha n), ih,
        Function.iterate_succ_apply', step]
      simp only [Projection.correct, Submodule.starProjection_orthogonal_val]
  have hy (n : ℕ) : y n = Aᗮ.starProjection ((step Aᗮ Bᗮ)^[n] (x 0)) := by
    rw [(best_iff A _ _).mp (ha n), he n, Submodule.starProjection_orthogonal_val]
    rfl
  have h := convergence Aᗮ Bᗮ (x 0)
  exact ⟨h.1.congr' (Eventually.of_forall fun n => (he n).symm),
         h.2.congr' (Eventually.of_forall fun n => (hy n).symm)⟩

theorem schwarz_dense_iff :
    (∀ x : V, Tendsto (fun n : ℕ => (Projection.sweep A B)^[n] x) atTop (𝓝 0)) ↔
      (A ⊔ B).topologicalClosure = ⊤ := by
  rw [schwarz_zero_iff, Submodule.inf_orthogonal]
  constructor
  · intro h
    rw [← Submodule.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
  · intro h
    rw [← Submodule.orthogonal_closure, h, Submodule.top_orthogonal_eq_bot]

end DDM.VonNeumann
