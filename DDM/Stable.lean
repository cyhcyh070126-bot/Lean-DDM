module

public import DDM.Projection
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Two subspaces. A stable decomposition gives both additive and
sequential convergence estimates in the ambient energy inner product. -/
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace DDM.Projection
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (P Q : Submodule ℝ V) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

def Stable (P Q : Submodule ℝ V) (C : ℝ) : Prop :=
  ∀ x : V, ∃ u ∈ P, ∃ v ∈ Q, u + v = x ∧ ‖u‖^2 + ‖v‖^2 ≤ C * ‖x‖^2

theorem local_bound (x u : V) (hu : u ∈ P) {C : ℝ} (hc : 0 ≤ C) :
    2*C*inner ℝ x u ≤ C^2 * ‖P.starProjection x‖^2 + ‖u‖^2 := by
  have h := P.starProjection_inner_eq_zero x u hu
  rw [inner_sub_left, sub_eq_zero] at h
  have hn := sq_nonneg ‖C • P.starProjection x - u‖
  rw [norm_sub_sq_real, real_inner_smul_left, ← h, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc, mul_pow] at hn
  linarith only [hn]

theorem lower_of_stable {C : ℝ} (hc : 0 < C) (hs : Stable P Q C) (x : V) :
    1/C * ‖x‖^2 ≤ ‖P.starProjection x‖^2 + ‖Q.starProjection x‖^2 := by
  obtain ⟨u,hu,v,hv,he,hb⟩ := hs x
  have h := add_le_add (local_bound P x u hu hc.le) (local_bound Q x v hv hc.le)
  rw [← mul_add, ← inner_add_right, he, real_inner_self_eq_norm_sq] at h
  rw [one_div, inv_mul_le_iff₀ hc]
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [h, hb]

def additive (x : V) := (1/2 : ℝ) • (correct P x + correct Q x)

theorem additive_contract {C : ℝ} (hc : 0 < C) (hs : Stable P Q C) (x : V) :
    ‖additive P Q x‖^2 ≤ (1-(1/C)/2)*‖x‖^2 := by
  rw [additive, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      mul_pow]
  linarith only [parallelogram_law_with_norm ℝ (correct P x) (correct Q x),
    sq_nonneg ‖correct P x - correct Q x‖, energy P x, energy Q x, lower_of_stable P Q hc hs x]

theorem additive_converge {C : ℝ} (hc : 1 ≤ C) (hs : Stable P Q C) (x : V) :
    Tendsto (fun n : ℕ => ‖(additive P Q)^[n] x‖^2) atTop (𝓝 0) := by
  have hp : 0 < C := by linarith
  have h₁ : 0 < 1/C := one_div_pos.mpr hp
  have h₂ : 1/C ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  let q := 1-(1/C)/2
  have hq : 0 ≤ q := by unfold q; linarith
  have bound (n : ℕ) : ‖(additive P Q)^[n] x‖^2 ≤ q^n * ‖x‖^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ' q n, mul_assoc]
      exact (additive_contract P Q hp hs _).trans (mul_le_mul_of_nonneg_left ih hq)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq
    (by unfold q; linarith)).mul_const (‖x‖^2)
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => sq_nonneg _) bound h

theorem sweep_converge {C : ℝ} (hc : 1 ≤ C) (hs : Stable P Q C) (x : V) :
    Tendsto (fun n : ℕ => ‖(sweep P Q)^[n] x‖^2) atTop (𝓝 0) := by
  have hp : 0 < C := by linarith
  apply converge P Q (one_div_pos.mpr hp) _ (lower_of_stable P Q hp hs) x
  exact (div_le_iff₀ hp).mpr (by linarith)

end DDM.Projection
