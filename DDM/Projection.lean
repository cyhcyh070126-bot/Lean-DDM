module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A weak equation, Galerkin orthogonality, and a two-subspace Schwarz estimate.
The ambient inner product is the chosen energy inner product in the projection results.
The general bounded coercive form need not be symmetric. -/
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace DDM.Projection
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem weak_solution [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (ha : IsCoercive a) (f : V) : ∃! u : V, ∀ v : V, a u v = inner ℝ f v := by
  refine ⟨ha.continuousLinearEquivOfBilin.symm f, ?_, ?_⟩
  · intro v
    rw [← ha.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply]
  · intro y hy
    apply ha.continuousLinearEquivOfBilin.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (ha.unique_continuousLinearEquivOfBilin (fun v => (hy v).symm)).symm

theorem galerkin (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V → ℝ) (W : Submodule ℝ V)
    {u w : V} (hu : ∀ v, a u v = f v) (hw : ∀ v ∈ W, a w v = f v) :
    ∀ v ∈ W, a (u - w) v = 0 := by
  intro v hv
  rw [map_sub, sub_apply, hu, hw v hv, sub_self]

theorem cea (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V → ℝ) (W : Submodule ℝ V)
    {u w : V} (hu : ∀ v, a u v = f v) (hw : ∀ v ∈ W, a w v = f v) (hm : w ∈ W)
    {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (coercive : ∀ x, α * ‖x‖ * ‖x‖ ≤ a x x)
    (bounded : ∀ x y, a x y ≤ M * ‖x‖ * ‖y‖)
    (v : V) (hv : v ∈ W) : ‖u - w‖ ≤ M / α * ‖u - v‖ := by
  have orth := galerkin a f W hu hw (v - w) (W.sub_mem hv hm)
  have eq : a (u-w) (u-w) = a (u-w) (u-v) := by
    calc
      _ = a (u-w) ((u-v)+(v-w)) := by rw [sub_add_sub_cancel]
      _ = _ := by rw [map_add, orth, add_zero]
  have he := coercive (u-w)
  rw [eq] at he
  have hi := he.trans (bounded (u-w) (u-v))
  rcases (norm_nonneg (u-w)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (div_nonneg hM hα.le) (norm_nonneg _)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    apply (mul_le_mul_iff_left₀ h).mp
    convert hi using 1 <;> ring

variable (P Q : Submodule ℝ V) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

def correct (P : Submodule ℝ V) [P.HasOrthogonalProjection] (x : V) :=
  x - P.starProjection x

def sweep (x : V) := correct Q (correct P x)

theorem energy (x : V) :
    ‖x‖ ^ 2 = ‖P.starProjection x‖ ^ 2 + ‖correct P x‖ ^ 2 := by
  simpa only [Submodule.starProjection_orthogonal_val, correct] using
    P.norm_sq_eq_add_norm_sq_starProjection x

theorem sweep_energy (x : V) :
    ‖sweep P Q x‖^2 + ‖P.starProjection x‖^2 + ‖Q.starProjection (correct P x)‖^2 =
      ‖x‖^2 := by
  unfold sweep
  linarith only [energy P x, energy Q (correct P x)]

theorem captured (x : V) :
    ‖P.starProjection x‖^2 + ‖Q.starProjection x‖^2 ≤
    3*(‖P.starProjection x‖^2 + ‖Q.starProjection (correct P x)‖^2) := by
  have h : ‖Q.starProjection x‖ ≤ ‖Q.starProjection (correct P x)‖ + ‖P.starProjection x‖ := by
    calc
      _ = ‖Q.starProjection (correct P x) + Q.starProjection (P.starProjection x)‖ := by
        rw [← map_add, correct, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add le_rfl (Q.norm_starProjection_apply_le _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hs, sq_nonneg (‖P.starProjection x‖ - ‖Q.starProjection (correct P x)‖),
    sq_nonneg ‖Q.starProjection (correct P x)‖]

theorem contract {c : ℝ} (lower : ∀ x, c * ‖x‖^2 ≤
    ‖P.starProjection x‖^2 + ‖Q.starProjection x‖^2) (x : V) :
    ‖sweep P Q x‖^2 ≤ (1 - c/3)*‖x‖^2 := by
  linarith only [sweep_energy P Q x, captured P Q x, lower x]

theorem geometric {c : ℝ} (hc : c ≤ 3) (lower : ∀ x, c * ‖x‖^2 ≤
    ‖P.starProjection x‖^2 + ‖Q.starProjection x‖^2) (x : V) (n : ℕ) :
    ‖(sweep P Q)^[n] x‖^2 ≤ (1-c/3)^n * ‖x‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ' (1-c/3) n, mul_assoc]
    exact (contract P Q lower _).trans (mul_le_mul_of_nonneg_left ih (by linarith))

theorem converge {c : ℝ} (hp : 0 < c) (hc : c ≤ 3) (lower : ∀ x, c * ‖x‖^2 ≤
    ‖P.starProjection x‖^2 + ‖Q.starProjection x‖^2) (x : V) :
    Tendsto (fun n : ℕ => ‖(sweep P Q)^[n] x‖^2) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1-c/3 by linarith) (by linarith)).mul_const (‖x‖^2)
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => sq_nonneg _) (geometric P Q hc lower x) h

end DDM.Projection
