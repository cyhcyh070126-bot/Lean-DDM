module

public import DDM.Robust
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section
/-! No diagonalization or symmetry assumption. Worst case over an entire
class of norm-Lipschitz errors, not the factor of an individual network. -/
open Filter Topology
noncomputable section
namespace DDM.Vector

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Lip (L : ℝ) (e : V → V) := ∀ x y, ‖e x - e y‖ ≤ L * ‖x-y‖

def perturbed (T : V →ₗ[ℝ] V) (g : ℝ) (e : V → V) (x : V) := T x - g • e x

def radial (L : ℝ) (u x : V) := -(L*‖x‖) • u

variable {g L r : ℝ} {T : V →ₗ[ℝ] V}

theorem radial_lip (hl : 0 ≤ L) {u : V} (hu : ‖u‖ = 1) :
    Lip L (radial L u) := by
  intro x y
  unfold radial
  rw [← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, neg_sub_neg,
    abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hl

theorem extremizer (T : V →ₗ[ℝ] V) (hl : 0 ≤ L) (hg : 0 ≤ g) (v : V) :
    ∃ e : V → V, Lip L e ∧ e 0 = 0 ∧
      ‖perturbed T g e v‖ = ‖T v‖ + g*L*‖v‖ := by
  by_cases hv : T v = 0
  · refine ⟨fun y => L • y, ?_, smul_zero _,
      by simp [perturbed, hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg,
        abs_of_nonneg hl, mul_assoc]⟩
    intro x y
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
  · have ht := norm_pos_iff.mpr hv
    let u := ‖T v‖⁻¹ • T v
    have hu : ‖u‖ = 1 := by
      rw [show u = ‖T v‖⁻¹ • T v from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne']
    have he : ‖T v‖ • u = T v := by
      unfold u
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    refine ⟨radial L u, radial_lip hl hu, by simp [radial], ?_⟩
    have eq : perturbed T g (radial L u) v = (‖T v‖ + g*L*‖v‖) • u := by
      rw [perturbed, radial, smul_smul, mul_neg, neg_smul, sub_neg_eq_add,
        add_smul, he, mul_assoc]
    rw [eq, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem sharp (T : V →ₗ[ℝ] V) (hl : 0 ≤ L) (hg : 0 ≤ g) (r : ℝ) :
    (∀ e, Lip L e → Lip r (perturbed T g e)) ↔
    ∀ v, ‖T v‖ + g*L*‖v‖ ≤ r*‖v‖ := by
  constructor
  · intro h v
    obtain ⟨e, he, hz, hw⟩ := extremizer T hl hg v
    have h0 : perturbed T g e 0 = 0 := by simp [perturbed,hz]
    simpa only [h0, sub_zero, hw] using h e he v 0
  · intro h e he x y
    have eq : perturbed T g e x - perturbed T g e y = T (x-y) - g • (e x-e y) := by
      rw [perturbed, perturbed, map_sub, smul_sub, sub_sub_sub_comm]
    rw [eq]
    refine (norm_sub_le _ _).trans (le_trans ?_ (h (x-y)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he x y) hg)

theorem anchored {e : V → V} (hl : 0 ≤ L) (hg : 0 ≤ g)
    (hr : 0 ≤ r) (h1 : r < 1) (he : Lip L e) (hz : e 0 = 0)
    (bound : ∀ v, ‖T v‖ + g*L*‖v‖ ≤ r*‖v‖) (x : V) :
    Tendsto (fun n : ℕ => ‖(perturbed T g e)^[n] x‖) atTop (𝓝 0) := by
  have h0 : perturbed T g e 0 = 0 := by simp [perturbed,hz]
  have step (v : V) : ‖perturbed T g e v‖ ≤ r*‖v‖ := by
    simpa only [h0, sub_zero] using (sharp T hl hg r).mpr bound e he v 0
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr h1).mul_const ‖x‖
  rw [zero_mul] at h
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ' r n, mul_assoc]
    exact (step _).trans (mul_le_mul_of_nonneg_left ih hr)

end DDM.Vector
