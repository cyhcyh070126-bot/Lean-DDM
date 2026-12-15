module

public import DDM.Stable
public import DDM.Error

@[expose] public section
/-! Finite additive Schwarz and ordered multiplicative sweeps. Constants
depend on the number of spaces. No claim of mesh-independent bounds. -/
open Filter Topology
noncomputable section
namespace DDM.Many
open DDM.Projection
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (P : I → Submodule ℝ V) [∀ i, (P i).HasOrthogonalProjection]

def Splitting (P : I → Submodule ℝ V) (s : Finset I) (C : ℝ) : Prop :=
  ∀ x : V, ∃ u : I → V, (∀ i ∈ s, u i ∈ P i) ∧ (∑ i ∈ s, u i) = x ∧
    (∑ i ∈ s, ‖u i‖^2) ≤ C * ‖x‖^2

def capture (s : Finset I) (x : V) := ∑ i ∈ s, ‖(P i).starProjection x‖^2

variable {C : ℝ} {s : Finset I}

theorem lower (hc : 0 < C) (hs : Splitting P s C) (x : V) :
    ‖x‖^2 ≤ C * capture P s x := by
  obtain ⟨u,hu,hx,hb⟩ := hs x
  have h := Finset.sum_le_sum (s := s) (fun i hi => local_bound (P i) x (u i) (hu i hi) hc.le)
  rw [← Finset.mul_sum, ← inner_sum, hx, real_inner_self_eq_norm_sq,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold capture
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [h,hb]

theorem sum_bound (hne : s.Nonempty) (f : I → V) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  let m : ℝ := s.card
  let y := ∑ i ∈ s, f i
  have hm : 0 < m := by unfold m; exact_mod_cast Finset.card_pos.mpr hne
  have h := Finset.sum_nonneg (s:=s) (fun i _ => sq_nonneg ‖y - m • f i‖)
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hm, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← inner_sum, Finset.sum_const, nsmul_eq_mul] at h
  change 0 ≤ m*‖y‖^2 - 2*(m*inner ℝ y y) + m^2*(∑ i ∈ s, ‖f i‖^2) at h
  rw [real_inner_self_eq_norm_sq] at h
  change ‖y‖^2 ≤ m * _
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [h]

def parallel (s : Finset I) (x : V) :=
  x - (s.card:ℝ)⁻¹ • (∑ i ∈ s, (P i).starProjection x)

theorem dot_sum (s : Finset I) (x : V) :
    inner ℝ x (∑ i ∈ s, (P i).starProjection x) = capture P s x := by
  rw [inner_sum, capture]
  apply Finset.sum_congr rfl
  intro i _
  have h := (P i).starProjection_inner_eq_zero x ((P i).starProjection x)
    (by rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _)
  rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h

theorem parallel_bound (hc : 0 < C) (hne : s.Nonempty) (hs : Splitting P s C) (x : V) :
    ‖parallel P s x‖^2 ≤ (1 - 1/(C*s.card))*‖x‖^2 := by
  have hm : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  have h := sum_bound hne (fun i => (P i).starProjection x)
  change ‖∑ i ∈ s, (P i).starProjection x‖^2 ≤ (s.card:ℝ) * capture P s x at h
  rw [parallel,norm_sub_sq_real,real_inner_smul_right,dot_sum,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm),mul_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hc.le,
    mul_le_mul_of_nonneg_left (lower P hc hs x) hm.le]

def sequential : List I → V → V
  | [], x => x
  | i::l, x => sequential l (correct (P i) x)

def dropEnergy (l : List I) (x : V) := ‖x‖^2 - ‖sequential P l x‖^2

theorem split_drop (i : I) (l : List I) (x : V) :
    dropEnergy P (i::l) x = ‖(P i).starProjection x‖^2 + dropEnergy P l (correct (P i) x) := by
  rw [dropEnergy, dropEnergy, sequential]
  linarith only [energy (P i) x]

theorem drop_nonneg (l : List I) (x : V) : 0 ≤ dropEnergy P l x := by
  induction l generalizing x with
  | nil => simp [dropEnergy,sequential]
  | cons i l ih =>
    rw [split_drop]
    exact add_nonneg (sq_nonneg _) (ih _)

theorem combine {p q n R : ℝ} (hn : 0 < n) (h : q^2 ≤ n*R) :
    (p+q)^2 ≤ (n+1)*(p^2+R) := by
  have cross : 2*p*q ≤ n*p^2+R := by
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith only [sq_nonneg (n*p-q), h]
  linarith only [cross,h]

theorem one_projection {i : I} {l : List I} (hi : i ∈ l) (x : V) :
    ‖(P i).starProjection x‖^2 ≤ (l.length:ℝ)*dropEnergy P l x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,split_drop]
    rcases List.mem_cons.mp hi with rfl|hi
    · have r := drop_nonneg P l (correct (P i) x)
      have n : (0:ℝ) ≤ l.length := Nat.cast_nonneg _
      exact (le_add_of_nonneg_right r).trans
        (le_mul_of_one_le_left (add_nonneg (sq_nonneg _) r) (by linarith))
    · let y := correct (P j) x
      have hn : (0:ℝ) < l.length := by
        exact_mod_cast List.length_pos_of_mem hi
      have h : ‖(P i).starProjection x‖ ≤ ‖(P j).starProjection x‖ + ‖(P i).starProjection y‖ := by
        calc
          _ = ‖(P i).starProjection ((P j).starProjection x) + (P i).starProjection y‖ := by
            rw [← map_add, show (P j).starProjection x + y = x by
              unfold y correct; exact add_sub_cancel _ _]
          _ ≤ _ := (norm_add_le _ _).trans
            (add_le_add ((P i).norm_starProjection_apply_le _) le_rfl)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (combine hn (ih hi y))


omit [InnerProductSpace ℝ V] in
theorem iteration {K : ℝ} (hK : 1 ≤ K) (f : V → V)
    (bound : ∀ x, ‖f x‖^2 ≤ (1-1/K)*‖x‖^2) (x : V) :
    Tendsto (fun n : ℕ => ‖f^[n] x‖^2) atTop (𝓝 0) := by
  have hp : 0 < K := by linarith
  have h₁ := one_div_pos.mpr hp
  have h₂ : 1/K ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  apply Error.exact_limit (q:=1-1/K) (by linarith) (by linarith) (fun _ => sq_nonneg _)
  intro n
  rw [Function.iterate_succ_apply']
  exact bound _

theorem parallel_limit (hc : 1 ≤ C) (hne : s.Nonempty) (hs : Splitting P s C) (x : V) :
    Tendsto (fun n : ℕ => ‖(parallel P s)^[n] x‖^2) atTop (𝓝 0) := by
  have hm : (1:ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact iteration (one_le_mul_of_one_le_of_one_le hc hm) _ (parallel_bound P (by linarith) hne hs) x

variable [DecidableEq I]

theorem sequential_bound {l : List I} (hc : 0 < C) (hne : l ≠ [])
    (hs : Splitting P l.toFinset C) (x : V) :
    ‖sequential P l x‖^2 ≤ (1 - 1/(C*l.toFinset.card*l.length))*‖x‖^2 := by
  have hk : (0:ℝ) < l.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hm : (0:ℝ) < l.toFinset.card := by
    exact_mod_cast Finset.card_pos.mpr (show l.toFinset.Nonempty by
      cases l with
      | nil => contradiction
      | cons i l => exact ⟨i,List.mem_toFinset.mpr (by simp)⟩)
  have cap : capture P l.toFinset x ≤
      (l.toFinset.card:ℝ) * (l.length * dropEnergy P l x) := by
    have h := Finset.sum_le_sum (s:=l.toFinset)
      (fun i hi => one_projection P (i:=i) (l:=l) (List.mem_toFinset.mp hi) x)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have h := (lower P hc hs x).trans (mul_le_mul_of_nonneg_left cap hc.le)
  rw [sub_mul, one_mul, one_div, le_sub_comm, inv_mul_le_iff₀ (by positivity)]
  unfold dropEnergy at h
  linarith only [h]

theorem sequential_limit {l : List I} (hc : 1 ≤ C) (hne : l ≠ [])
    (hs : Splitting P l.toFinset C) (x : V) :
    Tendsto (fun n : ℕ => ‖(sequential P l)^[n] x‖^2) atTop (𝓝 0) := by
  have hk : (1:ℝ) ≤ l.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hm : (1:ℝ) ≤ l.toFinset.card := by
    exact_mod_cast Finset.card_pos.mpr (show l.toFinset.Nonempty by
      cases l with
      | nil => contradiction
      | cons i l => exact ⟨i,List.mem_toFinset.mpr (by simp)⟩)
  have hK := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hm) hk
  exact iteration hK _ (sequential_bound P (by linarith) hne hs) x

end DDM.Many
