module

public import NonlinearLift

@[expose] public section
open Filter Topology
noncomputable section
namespace DDM.SmallLoad
open NonlinearLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem excess_bound {r d a : ℝ} (hr : 0 < r) (hd : r ≤ d) (s : ℝ) (ha : s^2 ≤ a^2) :
    |excess d s| ≤ (a^2/r^2) * |s| := by
  have hs : 0 < d := hr.trans_le hd
  have h : s^2 / (d^2+s^2) ≤ a^2/r^2 := by
    have hb : r^2 ≤ d^2+s^2 :=
      le_add_of_le_of_nonneg (pow_le_pow_left₀ hr.le hd 2) (sq_nonneg s)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul ha hb (sq_nonneg _) (sq_nonneg _)
  have he : excess d s = (s^2/(d^2+s^2))*s := by
    rw [excess, pow_succ, div_mul_eq_mul_div]
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2/(d^2+s^2))]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg s)

theorem cubic (G : E →ₗ[ℝ] (ι → ℝ)) (B : (ι → ℝ) →ₗ[ℝ] E)
    (hg : ∀ x, ∑ i, (G x i)^2 ≤ ‖x‖^2)
    (hb : ∀ y, ‖B y‖^2 ≤ ∑ i, (y i)^2)
    {r : ℝ} (hr : 0 < r) {d : ι → ℝ} (hd : ∀ i, r ≤ d i)
    {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ‖material G B d c x‖ ≤ (c/r^2)*‖x‖^3 := by
  let y := fun i => excess (d i) (G x i)
  let a := ‖x‖^2/r^2
  have each (i : ι) : (y i)^2 ≤ a^2 * (G x i)^2 := by
    have hi : (G x i)^2 ≤ ‖x‖^2 := by
      refine le_trans ?_ (hg x)
      exact Finset.single_le_sum (f := fun j => (G x j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h : |y i| ≤ a*|G x i| := excess_bound hr (hd i) _ hi
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hn : ‖B y‖ ≤ a*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ a*‖x‖ by unfold a;positivity)).mp
    calc
      _ ≤ ∑ i, (y i)^2 := hb y
      _ ≤ ∑ i, a^2*(G x i)^2 := Finset.sum_le_sum (fun i _ => each i)
      _ ≤ _ := by
        rw [← Finset.mul_sum,mul_pow]
        exact mul_le_mul_of_nonneg_left (hg _) (sq_nonneg _)
  rw [material,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hn hc).trans_eq (by unfold a;ring)

variable (P : Submodule ℝ E) [P.HasOrthogonalProjection]

theorem local_bound {T : E → E} {L : ℝ} (law : controlled T L)
    {x w f : E} (trace : P.starProjection w = x) (load : P.starProjection f = f)
    (balance : Projection.correct P (NonlinearLift.residual T f w) = 0) :
    (1-L)*‖w-x‖ ≤ ‖T x‖ := by
  have eq : w-x = -Projection.correct P (T w) := by
    unfold Projection.correct NonlinearLift.residual at balance
    rw [map_sub,map_add,trace,load] at balance
    unfold Projection.correct
    rw [← add_eq_zero_iff_eq_neg]
    convert balance using 1
    abel
  have h : ‖w-x‖ ≤ ‖T w‖ := by
    rw [eq,norm_neg,Projection.correct,← Submodule.starProjection_orthogonal_val]
    exact Pᗮ.norm_starProjection_apply_le _
  linarith only [h,norm_sub_norm_le (T w) (T x),(law w x).2]

theorem interior_cubic (G : E →ₗ[ℝ] (ι → ℝ)) (B : (ι → ℝ) →ₗ[ℝ] E)
    (work : ∀ x y, inner ℝ x (B y) = ∑ i, G x i * y i)
    (hg : ∀ x, ∑ i, (G x i)^2 ≤ ‖x‖^2)
    (hb : ∀ y, ‖B y‖^2 ≤ ∑ i, (y i)^2)
    {r : ℝ} (hr : 0 < r) {d : ι → ℝ} (hd : ∀ i, r ≤ d i)
    {c : ℝ} (hc : 0 ≤ c) (small : c*(9/8) < 1)
    {x w f : E} (trace : P.starProjection w = x) (load : P.starProjection f = f)
    (balance : Projection.correct P (NonlinearLift.residual (material G B d c) f w) = 0) :
    ‖w-x‖ ≤ (c/r^2)/(1-c*(9/8))*‖x‖^3 := by
  have law := material_control G B work hg hb (fun i => hr.trans_le (hd i)) hc
  have bound := (local_bound P law trace load balance).trans (cubic G B hg hb hr hd hc x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr small),mul_comm ‖w-x‖]
  exact bound

theorem load_cubic (G : E →ₗ[ℝ] (ι → ℝ)) (B : (ι → ℝ) →ₗ[ℝ] E)
    (work : ∀ x y, inner ℝ x (B y) = ∑ i, G x i * y i)
    (hg : ∀ x, ∑ i, (G x i)^2 ≤ ‖x‖^2)
    (hb : ∀ y, ‖B y‖^2 ≤ ∑ i, (y i)^2)
    {r : ℝ} (hr : 0 < r) {d : ι → ℝ} (hd : ∀ i, r ≤ d i)
    {c : ℝ} (hc : 0 ≤ c)
    {z f : E} (root : NonlinearLift.residual (material G B d c) f z = 0) :
    ‖z-f‖ ≤ (c/r^2)*‖f‖^3 := by
  have law := material_control G B work hg hb (fun i => hr.trans_le (hd i)) hc
  have h := (residual_bounds law f 0 z root).1
  have hz : material G B d c 0 = 0 := by
    have eq : (fun i => excess (d i) (G 0 i)) = 0 := by
      funext i
      simp [excess]
    rw [material, eq,map_zero,smul_zero]
  rw [zero_sub,norm_neg,NonlinearLift.residual,hz,add_zero,zero_sub,norm_neg] at h
  have eq : z-f = -material G B d c z := by
    unfold NonlinearLift.residual at root
    rw [← sub_eq_zero.mp root]
    abel
  rw [eq,norm_neg]
  exact (cubic G B hg hb hr hd hc z).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 3) (by positivity))

end DDM.SmallLoad
