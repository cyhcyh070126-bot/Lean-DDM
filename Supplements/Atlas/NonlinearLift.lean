module

public import DDM

@[expose] public section
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace DDM.NonlinearLift

/-- Smooth scalar excess stress. The linear part lives in the reference energy. -/
def excess (d s : ℝ) := s^3 / (d^2+s^2)

theorem sector {d : ℝ} (hd : 0 < d) (s t : ℝ) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ 9/8 ∧ excess d s - excess d t = m*(s-t) := by
  have a : 0 < d^2+s^2 := by positivity
  have b : 0 < d^2+t^2 := by positivity
  refine ⟨(s^2*t^2+d^2*(s^2+s*t+t^2))/((d^2+s^2)*(d^2+t^2)), ?_, ?_, ?_⟩
  · have h : 0 ≤ s^2+s*t+t^2 := by nlinarith [sq_nonneg (s+t),sq_nonneg s,sq_nonneg t]
    exact div_nonneg (add_nonneg (by positivity) (mul_nonneg (sq_nonneg d) h)) (mul_pos a b).le
  · rw [div_le_iff₀ (mul_pos a b)]
    linarith only [sq_nonneg (s*t-3*d^2), mul_nonneg (sq_nonneg d) (sq_nonneg (s-t))]
  · unfold excess
    field_simp
    ring

theorem component {d : ℝ} (hd : 0 < d) (s t : ℝ) :
    0 ≤ (s-t)*(excess d s-excess d t) ∧
    (excess d s-excess d t)^2 ≤ (9/8 : ℝ)^2*(s-t)^2 := by
  obtain ⟨m,hm,hu,he⟩ := sector hd s t
  rw [he,mul_pow]
  exact ⟨by rw [← mul_assoc,mul_comm (s-t),mul_assoc,← sq]; positivity,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hu 2) (sq_nonneg _)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

def material (G : E →ₗ[ℝ] (ι → ℝ)) (B : (ι → ℝ) →ₗ[ℝ] E) (d : ι → ℝ)
    (c : ℝ) (u : E) : E := c • B (fun i => excess (d i) (G u i))

def controlled (T : E → E) (L : ℝ) : Prop :=
  ∀ u v, 0 ≤ ⟪u-v,T u-T v⟫ ∧ ‖T u-T v‖ ≤ L * ‖u-v‖

/-- The strain extraction and assembly are adjoints in the reference energy.
Both operator bounds refer to the scaled component coordinates. -/
theorem material_control (G : E →ₗ[ℝ] (ι → ℝ)) (B : (ι → ℝ) →ₗ[ℝ] E)
    (work : ∀ x y, ⟪x,B y⟫ = ∑ i, G x i * y i)
    (hg : ∀ x, ∑ i, (G x i)^2 ≤ ‖x‖^2)
    (hb : ∀ y, ‖B y‖^2 ≤ ∑ i, (y i)^2)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 ≤ c) :
    controlled (material G B d c) (c*(9/8)) := by
  intro u v
  let w := fun i => excess (d i) (G u i) - excess (d i) (G v i)
  have eq : material G B d c u - material G B d c v = c • B w := by
    unfold material
    rw [← smul_sub, ← map_sub]
    rfl
  rw [eq]
  constructor
  · rw [real_inner_smul_right, work, map_sub]
    exact mul_nonneg hc (Finset.sum_nonneg fun i _ => (component (hd i) (G u i) (G v i)).1)
  · have h : ‖B w‖^2 ≤ ((9/8 : ℝ)*‖u-v‖)^2 := by
      calc
        _ ≤ ∑ i, (w i)^2 := hb _
        _ ≤ ∑ i, (9/8 : ℝ)^2 * (G (u-v) i)^2 := by
          rw [map_sub]
          exact Finset.sum_le_sum fun i _ => (component (hd i) (G u i) (G v i)).2
        _ ≤ _ := by
          rw [← Finset.mul_sum, mul_pow]
          exact mul_le_mul_of_nonneg_left (hg _) (sq_nonneg _)
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h) hc

variable {T : E → E} {L η : ℝ}

def residual (T : E → E) (f u : E) := u + T u - f

theorem residual_bounds (law : controlled T L) (f u z : E) (root : residual T f z = 0) :
    ‖u-z‖ ≤ ‖residual T f u‖ ∧ ‖residual T f u‖ ≤ (1+L)*‖u-z‖ := by
  have h : residual T f u = (u-z)+(T u-T z) := by
    unfold residual at *
    rw [← sub_eq_zero.mp root]
    abel
  rw [h]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real]
    linarith only [(law u z).1,sq_nonneg ‖T u-T z‖]
  · rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (law u z).2)

variable (P : Submodule ℝ E) [P.HasOrthogonalProjection]

def admissible (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (η : ℝ) (r : E) := ‖Projection.correct P r‖ ≤ η*‖r‖

theorem idempotent (u : E) :
    P.starProjection (P.starProjection u) = P.starProjection u :=
  Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem u)

theorem split_trace (e r : E) :
    ‖e-P.starProjection r‖^2 =
      ‖P.starProjection e-P.starProjection r‖^2 + ‖Projection.correct P e‖^2 := by
  have h := Projection.energy P (e-P.starProjection r)
  unfold Projection.correct at *
  rw [map_sub,idempotent,sub_sub_sub_cancel_right] at h
  exact h

def factor (L η : ℝ) := L+η*(1+L)

theorem decrease (law : controlled T L) (hη : 0 ≤ η) (f z u v : E)
    (root : residual T f z = 0)
    (ok : admissible P η (residual T f u))
    (step : P.starProjection v = P.starProjection u-P.starProjection (residual T f u)) :
    ‖P.starProjection (v-z)‖^2 + (1-(factor L η)^2)*‖u-z‖^2 ≤
      ‖P.starProjection (u-z)‖^2 := by
  have eq : u-z-P.starProjection (residual T f u) =
      -(T u-T z) + Projection.correct P (residual T f u) := by
    unfold Projection.correct residual
    unfold residual at root
    rw [← sub_eq_zero.mp root]
    abel
  have h : ‖u-z-P.starProjection (residual T f u)‖ ≤ factor L η * ‖u-z‖ := by
    rw [eq, factor,add_mul,mul_assoc]
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    exact add_le_add (law u z).2 (ok.trans (mul_le_mul_of_nonneg_left
      (residual_bounds law f u z root).2 hη))
  have a := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [split_trace, mul_pow] at a
  have link : P.starProjection (v-z) =
      P.starProjection (u-z) - P.starProjection (residual T f u) := by
    rw [map_sub,map_sub,step]
    abel
  rw [link]
  linarith only [a, Projection.energy P (u-z)]

omit [InnerProductSpace ℝ E] in
theorem fixed [CompleteSpace E] (F : E → E) (hL : 0 ≤ L) (small : L < 1)
    (lip : ∀ x y, ‖F x-F y‖ ≤ L*‖x-y‖) : ∃ x, F x = x := by
  let a := fun n : ℕ => F^[n] (0 : E)
  have shift (n : ℕ) : a (n+1) = F (a n) := Function.iterate_succ_apply' _ _ _
  have hd (n : ℕ) : dist (a n) (a (n+1)) ≤ dist (a 0) (a 1) * L^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [dist_eq_norm] at ih
      rw [dist_eq_norm,shift (n+1),shift n]
      refine (lip _ _).trans ?_
      rw [← shift n]
      exact (mul_le_mul_of_nonneg_left ih hL).trans_eq (by rw [pow_succ];ring)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric L _ small hd)
  have cont : Continuous F := by
    apply LipschitzWith.continuous (K := ⟨L,hL⟩)
    exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact lip x y
  have hf : Tendsto (fun n => F (a n)) atTop (𝓝 (F x)) := (cont.tendsto x).comp hx
  simp_rw [← shift] at hf
  exact ⟨x,tendsto_nhds_unique hf (hx.comp (tendsto_add_atTop_nat 1))⟩

theorem equilibrium [CompleteSpace E] (law : controlled T L) (hL : 0 ≤ L) (small : L < 1)
    (f : E) : ∃! z, residual T f z = 0 := by
  obtain ⟨z,hz⟩ := fixed (fun u => f-T u) hL small (fun x y => by
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact (law x y).2)
  have root : residual T f z = 0 := by
    unfold residual
    exact sub_eq_zero.mpr (sub_eq_iff_eq_add.mp hz).symm
  refine ⟨z,root,fun y hy => ?_⟩
  have h := (residual_bounds law f y z root).1
  rw [hy,norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem fallback [CompleteSpace E] (law : controlled T L) (hL : 0 ≤ L) (small : L < 1)
    (hη : 0 ≤ η) (f x : E) :
    ∃ u, P.starProjection u = P.starProjection x ∧
      Projection.correct P (residual T f u) = 0 ∧ admissible P η (residual T f u) := by
  let F := fun u => P.starProjection x + Projection.correct P (f-T u)
  have lip (u v : E) : ‖F u-F v‖ ≤ L*‖u-v‖ := by
    unfold F Projection.correct
    rw [add_sub_add_left_eq_sub]
    have eq : f-T u-P.starProjection (f-T u) - (f-T v-P.starProjection (f-T v)) =
        Projection.correct P (T v-T u) := by
      unfold Projection.correct
      simp only [map_sub]
      abel
    rw [eq,Projection.correct,← Submodule.starProjection_orthogonal_val]
    exact (Pᗮ.norm_starProjection_apply_le _).trans ((law v u).2.trans_eq (by rw [norm_sub_rev]))
  obtain ⟨u,hu⟩ := fixed F hL small lip
  have hp : P.starProjection u = P.starProjection x := by
    have hh := congrArg P.starProjection hu
    unfold F Projection.correct at hh
    rw [map_add,map_sub,idempotent,idempotent,sub_self,add_zero] at hh
    exact hh.symm
  have hr : Projection.correct P (residual T f u) = 0 := by
    unfold Projection.correct residual
    rw [map_sub,map_add,hp]
    unfold F Projection.correct at hu
    rw [map_sub] at hu
    nth_rw 1 [← hu]
    abel
  refine ⟨u,hp,hr,?_⟩
  unfold admissible
  rw [hr,norm_zero]
  exact mul_nonneg hη (norm_nonneg _)

theorem convergence (law : controlled T L) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (small : factor L η < 1) (f z : E) (root : residual T f z = 0) (u : ℕ → E)
    (ok : ∀ n, admissible P η (residual T f (u n)))
    (step : ∀ n, P.starProjection (u (n+1)) =
      P.starProjection (u n)-P.starProjection (residual T f (u n))) :
    Tendsto (fun n => ‖u n-z‖^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖residual T f (u n)‖^2) atTop (𝓝 0) := by
  let a := fun n => ‖P.starProjection (u n-z)‖^2
  let r := (factor L η)^2
  have hq : 0 ≤ factor L η := by unfold factor; positivity
  have hr : r < 1 := by unfold r; nlinarith
  have pos : 0 < 1-r := by linarith
  have dec (n : ℕ) : a (n+1) + (1-r)*‖u n-z‖^2 ≤ a n :=
    decrease P law hη f z _ _ root (ok n) (step n)
  have ha : Tendsto a atTop (𝓝 0) := by
    apply Error.exact_limit (show 0 ≤ r from sq_nonneg _) hr (fun _ => sq_nonneg _)
    intro n
    have he : a n ≤ ‖u n-z‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le _) 2
    linarith only [dec n,mul_le_mul_of_nonneg_left he pos.le]
  have hu : Tendsto (fun n => ‖u n-z‖^2) atTop (𝓝 0) := by
    have hv : Tendsto (fun n => a n/(1-r)) atTop (𝓝 0) := by
      simpa using ha.div_const (1-r)
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hv
    apply (le_div_iff₀ pos).mpr
    have hx : 0 ≤ a (n+1) := sq_nonneg _
    linarith only [dec n,hx]
  have hb := hu.const_mul ((1+L)^2)
  rw [mul_zero] at hb
  refine ⟨hu,squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hb⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (residual_bounds law f _ z root).2 2

/-- A first hit for the actual residual, with no access to the reference
solution in the decision. The trace can use any admissible interior field. -/
theorem first_stop (law : controlled T L) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (small : factor L η < 1) (f z : E) (root : residual T f z = 0) (u : ℕ → E)
    (ok : ∀ n, admissible P η (residual T f (u n)))
    (step : ∀ n, P.starProjection (u (n+1)) =
      P.starProjection (u n)-P.starProjection (residual T f (u n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, (∀ j < n, ε < ‖residual T f (u j)‖) ∧
      ‖residual T f (u n)‖ ≤ ε ∧ ‖u n-z‖ ≤ ε := by
  classical
  have lim := (convergence P law hL hη small f z root u ok step).2
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))).exists
  have hit : ∃ i, ‖residual T f (u i)‖ ≤ ε :=
    ⟨i,(sq_le_sq₀ (norm_nonneg _) hε.le).mp (le_of_lt hi)⟩
  refine ⟨Nat.find hit,fun j hj => lt_of_not_ge (Nat.find_min hit hj),
    Nat.find_spec hit, (residual_bounds law f _ z root).1.trans (Nat.find_spec hit)⟩

/-- Sufficient conditions in strain coordinates. The same equilibrium works
for every sequence of fields passing the measured test and trace update. -/
theorem nonlinear_solve [CompleteSpace E]
    (G : E →ₗ[ℝ] (ι → ℝ)) (B : (ι → ℝ) →ₗ[ℝ] E)
    (work : ∀ x y, ⟪x,B y⟫ = ∑ i, G x i * y i)
    (hg : ∀ x, ∑ i, (G x i)^2 ≤ ‖x‖^2)
    (hb : ∀ y, ‖B y‖^2 ≤ ∑ i, (y i)^2)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 ≤ c)
    (hη : 0 ≤ η) (small : factor (c*(9/8)) η < 1) (f : E) :
    let R := residual (material G B d c) f
    (∀ x, ∃ w, P.starProjection w = P.starProjection x ∧
        Projection.correct P (R w) = 0 ∧ admissible P η (R w)) ∧
    ∃ z, R z = 0 ∧ (∀ v, R v = 0 → v = z) ∧
      ∀ u : ℕ → E, (∀ n, admissible P η (R (u n))) →
        (∀ n, P.starProjection (u (n+1)) = P.starProjection (u n)-P.starProjection (R (u n))) →
        Tendsto (fun n => ‖u n-z‖^2) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ n, (∀ j < n, ε < ‖R (u j)‖) ∧
          ‖R (u n)‖ ≤ ε ∧ ‖u n-z‖ ≤ ε := by
  have law := material_control G B work hg hb hd hc
  have hL : 0 ≤ c*(9/8) := by positivity
  have lt : c*(9/8) < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ η*(1+c*(9/8)))) small
  obtain ⟨z,root,unique⟩ := equilibrium law hL lt f
  exact ⟨fallback P law hL lt hη f,z,root,unique,fun u ok step =>
    ⟨(convergence P law hL hη small f z root u ok step).1,
      fun _ hε => first_stop P law hL hη small f z root u ok step hε⟩⟩

end DDM.NonlinearLift
