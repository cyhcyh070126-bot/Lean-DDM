module

public import DDM.Thin
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
/-! A necessary and sufficient work condition as the overlap vanishes.
The index m counts sequential pairs, with the initial left trace indexed by zero.
Uniformity ranges over compatible data, not just the explicit sine example. -/
open Set Filter Topology DDM.Maximum DDM.Boundary DDM.Rectangle DDM.Dirichlet DDM.Strips
open scoped Real
noncomputable section
namespace DDM.Budget

def Accurate (d : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ (p q f g t : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (U V : ℕ → ℝ × ℝ → ℝ),
    Data 0 2 π p q f g → Valid π (1+d) f g t → Solves 0 2 π p q f g u →
    Run 2 (1+d) (1-d) π p q f g t U V →
    (∀ y ∈ Icc 0 π, |t y - u (1+d,y)| ≤ 1) →
    (∀ z ∈ box 0 (1+d) π, |U m z - u z| < ε) ∧
    (∀ z ∈ box (1-d) 2 π, |V m z - u z| < ε)

theorem upper {d : ℝ} (hd : 0 < d) (hs : d < 1) (n : ℕ) :
    FEMNO.overlapFactor 2 (1+d) (1-d) ^ n ≤ Real.exp (-(n*d)) := by
  rw [← mul_neg,Real.exp_nat_mul]
  have hb : 0 < 1-d := by linarith
  have hba : 1-d < 1+d := by linarith
  have ha : 1+d < 2 := by linarith
  apply pow_le_pow_left₀ (DDM.Schwarz.ratio hb hba ha).1.le
  calc
    _ = (1-d)/(1+d)*((1-d)/(1+d)) := by
      unfold FEMNO.overlapFactor
      rw [show (2:ℝ)-(1+d)=1-d by ring,show (2:ℝ)-(1-d)=1+d by ring]
    _ ≤ (1-d)/(1+d) := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by linarith : 0 < 1+d)).mpr hba.le)
    _ ≤ 1-d := div_le_self hb.le (by linarith)
    _ ≤ Real.exp (-d) := by linarith only [Real.add_one_le_exp (-d)]

theorem sufficient {d ε : ℝ} {m : ℕ} (hd : 0 < d) (hs : d < 1)
    (h : Real.exp (-(m*d)) < ε) : Accurate d m ε := by
  intro p q f g t u U V _ _ hu run start
  have hb : 0 < 1-d := by linarith
  have ha : 1+d < 2 := by linarith
  have hba : 1-d < 1+d := by linarith
  have b := both hb hba ha (exchange hb ha run hu) zero_le_one (fun y hy => by
    simpa only [(run.1.2.1 y hy).2] using start y hy) m
  have le : 1 * FEMNO.overlapFactor 2 (1+d) (1-d) ^ m < ε := by
    rw [one_mul]; exact (upper hd hs m).trans_lt h
  exact ⟨fun z hz => ((b.1 z hz).trans_lt le),fun z hz => ((b.2 z hz).trans_lt le)⟩

theorem necessary {d ε : ℝ} {m : ℕ} (hd : 0 < d)
    (h : Accurate d m ε) : |(Thin.ratio d ^ 2)^m| < ε := by
  have ok : Data 0 2 π (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ⟨continuousOn_const,continuousOn_const,continuousOn_const,continuousOn_const,rfl,rfl,rfl,rfl⟩
  have valid : Valid π (1+d) (fun _ => 0) (fun _ => 0) Real.sin :=
    ⟨Real.continuous_sin.continuousOn,Real.sin_zero,Real.sin_pi⟩
  have at_mid : (1+d,π/2) ∈ box 0 (1+d) π :=
    ⟨right_mem_Icc.mpr (by linarith),⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩⟩
  have r := (h _ _ _ _ _ _ _ _ ok valid Thin.zero_solution (Thin.orbit hd)
    (fun y _ => by simpa using Real.abs_sin_le_one y)).1 _ at_mid
  simpa only [Thin.trace_left hd,Real.sin_pi_div_two,mul_one,sub_zero] using r

theorem log_control : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    -Real.log (Thin.ratio d ^ 2) ≤ C*d := by
  have hr : Thin.ratio 0 = 1 := by
    unfold Thin.ratio
    rw [sub_zero,add_zero,div_self (Thin.positive zero_lt_one).ne']
  have dr : DifferentiableAt ℝ Thin.ratio 0 := by
    apply DifferentiableAt.div (c := fun x : ℝ => Thin.S (1-x))
      (d := fun x => Thin.S (1+x))
    · unfold Thin.S; fun_prop
    · unfold Thin.S; fun_prop
    · exact (Thin.positive (by norm_num)).ne'
  let f (d : ℝ) := -Real.log (Thin.ratio d ^ 2)
  have df : DifferentiableAt ℝ f 0 := ((dr.pow 2).log (by simp [hr])).neg
  have e : f 0 = 0 := by simp [f,hr]
  have lim := df.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add,e,sub_zero,smul_eq_mul] at lim
  let C := |deriv f 0|+1
  have hc : deriv f 0 < C := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with d hd hpos
  have hp : 0 < d := hpos
  change d⁻¹ * f d < C at hd
  rw [inv_mul_eq_div] at hd
  exact ((div_lt_iff₀ hp).mp hd).le

theorem uniform_iff {d : ℕ → ℝ} (m : ℕ → ℕ) (hd : ∀ j, 0 < d j) (hs : ∀ j, d j < 1)
    (shrink : Tendsto d atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Accurate (d j) (m j) ε) ↔
    Tendsto (fun j => (m j : ℝ)*d j) atTop atTop := by
  constructor
  · intro h
    let R (j : ℕ) := (Thin.ratio (d j) ^ 2)^(m j)
    have pos (j : ℕ) : 0 < R j := by
      have p := Thin.positive (sub_pos.mpr (hs j))
      have q := Thin.positive (add_pos zero_lt_one (hd j))
      exact pow_pos (pow_pos (div_pos p q) 2) _
    have hv : Tendsto R atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [h ε he] with j hj
      rw [Real.dist_eq,sub_zero]
      exact necessary (hd j) hj
    have ht : Tendsto R atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall pos⟩
    have huge := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
    obtain ⟨C,hC,hbound⟩ := log_control
    have small : Tendsto d atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨shrink,Eventually.of_forall hd⟩
    apply tendsto_atTop_mono' atTop _ (huge.const_mul_atTop (inv_pos.mpr hC))
    filter_upwards [small.eventually hbound] with j hj
    change C⁻¹ * (-Real.log ((Thin.ratio (d j) ^ 2)^m j)) ≤ (m j : ℝ)*d j
    rw [inv_mul_le_iff₀ hC, Real.log_pow]
    have g := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) (m j))
    linarith only [g]
  · intro h ε he
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
    filter_upwards [ht.eventually (gt_mem_nhds he)] with j hj
    exact sufficient (hd j) (hs j) hj

end DDM.Budget
