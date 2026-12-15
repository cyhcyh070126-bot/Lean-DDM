module

public import DDM.Stopping

@[expose] public section
/-! A family of actual two-dimensional harmonic solutions. Compare a change-based
stopping test across geometries while keeping the outer data and input fixed. -/
open Set Filter Topology DDM.Maximum DDM.Rectangle DDM.Dirichlet DDM.Interior
open scoped Real
noncomputable section
namespace DDM.Thin

def S (x : ℝ) := Real.exp x - Real.exp (-x)
def ratio (d : ℝ) := S (1-d) / S (1+d)
def wave (b c : ℝ) (z : ℝ × ℝ) := c * S (z.1-b) * Real.sin z.2
def left (d : ℝ) (n : ℕ) := wave 0 ((ratio d ^ 2)^n / S (1+d))
def right (d : ℝ) (n : ℕ) := wave 2 (-((ratio d ^ 2)^n * ratio d / S (1+d)))

theorem positive {x : ℝ} (h : 0 < x) : 0 < S x :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem flip (x : ℝ) : S (-x) = -S x := by simp [S]

theorem harmonic (b c l r : ℝ) : Harmonic l r π (wave b c) := by
  let F (z : ℂ) := (c : ℂ) * ((Complex.exp (z-b) + Complex.exp (-(z-b))) * (-Complex.I))
  have he : wave b c = val F := by
    funext z
    simp [wave,val,F,pt,S,Complex.exp_im]
    ring
  rw [he]
  exact entire (by unfold F; fun_prop) _ _ _

theorem zero_solution :
    Solves 0 2 π (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  have hh := harmonic 0 0 0 2
  have e : wave 0 0 = (fun _ => 0) := by funext z; simp [wave]
  rw [e] at hh
  exact ⟨hh,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩

theorem trace_left {d : ℝ} (hd : 0 < d) (n : ℕ) (y : ℝ) :
    left d n (1+d,y) = (ratio d ^ 2)^n * Real.sin y := by
  have hp := (positive (show 0 < 1+d by linarith)).ne'
  simp only [left,wave,sub_zero,div_mul_cancel₀ _ hp]

theorem orbit {d : ℝ} (hd : 0 < d) :
    Run 2 (1+d) (1-d) π (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      Real.sin (left d) (right d) := by
  have hp := (positive (show 0 < 1+d by linarith)).ne'
  have edge (b c x : ℝ) : wave b c (x,0) = 0 ∧ wave b c (x,π) = 0 := by
    simp [wave,Real.sin_pi]
  have out (b c y : ℝ) : wave b c (b,y) = 0 := by simp [wave,S]
  refine ⟨⟨harmonic _ _ _ _, fun y _ => ⟨out _ _ y,?_⟩,fun x _ => edge _ _ x⟩,?_⟩
  · rw [trace_left hd,pow_zero,one_mul]
  intro n
  refine ⟨⟨harmonic _ _ _ _,fun y _ => ⟨?_,out _ _ y⟩,fun x _ => edge _ _ x⟩,
    ⟨harmonic _ _ _ _,fun y _ => ⟨out _ _ y,?_⟩,fun x _ => edge _ _ x⟩⟩
  · simp only [right,left,wave,sub_zero,show 1-d-2 = -(1+d) by ring,flip]
    unfold ratio
    field_simp
  · rw [trace_left hd]
    simp only [right,wave,show 1+d-2 = -(1-d) by ring,flip,pow_succ]
    unfold ratio
    ring

theorem converges {d : ℝ} (hd : 0 < d) (hs : d < 1) :
    TendstoUniformlyOn (left d) (fun _ => 0) atTop (box 0 (1+d) π) ∧
    TendstoUniformlyOn (right d) (fun _ => 0) atTop (box (1-d) 2 π) := by
  have h := exchange (by linarith : 0 < 1-d) (by linarith : 1+d < 2) (orbit hd) zero_solution
  constructor <;> apply to_uniform
  · exact (Strips.uniform_zero (by linarith) (by linarith) (by linarith) h
      zero_le_one (fun y _ => by simpa [trace_left hd] using Real.abs_sin_le_one y)).1
  · exact (Strips.uniform_zero (by linarith) (by linarith) (by linarith) h
      zero_le_one (fun y _ => by simpa [trace_left hd] using Real.abs_sin_le_one y)).2

theorem fixed_round (n : ℕ) :
    Tendsto (fun d => (ratio d ^ 2)^n) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hp : S (1+0) ≠ 0 := (positive (by norm_num)).ne'
  have c : Continuous S := by unfold S; fun_prop
  have hr : ContinuousAt ratio 0 :=
    (c.continuousAt.comp (show ContinuousAt (fun d : ℝ => 1-d) 0 by fun_prop)).div
      (c.continuousAt.comp (show ContinuousAt (fun d : ℝ => 1+d) 0 by fun_prop)) hp
  have e : ratio 0 = 1 := by
    unfold ratio
    rw [sub_zero,add_zero,div_self (positive zero_lt_one).ne']
  have h0 : Tendsto ratio (𝓝[>] 0) (𝓝 1) := by
    rw [← e]; exact hr.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_pow] using (h0.pow 2).pow n

theorem false_stop (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d ∈ Ioo (0 : ℝ) 1,
      Run 2 (1+d) (1-d) π (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        Real.sin (left d) (right d) ∧
      TendstoUniformlyOn (left d) (fun _ => 0) atTop (box 0 (1+d) π) ∧
      TendstoUniformlyOn (right d) (fun _ => 0) atTop (box (1-d) 2 π) ∧
      (∀ y ∈ Icc 0 π, |left d n (1+d,y) - left d (n+1) (1+d,y)| < ε) ∧
      1-ε < left d n (1+d,π/2) ∧ 1-ε < left d (n+1) (1+d,π/2) := by
  have h := ((fixed_round n).sub (fixed_round (n+1))).abs
  rw [sub_self,abs_zero] at h
  have hz : 1-ε < (1 : ℝ) := by linarith
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ d : ℝ in 𝓝 0, d < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,h1,h2,h3,h4⟩ :=
    ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
      (hs.and ((h.eventually (gt_mem_nhds he)).and
        (((fixed_round n).eventually (lt_mem_nhds hz)).and
         ((fixed_round (n+1)).eventually (lt_mem_nhds hz)))))).exists
  have hc := converges hd h1
  refine ⟨d,⟨hd,h1⟩,orbit hd,hc.1,hc.2,fun y _ => ?_,?_,?_⟩
  · rw [trace_left hd,trace_left hd,← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one y)).trans_lt h2
  · rw [trace_left hd,Real.sin_pi_div_two,mul_one]; exact h3
  · rw [trace_left hd,Real.sin_pi_div_two,mul_one]; exact h4

end DDM.Thin
