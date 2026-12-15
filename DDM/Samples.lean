module

public import DDM.Thin

@[expose] public section
/-! What a finite set of interface measurements can and cannot certify.
The counterexample is an entire harmonic orbit on a fixed outer rectangle. -/
open Set Filter Topology DDM.Maximum DDM.Rectangle DDM.Dirichlet DDM.Interior
open scoped Real
noncomputable section
namespace DDM.Samples

theorem cover {H K h M : ℝ} {w : ℝ → ℝ} {s : Finset ℝ}
    (hk : 0 ≤ K) (mesh : ∀ y ∈ Icc 0 H, ∃ t ∈ s, t ∈ Icc 0 H ∧ |y-t| ≤ h)
    (lip : ∀ y ∈ Icc 0 H, ∀ t ∈ Icc 0 H, |w y - w t| ≤ K*|y-t|)
    (test : ∀ t ∈ s, |w t| ≤ M) (y : ℝ) (hy : y ∈ Icc 0 H) : |w y| ≤ M + K*h := by
  obtain ⟨t,ht,hi,hd⟩ := mesh y hy
  have a := abs_add_le (w y - w t) (w t)
  rw [sub_add_cancel] at a
  linarith only [a, test t ht, lip y hy t hi, mul_le_mul_of_nonneg_left hd hk]

theorem accept {a b L H K r M tol : ℝ} {p q f g t : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {U V : ℕ → ℝ × ℝ → ℝ} {s : Finset ℝ}
    (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (run : Run L a b H p q f g t U V) (hu : Solves 0 L H p q f g u) (n : ℕ)
    (hk : 0 ≤ K) (mesh : ∀ y ∈ Icc 0 H, ∃ z ∈ s, z ∈ Icc 0 H ∧ |y-z| ≤ r)
    (lip : ∀ y ∈ Icc 0 H, ∀ z ∈ Icc 0 H,
       |(U n (a,y)-U (n+1) (a,y)) - (U n (a,z)-U (n+1) (a,z))| ≤ K*|y-z|)
    (test : ∀ z ∈ s, |U n (a,z)-U (n+1) (a,z)| ≤ M)
    (budget : M + K*r ≤ tol * (1-FEMNO.overlapFactor L a b)) :
    (∀ z ∈ box 0 a H, |U n z-u z| ≤ tol) ∧ (∀ z ∈ box b L H, |V n z-u z| ≤ tol) := by
  apply DDM.Stopping.accept hb hba ha hh run hu n
  exact fun y hy => (cover (w := fun z => U n (a,z)-U (n+1) (a,z))
    hk mesh lip test y hy).trans budget

open DDM.Thin

def wave (m : ℕ) (b c : ℝ) (z : ℝ × ℝ) :=
  c * S (m*(z.1-b)) * Real.sin (m*z.2)

def ratio (m : ℕ) (d : ℝ) := S (m*(1-d)) / S (m*(1+d))
def left (m : ℕ) (d : ℝ) (n : ℕ) := wave m 0 ((ratio m d ^ 2)^n / S (m*(1+d)))
def right (m : ℕ) (d : ℝ) (n : ℕ) :=
  wave m 2 (-((ratio m d ^ 2)^n * ratio m d / S (m*(1+d))))

variable {m : ℕ} {d : ℝ}

theorem harmonic (m : ℕ) (b c l r : ℝ) : Harmonic l r π (wave m b c) := by
  let F (z : ℂ) := (c : ℂ) * ((Complex.exp (m*(z-b)) +
    Complex.exp (-(m*(z-b)))) * (-Complex.I))
  have he : wave m b c = val F := by
    funext z
    simp [wave,val,F,pt,S,Complex.exp_im]
    ring
  rw [he]
  exact entire (by unfold F; fun_prop) _ _ _

theorem trace_left (hm : 0 < m) (hd : 0 < d) (n : ℕ) (y : ℝ) :
    left m d n (1+d,y) = (ratio m d ^ 2)^n * Real.sin (m*y) := by
  have hp := (Thin.positive (show 0 < (m:ℝ)*(1+d) by positivity)).ne'
  simp only [left,wave,sub_zero,div_mul_cancel₀ _ hp]

theorem orbit (hm : 0 < m) (hd : 0 < d) :
    Run 2 (1+d) (1-d) π (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun y => Real.sin (m*y)) (left m d) (right m d) := by
  have hp := (Thin.positive (show 0 < (m:ℝ)*(1+d) by positivity)).ne'
  have edge (b c x : ℝ) : wave m b c (x,0) = 0 ∧ wave m b c (x,π) = 0 := by
    simp [wave,Real.sin_nat_mul_pi]
  have out (b c y : ℝ) : wave m b c (b,y) = 0 := by simp [wave,S]
  refine ⟨⟨harmonic _ _ _ _ _,fun y _ => ⟨out _ _ y,?_⟩,fun x _ => edge _ _ x⟩,?_⟩
  · rw [trace_left hm hd,pow_zero,one_mul]
  intro n
  refine ⟨⟨harmonic _ _ _ _ _,fun y _ => ⟨?_,out _ _ y⟩,fun x _ => edge _ _ x⟩,
    ⟨harmonic _ _ _ _ _,fun y _ => ⟨out _ _ y,?_⟩,fun x _ => edge _ _ x⟩⟩
  · simp only [right,left,wave,sub_zero,show 1-d-2 = -(1+d) by ring,mul_neg,Thin.flip]
    unfold ratio
    field_simp
  · rw [trace_left hm hd]
    simp only [right,wave,show 1+d-2 = -(1-d) by ring,mul_neg,Thin.flip,pow_succ]
    unfold ratio
    ring

theorem invisible (hm : 0 < m) (hd : 0 < d) (n j : ℕ) :
    left m d n (1+d,j*π/m) = 0 := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  rw [trace_left hm hd,mul_div_cancel₀ _ hp,Real.sin_nat_mul_pi,mul_zero]

theorem midpoint (hm : 0 < m) (hd : 0 < d) (n : ℕ) :
    left m d n (1+d,π/2/m) = (ratio m d ^ 2)^n := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  rw [trace_left hm hd,mul_div_cancel₀ _ hp,Real.sin_pi_div_two,mul_one]

theorem blind_grid (hm : 0 < m) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d ∈ Ioo (0:ℝ) 1,
      Run 2 (1+d) (1-d) π (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun y => Real.sin (m*y)) (left m d) (right m d) ∧
      Solves 0 2 π (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      (∀ k j : ℕ, j ≤ m → left m d k (1+d,j*π/m) = 0) ∧
      π/2/m ∈ Icc (0:ℝ) π ∧
      1-ε < left m d n (1+d,π/2/m) ∧ 1-ε < left m d (n+1) (1+d,π/2/m) := by
  have c : Continuous S := by unfold S; fun_prop
  have hp : S ((m:ℝ)*(1+0)) ≠ 0 := (Thin.positive (by positivity)).ne'
  have ht : ContinuousAt (ratio m) 0 :=
    (c.continuousAt.comp (show ContinuousAt (fun d : ℝ => m*(1-d)) 0 by fun_prop)).div
      (c.continuousAt.comp (show ContinuousAt (fun d : ℝ => m*(1+d)) 0 by fun_prop)) hp
  have hr : ratio m 0 = 1 := by
    unfold ratio
    rw [sub_zero,add_zero,div_self (Thin.positive (by positivity)).ne']
  have h0 : Tendsto (ratio m) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [← hr]; exact ht.tendsto.mono_left nhdsWithin_le_nhds
  have high (k : ℕ) : ∀ᶠ d in 𝓝[>] (0:ℝ), 1-ε < (ratio m d ^ 2)^k := by
    have h : Tendsto (fun d => (ratio m d ^ 2)^k) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa only [one_pow] using (h0.pow 2).pow k
    exact h.eventually (lt_mem_nhds (by linarith))
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ d : ℝ in 𝓝 0, d < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,h1,h2,h3⟩ :=
    ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
      (hs.and ((high n).and (high (n+1))))).exists
  refine ⟨d,⟨hd,h1⟩,orbit hm hd,zero_solution,fun k j _ => invisible hm hd k j,
    ⟨by positivity,?_⟩,?_,?_⟩
  · have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact (div_le_iff₀ (by positivity : (0:ℝ)<m)).mpr (by
      linarith [Real.pi_pos,mul_le_mul_of_nonneg_left hm' Real.pi_pos.le])
  · rwa [midpoint hm hd]
  · rwa [midpoint hm hd]

end DDM.Samples
