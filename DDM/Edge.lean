module

public import DDM.Interior
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
/-! Approximate any continuous edge data vanishing at its endpoints.
The sign of the normal displacement w can be negative. -/
open Set DDM.Interior
open scoped Real
noncomputable section
namespace DDM.Edge

def Lift (h w : ℝ) (f : Icc 0 h → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
  (∀ y : ℝ, val F (0,y) = 0) ∧
  (∀ x : ℝ, val F (x,0) = 0 ∧ val F (x,h) = 0) ∧
  ∀ t : Icc 0 h, val F (w,t) = f t

variable {h w : ℝ} {f g : Icc 0 h → ℝ}

theorem zero (h w : ℝ) : Lift h w (fun _ => 0) :=
  ⟨fun _ => 0,differentiable_const _,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

theorem add (a : Lift h w f) (b : Lift h w g) : Lift h w (fun t => f t + g t) := by
  obtain ⟨F,d,p,q,r⟩ := a
  obtain ⟨G,e,s,t,u⟩ := b
  have eq (z) : val (fun v => F v+G v) z = val F z + val G z := rfl
  refine ⟨_,d.add e,?_,?_,?_⟩
  · intro y; change val (fun v => F v + G v) _ = _; rw [eq,p,s,add_zero]
  · intro x; change val (fun v => F v + G v) _ = _ ∧ val (fun v => F v + G v) _ = _
    rw [eq,eq,(q x).1,(q x).2,(t x).1,(t x).2,add_zero]
    exact ⟨rfl,rfl⟩
  · intro y; change val (fun v => F v + G v) _ = _; rw [eq,r,u]

theorem scale (c : ℝ) (a : Lift h w f) : Lift h w (fun t => f t * c) := by
  obtain ⟨F,d,p,q,r⟩ := a
  have eq (z) : val (fun v => F v * c) z = val F z * c := by simp [val]
  refine ⟨fun v => F v * c, by fun_prop,fun y => ?_,fun x => ?_,fun y => ?_⟩
  · rw [eq,p,zero_mul]
  · rw [eq,eq,(q x).1,(q x).2,zero_mul]
    exact ⟨rfl,rfl⟩
  · rw [eq,r]

def angle (h t : ℝ) := π / h * t

theorem mode (hh : 0 < h) (hw : w ≠ 0) (n : ℤ) :
    Lift h w (fun t => Real.sin (n * angle h t)) := by
  by_cases hn : n = 0
  · simpa [hn] using zero h w
  let k := (n : ℝ) * (π / h)
  have hk : k ≠ 0 := mul_ne_zero (by exact_mod_cast hn) (div_ne_zero Real.pi_pos.ne' hh.ne')
  let D (x : ℝ) := Real.exp (k*x) - Real.exp (-(k*x))
  have hd : D w ≠ 0 := by
    unfold D
    intro e
    exact mul_ne_zero hk hw (by linarith [Real.exp_injective (sub_eq_zero.mp e)])
  let F (z : ℂ) := (Complex.exp (k*z) + Complex.exp (-(k*z))) * (-Complex.I) * ((D w)⁻¹ : ℝ)
  have eq (x y : ℝ) : val F (x,y) = D x * Real.sin (k*y) * (D w)⁻¹ := by
    simp only [val,F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simp [pt,Complex.exp_im,D]
    ring_nf
    simp
  have endpt : k*h = n*π := by unfold k; rw [mul_assoc,div_mul_cancel₀ _ hh.ne']
  refine ⟨F,by unfold F; fun_prop,fun y => ?_,fun x => ?_,fun y => ?_⟩
  · simp [eq,D]
  · simp [eq,endpt,Real.sin_int_mul_pi]
  · rw [eq, mul_right_comm, mul_inv_cancel₀ hd, one_mul]
    unfold k angle
    rw [mul_assoc]

def Family (h w : ℝ) (f : Icc 0 h → ℝ) : Prop :=
  ∀ n : ℤ, Lift h w (fun t => Real.sin (n * angle h t) * f t)

def multipliers (h w : ℝ) : Subalgebra ℝ C(Icc 0 h, ℝ) where
  carrier := {a | ∀ f, Family h w f → Family h w (fun t => f t * a t)}
  algebraMap_mem' c := by
    intro f hf n
    change Lift h w (fun t => Real.sin (n * angle h t) * (f t * c))
    simpa only [mul_assoc] using scale c (hf n)
  add_mem' := by
    intro a b ha hb f hf n
    simp only [ContinuousMap.add_apply,mul_add]
    exact add (ha f hf n) (hb f hf n)
  mul_mem' := by
    intro a b ha hb f hf n
    simpa only [ContinuousMap.mul_apply,mul_assoc] using hb _ (ha f hf) n

def cosine (h : ℝ) : C(Icc 0 h, ℝ) :=
  ⟨fun t => Real.cos (angle h t),by unfold angle; fun_prop⟩

theorem cos_mem (h w : ℝ) : cosine h ∈ multipliers h w := by
  intro f hf n
  have eq : (fun t : Icc 0 h => Real.sin (n * angle h t) * (f t * cosine h t)) =
      (fun t : Icc 0 h => (Real.sin (((n+1 : ℤ) : ℝ)*angle h t)*f t +
      Real.sin (((n-1 : ℤ) : ℝ)*angle h t)*f t)*(1/2)) := by
    funext t
    simp only [cosine,ContinuousMap.coe_mk,Int.cast_add,Int.cast_sub,Int.cast_one,
      add_mul,sub_mul,one_mul,Real.sin_add,Real.sin_sub]
    ring
  rw [eq]
  exact scale _ (add (hf _) (hf _))

theorem phase_mem (hh : 0 < h) (x : Icc 0 h) : angle h x ∈ Icc 0 π := by
  have kp := div_pos Real.pi_pos hh
  exact ⟨mul_nonneg kp.le x.property.1, (mul_le_mul_of_nonneg_left x.property.2 kp.le).trans_eq
    (div_mul_cancel₀ _ hh.ne')⟩

theorem separates (hh : 0 < h) (w : ℝ) : (multipliers h w).SeparatesPoints := by
  intro x y ne
  refine ⟨cosine h,⟨cosine h,cos_mem h w,rfl⟩,?_⟩
  intro he
  have a := Real.strictAntiOn_cos.injOn (phase_mem hh x) (phase_mem hh y) he
  exact ne (Subtype.ext (mul_left_cancel₀ (div_pos Real.pi_pos hh).ne' a))

theorem weighted (hh : 0 < h) (hw : w ≠ 0) (g : C(Icc 0 h, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ f, Lift h w f ∧ ∀ t : Icc 0 h, |f t - Real.sin (angle h t) * g t| < ε := by
  obtain ⟨a,ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (multipliers h w) (separates hh w) g ε he
  have h1 : Family h w (fun _ => 1) := by
    intro n
    simpa using mode hh hw n
  have h2 := a.property _ h1 1
  simp only [Int.cast_one,one_mul] at h2
  refine ⟨_,h2,fun t => ?_⟩
  rw [← mul_sub,abs_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
  have ht := (ContinuousMap.norm_coe_le_norm ((a : C(Icc 0 h, ℝ)) - g) t).trans_lt ha
  simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using ht

theorem approximate (hh : 0 < h) (hw : w ≠ 0) (f : Icc 0 h → ℝ) (cf : Continuous f)
    (hz : ∀ t : Icc 0 h, (t : ℝ) = 0 ∨ (t : ℝ) = h → f t = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g, Lift h w g ∧ ∀ t, |g t - f t| < ε := by
  let S (t : Icc 0 h) := Real.sin (angle h t)
  have cs : Continuous S := by unfold S angle; fun_prop
  have ns (t) : 0 ≤ S t := Real.sin_nonneg_of_nonneg_of_le_pi
    (phase_mem hh t).1 (phase_mem hh t).2
  let d (t) := max (S t) (ε/2 - |f t|)
  have cd : Continuous d := cs.max (continuous_const.sub cf.abs)
  have pos (t : Icc 0 h) : 0 < d t := by
    by_cases ht : (t : ℝ) = 0 ∨ (t : ℝ) = h
    · exact lt_of_lt_of_le (by rw [hz t ht,abs_zero,sub_zero]; exact half_pos he)
        (le_max_right (S t) (ε/2 - |f t|))
    push Not at ht
    apply lt_of_lt_of_le _ (le_max_left _ _)
    have k := div_pos Real.pi_pos hh
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos k (lt_of_le_of_ne t.property.1 ht.1.symm)
    · exact (mul_lt_mul_of_pos_left (lt_of_le_of_ne t.property.2 ht.2) k).trans_eq
        (div_mul_cancel₀ _ hh.ne')
  let a : C(Icc 0 h, ℝ) := ⟨fun t => f t / d t,cf.div cd (fun t => (pos t).ne')⟩
  obtain ⟨g,hg,hb⟩ := weighted hh hw a (half_pos he)
  refine ⟨g,hg,fun t => ?_⟩
  have ht : |S t * a t - f t| ≤ ε/2 := by
    change |S t * (f t / d t) - f t| ≤ ε/2
    have eq : S t * (f t / d t) - f t = (S t / d t - 1) * f t := by ring
    rw [eq,abs_mul]
    by_cases hs : ε/2 - |f t| ≤ S t
    · have e : d t = S t := max_eq_left hs
      rw [← e,div_self (pos t).ne',sub_self,abs_zero,zero_mul]
      exact (half_pos he).le
    have hu : S t / d t ≤ 1 := (div_le_one (pos t)).mpr (le_max_left _ _)
    have hl : 0 ≤ S t / d t := div_nonneg (ns t) (pos t).le
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩))
    linarith [ns t]
  have r := abs_sub_le (g t) (S t * a t) (f t)
  exact r.trans_lt ((add_lt_add_of_lt_of_le (hb t) ht).trans_eq (add_halves ε))

end DDM.Edge
