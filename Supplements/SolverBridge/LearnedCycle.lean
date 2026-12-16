module
public import OverlapStencil

@[expose] public section
noncomputable section
open Matrix Filter Topology DDM.OverlapStencil
namespace DDM.LearnedCycle

def clip (h t : ℝ) := min h (max 0 t)

def surrogate (h t : ℝ) : Patch :=
  ![t/15 + 2*h - 46*clip h t/15,4*(t-clip h t)/15]

def state (s : ℝ) : Grid := ![s,0,s]

def orbit (h : ℝ) (n : ℕ) := (sweep (surrogate h) (1/2))^[n] 0

theorem regular (h : ℝ) : Continuous (surrogate h) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [surrogate,clip] <;> fun_prop

theorem relu (h t : ℝ) (hh : 0 ≤ h) :
    clip h t = max 0 t - max 0 (t-h) := by
  unfold clip
  rcases le_total t 0 with ht|ht
  · rw [max_eq_left ht,min_eq_right hh,max_eq_left (by linarith : t-h ≤ 0),sub_zero]
  · rw [max_eq_right ht]
    rcases le_total t h with hth|hth
    · rw [min_eq_right hth,max_eq_left (sub_nonpos.mpr hth),sub_zero]
    · rw [min_eq_left hth,max_eq_right (sub_nonneg.mpr hth)]
      ring

variable {h : ℝ}

theorem uniform (hh : 0 ≤ h) (t : ℝ) :
    ‖surrogate h t - harmonic t‖ ≤ 2*h := by
  have lo : 0 ≤ clip h t := le_min hh (le_max_left _ _)
  have hi : clip h t ≤ h := min_le_left _ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i <;> simp [surrogate,harmonic,Real.norm_eq_abs,abs_le] <;>
    constructor <;> linarith only [lo,hi,hh]

theorem step (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ h) :
    sweep (surrogate h) (1/2) (state s) = state (h-s) := by
  have he : clip h s = s := by rw [clip,max_eq_right hs,min_eq_right hu]
  funext i
  fin_cases i <;> simp [state,sweep,surrogate,he] <;> ring

theorem midpoint (hh : 0 ≤ h) :
    sweep (surrogate h) (1/2) (state (h/2)) = state (h/2) := by
  rw [step _ (by linarith : 0 ≤ h/2) (by linarith : h/2 ≤ h),
    show h-h/2 = h/2 by ring]

theorem damped (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ h) :
    sweep (surrogate h) (1/4) (state s) = state (h/2) := by
  have he : clip h s = s := by rw [clip,max_eq_right hs,min_eq_right hu]
  funext i
  fin_cases i <;> simp [state,sweep,surrogate,he] <;> ring

theorem zero_state : state 0 = 0 := by
  funext i
  fin_cases i <;> simp [state]

theorem alternating (hh : 0 ≤ h) (n : ℕ) :
    orbit h (2*n) = 0 ∧ orbit h (2*n+1) = state h := by
  have z : sweep (surrogate h) (1/2) 0 = state h := by
    simpa only [zero_state,sub_zero] using step 0 le_rfl hh
  have e : sweep (surrogate h) (1/2) (state h) = 0 := by
    simpa only [sub_self,zero_state] using step h hh le_rfl
  have next (k : ℕ) : orbit h (k+1) = sweep (surrogate h) (1/2) (orbit h k) :=
    Function.iterate_succ_apply' _ k _
  induction n with
  | zero => exact ⟨rfl,z⟩
  | succ n ih =>
    have hx : orbit h (2*(n+1)) = 0 := by
      rw [show 2*(n+1) = 2*n+1+1 by omega,next,ih.2,e]
    exact ⟨hx,by rw [next,hx,z]⟩

theorem bounded (hh : 0 ≤ h) (n : ℕ) :
    ‖orbit h n - (sweep harmonic (1/2))^[n] 0‖ ≤ h := by
  rw [exact_zero,sub_zero]
  obtain ⟨k,hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  rcases hk with he|he
  · rw [he,(alternating hh k).1,norm_zero]
    exact hh
  · rw [he,(alternating hh k).2,pi_norm_le_iff_of_nonneg hh]
    intro i
    fin_cases i <;> simp [state,Real.norm_eq_abs,abs_of_nonneg hh,hh]

theorem not_cauchy (hh : 0 < h) : ¬ CauchySeq (orbit h) := by
  intro hc
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc h hh
  have hs := hN (2*N) (by omega) (2*N+1) (by omega)
  rw [(alternating hh.le N).1,(alternating hh.le N).2,dist_zero_left] at hs
  have hl := (norm_le_pi_norm (state h) 0).trans_lt hs
  simp [state,Real.norm_eq_abs,abs_of_pos hh] at hl

theorem witness {c : ℝ} (hc : 0 < c) :
    K.PosDef ∧
    (∀ x y, ‖sweep harmonic (1/2) x - sweep harmonic (1/2) y‖ ≤ (8/15)*‖x-y‖) ∧
    ∃ S : ℝ → Patch, Continuous S ∧ (∀ t, ‖S t - harmonic t‖ ≤ c) ∧
      (∀ x, ‖sweep S (1/2) x - sweep harmonic (1/2) x‖ ≤ c) ∧
      (∃ z, sweep S (1/2) z = z) ∧
      (∀ n : ℕ, ‖(sweep S (1/2))^[n] 0 - (sweep harmonic (1/2))^[n] 0‖ ≤ c/2) ∧
      ¬ CauchySeq (fun n : ℕ => (sweep S (1/2))^[n] 0) := by
  have hp : 0 < c/2 := by positivity
  have he : ∀ t, ‖surrogate (c/2) t - harmonic t‖ ≤ c := fun t =>
    (uniform hp.le t).trans (by linarith)
  exact ⟨stiffness,contraction,surrogate (c/2),regular _,he,assembled_error hc.le he,
    ⟨_,midpoint hp.le⟩,bounded hp.le,not_cauchy hp⟩

end DDM.LearnedCycle
