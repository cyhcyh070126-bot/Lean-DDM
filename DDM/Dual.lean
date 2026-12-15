module

public import DDM.Transmission

@[expose] public section
/-! The continuous two-interval dual iteration, without a mesh or floating subdomains. -/
open Set Filter Topology DDM.Poisson DDM.Transmission
noncomputable section
namespace DDM.Dual

variable {f : ℝ → ℝ} {c L x : ℝ}

def fromFlux (f : ℝ → ℝ) (c g d x : ℝ) :=
  base f x + (g - base f 0) + (x-0)*(d-integral f c)

theorem data_left (hf : Continuous f) (c g d : ℝ) :
    Solves f 0 c (fromFlux f c g d) ∧ fromFlux f c g d 0 = g ∧
      deriv (fromFlux f c g d) c = d := by
  refine ⟨shifted hf 0 c 0 _ _, ?_, ?_⟩
  · unfold fromFlux
    ring
  · unfold fromFlux
    rw [(shifted_deriv hf 0 (g-base f 0) (d-integral f c) c).deriv]
    ring

theorem fixed_left_gap {v w : ℝ → ℝ} (hv : Solves f 0 c v) (hw : Solves f 0 c w)
    (hg : v 0 = w 0) (hx : x ∈ Icc 0 c) :
    v x - w x = x * (deriv v c - deriv w c) := by
  rw [gradient_gap hv hw (right_mem_Icc.mpr (hx.1.trans hx.2))]
  simpa only [hg, sub_self, sub_zero] using affine_gap hv hw hx

theorem trace_gap (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h d : ℝ) :
    fromFlux f c g d c - mixed f c L d h c =
      L * (d - deriv (solve f 0 L g h) c) := by
  obtain ⟨v, a, b⟩ := data_left hf c g d
  obtain ⟨w, j, k⟩ := mixed_data hf c L d h
  have i := fixed_left_gap v (restrict (equation hf 0 L g h) le_rfl hl.le)
    (a.trans (at_left f 0 L g h).symm) (right_mem_Icc.mpr hc.le)
  have r := mixed_error w (restrict (equation hf 0 L g h) hc.le le_rfl)
    (k.trans (at_right f (hc.trans hl) g h).symm) (left_mem_Icc.mpr hl.le)
  rw [b] at i
  rw [j] at r
  linarith only [i,r]

theorem match_iff (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h d : ℝ) :
    fromFlux f c g d c = mixed f c L d h c ↔ d = deriv (solve f 0 L g h) c := by
  rw [← sub_eq_zero, trace_gap hf hc hl, mul_eq_zero, or_iff_right (hc.trans hl).ne',
    sub_eq_zero]

def adjust (L c j : ℝ) :=
  deriv (correctLeft (j/c)) c - deriv (correctRight L (j/(L-c))) c

theorem dirichlet_corrections (hc : 0 < c) (hl : c < L) (j : ℝ) :
    Solves (fun _ => 0) 0 c (correctLeft (j/c)) ∧ correctLeft (j/c) 0 = 0 ∧
    correctLeft (j/c) c = j ∧ Solves (fun _ => 0) c L (correctRight L (j/(L-c))) ∧
    correctRight L (j/(L-c)) c = j ∧ correctRight L (j/(L-c)) L = 0 := by
  obtain ⟨a,_,b,_⟩ := correction_data L c (j/c)
  obtain ⟨_,d,_,e,_⟩ := correction_data L c (j/(L-c))
  exact ⟨a,b,mul_div_cancel₀ _ hc.ne',d,mul_div_cancel₀ _ (sub_pos.mpr hl).ne',e⟩

theorem adjustment (L c j : ℝ) : adjust L c j = j/c + j/(L-c) := by
  rw [adjust, sub_eq_add_neg, (correction_data L c (j/c)).2.2.2.2.1,
    (correction_data L c (j/(L-c))).2.2.2.2.2]

def update (f : ℝ → ℝ) (L c g h θ d : ℝ) :=
  d - θ * adjust L c (fromFlux f c g d c - mixed f c L d h c)

theorem dual_error (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h θ d : ℝ) :
    update f L c g h θ d - deriv (solve f 0 L g h) c =
      (1-θ/(c*(L-c)/L^2))*(d-deriv (solve f 0 L g h) c) := by
  rw [update, adjustment, trace_gap hf hc hl, div_div_eq_mul_div]
  have hp := sub_pos.mpr hl
  field_simp
  ring

theorem dual_range (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h θ : ℝ) :
    (∀ d, Tendsto (fun n : ℕ => (update f L c g h θ)^[n] d) atTop
      (𝓝 (deriv (solve f 0 L g h) c))) ↔ 0 < θ ∧ θ < 2*(c*(L-c)/L^2) :=
  converges_iff (div_pos (mul_pos hc (sub_pos.mpr hl)) (pow_pos (hc.trans hl) 2))
    (dual_error hf hc hl g h θ)

theorem primal_dual (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h θ e : ℝ) :
    let d := deriv (solve f 0 L g h) c
    let t := solve f 0 L g h c
    update f L c g h θ (d+e) - d = nn f L c g h θ (t+e) - t := by
  dsimp only
  rw [dual_error hf hc hl, nn_error hf hc hl, add_sub_cancel_left, add_sub_cancel_left]

end DDM.Dual
