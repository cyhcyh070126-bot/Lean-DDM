module

public import DDM.Schwarz
public import DDM.Transmission

@[expose] public section
/-! Conversions between old-value and new-value weights and between
two normalizations of the Neumann correction. -/
open Filter Topology DDM.Poisson DDM.Transmission
noncomputable section
namespace DDM.Conventions

def halfJump (f : ℝ → ℝ) (L c g h ρ t : ℝ) :=
  t - ρ * (correctLeft (jump f L c g h t/2) c + correctRight L (jump f L c g h t/2) c)

variable {f : ℝ → ℝ} {c L : ℝ}

theorem conversion (f : ℝ → ℝ) (L c g h ρ : ℝ) :
    halfJump f L c g h ρ = nn f L c g h (ρ/2) := by
  funext t
  unfold halfJump nn correctLeft correctRight
  ring

theorem half_range (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h ρ : ℝ) :
    (∀ t, Tendsto (fun n : ℕ => (halfJump f L c g h ρ)^[n] t) atTop
      (𝓝 (solve f 0 L g h c))) ↔ 0 < ρ ∧ ρ < 4*(c*(L-c)/L^2) := by
  rw [conversion, nn_range hf hc hl]
  constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith

theorem half_optimal (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    halfJump f L c g h (2*(c*(L-c)/L^2)) t = solve f 0 L g h c := by
  rw [conversion, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), nn_optimal hf hc hl]

def oldWeight (f : ℝ → ℝ) (L c g h θ t : ℝ) :=
  θ*t + (1-θ)*response f L c g h t c

theorem complement (f : ℝ → ℝ) (L c g h θ : ℝ) :
    oldWeight f L c g h θ = dn f L c g h (1-θ) := by
  funext t
  rw [oldWeight, dn, sub_sub_cancel]

theorem old_optimal (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h t : ℝ) :
    oldWeight f L c g h (1-c/L) t = solve f 0 L g h c := by
  rw [complement, sub_sub_cancel, dn_optimal hf hc hl]

theorem raw_threshold (hf : Continuous f) (hc : 0 < c) (hl : c < L) (g h : ℝ) :
    (∀ t, Tendsto (fun n : ℕ => (dn f L c g h 1)^[n] t) atTop (𝓝 (solve f 0 L g h c)))
      ↔ L/2 < c := by
  rw [dn_range hf hc hl, and_iff_right one_pos, ← mul_div_assoc, lt_div_iff₀ (hc.trans hl)]
  constructor <;> intro H <;> linarith

theorem gap {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a < L) :
    1 - FEMNO.overlapFactor L a b = L*(a-b)/(a*(L-b)) := by
  have pa := hb.trans_le hba
  have pb := sub_pos.mpr (hba.trans_lt ha)
  unfold FEMNO.overlapFactor
  field_simp
  ring

def symmetric (d : ℝ) := FEMNO.overlapFactor 1 ((1+d)/2) ((1-d)/2)

theorem symmetric_rate {d : ℝ} (hd : 0 ≤ d) :
    symmetric d = ((1-d)/(1+d))^2 := by
  have h : 0 < 1+d := by linarith
  rw [symmetric, FEMNO.overlapFactor, show 1-(1+d)/2 = (1-d)/2 by ring,
    show 1-(1-d)/2 = (1+d)/2 by ring, sq]
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem wider {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j < 1) :
    symmetric j < symmetric i := by
  have a : 0 < 1+i := by linarith
  have b : 0 < 1+j := by linarith
  have w : (1-j)/(1+j) < (1-i)/(1+i) := (div_lt_div_iff₀ b a).mpr (by nlinarith)
  rw [symmetric_rate (hi.trans hij.le), symmetric_rate hi]
  exact pow_lt_pow_left₀ w (div_nonneg (sub_nonneg.mpr hj.le) b.le) (by decide)

end DDM.Conventions
