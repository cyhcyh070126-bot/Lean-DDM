module

public import DDM.Bar
public import DDM.Robust

@[expose] public section
/-! Bridge the uniform slope estimate to the scalar interface exchanges. -/
open Filter Topology FEMNO DDM.Robust
noncomputable section
namespace DDM.Coupling

def dn (D N f ω : ℝ) (bias : ℝ → ℝ) (x : ℝ) := step D N f ω x (bias x)

theorem dn_form {N : ℝ} (hn : 0 < N) (D f ω : ℝ) (bias : ℝ → ℝ) :
    dn D N f ω bias = mix (1-ω/N*(D+N)) (ω/N) (ω/N*f) bias := by
  funext x
  unfold dn step raw mix
  field_simp
  ring

theorem dn_worst {N ω L : ℝ} (D f : ℝ) (hn : 0 < N) (hw : 0 < ω) (hl : 0 ≤ L) :
    (∃ r : ℝ, r < 1 ∧ ∀ b, Slope L b → Slope r (dn D N f ω b)) ↔
    L < D+N ∧ ω*(D+N+L) < 2*N := by
  simp only [dn_form hn, sharp _ _ _ hl]
  have he (v : ℝ) : (∃ r : ℝ, r < 1 ∧ v ≤ r) ↔ v < 1 :=
    ⟨fun ⟨_, h, e⟩ => lt_of_le_of_lt e h, fun h => ⟨v,h,le_rfl⟩⟩
  rw [he, dn_region (div_pos hw hn), div_mul_eq_mul_div, div_lt_iff₀ hn]

theorem dn_limit {D N f ω z L : ℝ} (hn : 0 < N) (hw : 0 < ω) (hl : 0 ≤ L)
    (hs : L < D+N) (range : ω*(D+N+L) < 2*N) (hz : force D N f z = 0)
    {b : ℝ → ℝ} (hb : Slope L b) (hzero : b z = 0) (x : ℝ) :
    Tendsto (fun n : ℕ => |(dn D N f ω b)^[n] x-z|) atTop (𝓝 0) := by
  rw [dn_form hn]
  apply anchored _ _ _ hb hl _ hzero _ x
  · unfold force at hz
    rw [← sub_eq_zero.mp hz]
    ring
  · apply (dn_region (div_pos hw hn)).mpr
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn]
    exact ⟨hs,range⟩

/-- The first trace is learned. The second subdomain is solved exactly. -/
def overlap (α β : ℝ) (bias : ℝ → ℝ) (x : ℝ) := β*(α*x+bias x)

theorem overlap_exact (length a b x : ℝ) :
    overlap (b/a) ((length-a)/(length-b)) (fun _ => 0) x = sweep length a b x := by
  simp [overlap, sweep, leftTrace, rightTrace]

theorem overlap_worst {α β L : ℝ} (ha : 0 ≤ α) (hb : 0 < β) (hl : 0 ≤ L) :
    (∃ r : ℝ, r < 1 ∧ ∀ b, Slope L b → Slope r (overlap α β b)) ↔
    L < 1/β-α := by
  have form (b : ℝ → ℝ) : overlap α β b = mix (β*α) (-β) 0 b := by
    funext x
    unfold overlap mix
    ring
  rw [← overlap_region ha hb]
  simp only [form, sharp _ _ _ hl]
  exact ⟨fun ⟨_, h, e⟩ => lt_of_le_of_lt e h, fun h => ⟨_,h,le_rfl⟩⟩

/-- For symmetric overlap δ on a unit interval the unperturbed trace gains
are both (1-δ)/(1+δ). The threshold is for absolute displacement slope error. -/
theorem symmetric_threshold {δ L : ℝ} (hd : 0 < δ) (ht : δ < 1) (hl : 0 ≤ L) :
    (∃ r : ℝ, r < 1 ∧ ∀ b, Slope L b →
      Slope r (overlap ((1-δ)/(1+δ)) ((1-δ)/(1+δ)) b)) ↔
    L < 4*δ/(1-δ^2) := by
  have h1 : 0 < 1-δ := by linarith
  have h2 : 0 < 1+δ := by linarith
  have h3 : 0 < 1-δ^2 := by nlinarith [mul_pos h1 h2]
  have p := div_pos h1 h2
  rw [overlap_worst p.le p hl]
  have he : 1 / ((1-δ)/(1+δ)) - (1-δ)/(1+δ) = 4*δ/(1-δ^2) := by
    field_simp
    ring
  rw [he]

end DDM.Coupling
