module
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
/-! Positive forms and exact removal of one direction, including singular pivots.
The short is characterized by order, as in Sebestyén–Tarcsay–Titkos, Lemma 1.1. -/
noncomputable section
namespace DDM.Probes

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := LinearMap.BilinForm ℝ V
abbrev Load (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] ℝ

def Pos (D : Form V) : Prop := D.IsSymm ∧ ∀ x, 0 ≤ D x x

def Fits (L U A : Form V) : Prop := Pos (A-L) ∧ Pos (U-A)

variable {L U A B D : Form V}

theorem pos_zero : Pos (0 : Form V) := by
  exact ⟨⟨fun _ _ => rfl⟩, fun _ => le_rfl⟩

theorem Pos.sum (h : Pos A) (k : Pos B) : Pos (A+B) :=
  ⟨h.1.add k.1, fun x => add_nonneg (h.2 x) (k.2 x)⟩

theorem Fits.gap (h : Fits L U A) : Pos (U-L) := by
  convert h.2.sum h.1 using 1
  abel

theorem Pos.bounds (h : Pos (A-B)) (x : V) : B x x ≤ A x x :=
  sub_nonneg.mp (h.2 x)

theorem Pos.expand (h : Pos D) (v x : V) (s t : ℝ) :
    D (s • v + t • x) (s • v + t • x) =
      s^2 * D v v + 2*s*t * D v x + t^2 * D x x := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h.1.eq x v]
  ring

theorem Pos.zero_action (h : Pos D) {v : V} (hv : D v v = 0) : D v = 0 := by
  apply LinearMap.ext
  intro x
  change D v x = 0
  have k := h.2 ((-(D x x+1)) • v + (D v x) • x)
  rw [h.expand, hv] at k
  by_contra hn
  have ha : 0 < (D v x)^2 * (D x x + 2) :=
    mul_pos (sq_pos_of_ne_zero hn) (by linarith [h.2 x])
  linarith only [ha,k]

theorem Pos.cauchy (h : Pos D) (v x : V) :
    (D v x)^2 ≤ D v v * D x x := by
  rcases (h.2 v).eq_or_lt with e | hp
  · rw [h.zero_action e.symm]
    simp
  have k := h.2 ((-(D v x)) • v + (D v v) • x)
  rw [h.expand] at k
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [k]

/-- The rank-one minimum for a feasible column. Feasibility matters at a zero pivot. -/
def spike (v : V) (f : Load V) : Form V := (f v)⁻¹ • f.smulRight f

theorem spike_apply (v : V) (f : Load V) (x y : V) :
    spike v f x y = f x * f y / f v := by
  simp only [spike, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem spike_pos {v : V} {f : Load V} (hf : 0 ≤ f v) : Pos (spike v f) := by
  constructor
  · constructor
    intro x y
    rw [spike_apply, spike_apply, mul_comm (f x)]
  intro x
  rw [spike_apply]
  exact div_nonneg (mul_self_nonneg _) hf

theorem spike_action (v : V) (f : Load V) (hf : f v = 0 → f = 0) :
    spike v f v = f := by
  apply LinearMap.ext
  intro x
  rw [spike_apply]
  by_cases h : f v = 0
  · simp [hf h]
  field_simp

def short (D : Form V) (v : V) : Form V := D - spike v (D v)

theorem Pos.short_pos (h : Pos D) (v : V) : Pos (short D v) := by
  refine ⟨h.1.sub (spike_pos (h.2 v)).1, ?_⟩
  intro x
  change 0 ≤ D x x - spike v (D v) x x
  rw [spike_apply, sub_nonneg, ← sq]
  rcases (h.2 v).eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact h.2 x
  rw [div_le_iff₀ hp, mul_comm (D x x)]
  exact h.cauchy v x

theorem Pos.short_kills (h : Pos D) (v : V) : short D v v = 0 := by
  rw [short, LinearMap.sub_apply, spike_action v (D v) h.zero_action, sub_self]

theorem Pos.short_below (h : Pos D) (v : V) : Pos (D - short D v) := by
  convert spike_pos (h.2 v) using 1
  unfold short
  abel

/-- The largest positive minorant whose column at v is zero. -/
theorem short_greatest (h : Pos (D-A)) {v : V} (hv : A v = 0) :
    Pos (short D v - A) := by
  have e : (D-A) v = D v := by rw [LinearMap.sub_apply, hv, sub_zero]
  have k := h.short_pos v
  rw [short, e] at k
  convert k using 1
  unfold short
  abel

theorem short_mono (ha : Pos A) (h : Pos (B-A)) (v : V) :
    Pos (short B v - short A v) := by
  apply short_greatest _ (ha.short_kills v)
  convert h.sum (ha.short_below v) using 1
  abel

end DDM.Probes
