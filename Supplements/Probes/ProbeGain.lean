module
public import ReactionData
public import WorkRadius

@[expose] public section
/-! Loss of uncertainty at a measurement. The midpoint action is least informative. -/
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A B D : Form V}

def middle (L U : Form V) : Form V := (2:ℝ)⁻¹ • (L+U)

theorem middle_apply (L U : Form V) (x g : V) :
    middle L U x g = center L U x g := by
  simp only [middle,center,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  ring

theorem halves (L U : Form V) :
    middle L U - L = (2:ℝ)⁻¹ • (U-L) ∧
    U - middle L U = (2:ℝ)⁻¹ • (U-L) := by
  constructor <;> apply LinearMap.ext <;> intro x <;> apply LinearMap.ext <;> intro y <;>
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,middle_apply,center] <;> ring

theorem half_pos (h : Pos D) : Pos ((2:ℝ)⁻¹ • D) := by
  constructor
  · constructor
    intro x y
    simp only [LinearMap.smul_apply, h.1.eq x y]
  intro x
  simp only [LinearMap.smul_apply,smul_eq_mul]
  exact mul_nonneg (by norm_num) (h.2 x)

theorem midpoint_fits (h : Pos (U-L)) : Fits L U (middle L U) := by
  rw [Fits, (halves L U).1,(halves L U).2]
  exact ⟨half_pos h,half_pos h⟩

def residualGap (L U : Form V) (v : V) (y : Load V) : Form V :=
  upper U v y - lower L v y

theorem split_gap (L U A : Form V) (v : V) :
    residualGap L U v (A v) = short (A-L) v + short (U-A) v := by
  rw [← lower_short, ← upper_short, residualGap]
  abel

/-- Uniform bound in positive-form order. It holds for all test vectors at once. -/
theorem Fits.after_le (h : Fits L U A) (v : V) :
    Pos (short (U-L) v - residualGap L U v (A v)) := by
  rw [split_gap]
  apply short_greatest
  · convert (h.1.short_below v).sum (h.2.short_below v) using 1
    abel
  rw [LinearMap.add_apply,h.1.short_kills,h.2.short_kills,zero_add]

theorem short_halves (D : Form V) (v : V) :
    short ((2:ℝ)⁻¹ • D) v + short ((2:ℝ)⁻¹ • D) v = short D v := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [short,LinearMap.add_apply,LinearMap.sub_apply,spike_apply,
    LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem midpoint_gap (L U : Form V) (v : V) :
    residualGap L U v (middle L U v) = short (U-L) v := by
  rw [split_gap,(halves L U).1,(halves L U).2,short_halves]

def bonus (a b p q : ℝ) := (b*p-a*q)^2 / (a*b*(a+b))

theorem bonus_identity {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : a = 0 → p = 0) (hq : b = 0 → q = 0) :
    p^2/a + q^2/b - (p+q)^2/(a+b) = bonus a b p q := by
  obtain (za|pa) := ha.eq_or_lt
  · have h := hp za.symm
    simp [bonus,← za,h]
  obtain (zb|pb) := hb.eq_or_lt
  · have h := hq zb.symm
    simp [bonus,← zb,h]
  have ht : 0 < a+b := add_pos pa pb
  unfold bonus
  field_simp
  ring

theorem bonus_zero_iff {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : a = 0 → p = 0) (hq : b = 0 → q = 0) :
    bonus a b p q = 0 ↔ b*p = a*q := by
  obtain (za|pa) := ha.eq_or_lt
  · simp [bonus,← za,hp za.symm]
  obtain (zb|pb) := hb.eq_or_lt
  · simp [bonus,← zb,hq zb.symm]
  have h : a*b*(a+b) ≠ 0 := (mul_pos (mul_pos pa pb) (add_pos pa pb)).ne'
  simp [bonus,div_eq_zero_iff,h,sub_eq_zero]

theorem short_apply (D : Form V) (v w : V) :
    short D v w w = D w w - (D v w)^2/(D v v) := by
  simp only [short,LinearMap.sub_apply,spike_apply,sq]

theorem extra_reduction (ha : Pos A) (hb : Pos B) (v w : V) :
    short (A+B) v w w - (short A v w w + short B v w w) =
      bonus (A v v) (B v v) (A v w) (B v w) := by
  have h := bonus_identity (p:=A v w) (q:=B v w) (ha.2 v) (hb.2 v)
    (fun e => by rw [ha.zero_action e]; rfl)
    (fun e => by rw [hb.zero_action e]; rfl)
  simp only [short_apply,LinearMap.add_apply]
  rw [← h]
  ring

theorem Fits.observed_gain (h : Fits L U A) (v w : V) :
    let P := A-L
    let Q := U-A
    short (U-L) v w w - residualGap L U v (A v) w w =
      bonus (P v v) (Q v v) (P v w) (Q v w) := by
  dsimp only
  have e : (A-L)+(U-A) = U-L := by abel
  have k := extra_reduction h.1 h.2 v w
  rw [e] at k
  rw [split_gap,LinearMap.add_apply,LinearMap.add_apply]
  exact k

/-- A robust rejection test for a scalar forecast after any consistent history. -/
theorem forecast_after {xs : Samples V} {P Q : Form V}
    (hc : condition L U xs = some (P,Q)) (x g : V) (p ε : ℝ) :
    (∀ A, Fits L U A → Agrees A xs → |A x g - p| ≤ ε) ↔
      |center P Q x g - p| + radius (Q-P) x g ≤ ε := by
  obtain ⟨hp,hs⟩ := condition_exact hc
  rw [← guarantee_iff hp]
  simp only [hs,and_imp]

end DDM.Probes
