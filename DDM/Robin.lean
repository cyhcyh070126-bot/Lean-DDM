module

public import DDM.Dual
public import DDM.Parallel
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Sequential two-domain Robin Schwarz, same positive impedance on each side.
The implemented solves use only local boundary data. -/
open Set Filter Topology DDM.Poisson DDM.Transmission DDM.Dual
noncomputable section
namespace DDM.Robin
variable {f v w : ℝ → ℝ} {L c p d : ℝ}

def plus (p c : ℝ) (v : ℝ → ℝ) := deriv v c + p*v c
def minus (p c : ℝ) (v : ℝ → ℝ) := -deriv v c + p*v c
def reflect (p d : ℝ) := (p*d-1)/(1+p*d)

def left (f : ℝ → ℝ) (c g p r : ℝ) :=
  solve f 0 c g (c*((r - plus p c (solve f 0 c g 0))/(1+p*c)))

def right (f : ℝ → ℝ) (L c h p s : ℝ) :=
  solve f c L ((L-c)*((s - minus p c (solve f c L 0 h))/(1+p*(L-c)))) h

def send (f : ℝ → ℝ) (c g p r : ℝ) := minus p c (left f c g p r)
def cycle (f : ℝ → ℝ) (L c g h p r : ℝ) := plus p c (right f L c h p (send f c g p r))

theorem denom (hp : 0 < p) (hd : 0 < d) : 0 < 1+p*d :=
  add_pos one_pos (mul_pos hp hd)

theorem incident_left (hc : 0 < c) (hv : Solves f 0 c v) (hw : Solves f 0 c w)
    (hg : v 0 = w 0) (p : ℝ) :
    plus p c v - plus p c w = (1+p*c)*(deriv v c - deriv w c) := by
  have eq := fixed_left_gap hv hw hg (right_mem_Icc.mpr hc.le)
  unfold plus
  linear_combination p * eq

theorem incident_right (hl : c < L) (hv : Solves f c L v) (hw : Solves f c L w)
    (hh : v L = w L) (p : ℝ) :
    minus p c v - minus p c w = (1+p*(L-c))*(deriv w c - deriv v c) := by
  have eq := mixed_error hv hw hh (left_mem_Icc.mpr hl.le)
  unfold minus
  linear_combination p * eq

theorem left_data (hf : Continuous f) (hc : 0 < c) (hp : 0 < p) (g r : ℝ) :
    Solves f 0 c (left f c g p r) ∧ left f c g p r 0 = g ∧ plus p c (left f c g p r) = r := by
  unfold left
  refine ⟨equation hf 0 c g _, at_left f 0 c g _, ?_⟩
  let z := (r - plus p c (solve f 0 c g 0))/(1+p*c)
  have eq := incident_left hc (equation hf 0 c g (c*z)) (equation hf 0 c g 0)
    ((at_left f 0 c g _).trans (at_left f 0 c g _).symm) p
  rw [slope_gap hc (equation hf 0 c g (c*z)) (equation hf 0 c g 0) (right_mem_Icc.mpr hc.le),
      at_left, at_left, at_right f hc, at_right f hc, sub_self, sub_zero, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ hc.ne'] at eq
  rw [show (1+p*c)*z = r - plus p c (solve f 0 c g 0) from mul_div_cancel₀ _ (denom hp hc).ne'] at eq
  exact sub_left_inj.mp eq

theorem right_data (hf : Continuous f) (hl : c < L) (hp : 0 < p) (h s : ℝ) :
    Solves f c L (right f L c h p s) ∧ right f L c h p s L = h ∧
      minus p c (right f L c h p s) = s := by
  unfold right
  refine ⟨equation hf c L _ h, at_right f hl _ h, ?_⟩
  let z := (s - minus p c (solve f c L 0 h))/(1+p*(L-c))
  have eq := incident_right hl (equation hf c L ((L-c)*z) h) (equation hf c L 0 h)
    ((at_right f hl _ h).trans (at_right f hl _ h).symm) p
  rw [slope_gap hl (equation hf c L 0 h) (equation hf c L ((L-c)*z) h) (left_mem_Icc.mpr hl.le),
      at_left, at_left, at_right f hl, at_right f hl, sub_self, zero_sub, zero_sub, neg_neg,
      mul_div_cancel_left₀ _ (sub_pos.mpr hl).ne'] at eq
  rw [show (1+p*(L-c))*z = s - minus p c (solve f c L 0 h) from
    mul_div_cancel₀ _ (denom hp (sub_pos.mpr hl)).ne'] at eq
  exact sub_left_inj.mp eq

theorem unique_left (hc : 0 < c) (hp : 0 < p) (hv : Solves f 0 c v) (hw : Solves f 0 c w)
    (hg : v 0 = w 0) (hi : plus p c v = plus p c w) : EqOn v w (Icc 0 c) := by
  have e := incident_left hc hv hw hg p
  rw [hi, sub_self] at e
  have k := (mul_eq_zero.mp e.symm).resolve_left (denom hp hc).ne'
  intro x hx
  exact sub_eq_zero.mp (by rw [fixed_left_gap hv hw hg hx,k,mul_zero])

theorem unique_right (hl : c < L) (hp : 0 < p) (hv : Solves f c L v) (hw : Solves f c L w)
    (hh : v L = w L) (hi : minus p c v = minus p c w) : EqOn v w (Icc c L) := by
  have e := incident_right hl hv hw hh p
  rw [hi, sub_self] at e
  have k := (mul_eq_zero.mp e.symm).resolve_left (denom hp (sub_pos.mpr hl)).ne'
  exact mixed_unique hv hw (sub_eq_zero.mp k).symm hh

theorem reflected_left (hc : 0 < c) (hp : 0 < p) (hv : Solves f 0 c v) (hw : Solves f 0 c w)
    (hg : v 0 = w 0) :
    minus p c v - minus p c w = reflect p c * (plus p c v - plus p c w) := by
  rw [incident_left hc hv hw hg, reflect, ← mul_assoc, div_mul_cancel₀ _ (denom hp hc).ne']
  have eq := fixed_left_gap hv hw hg (right_mem_Icc.mpr hc.le)
  unfold minus
  linear_combination p * eq

theorem reflected_right (hl : c < L) (hp : 0 < p) (hv : Solves f c L v) (hw : Solves f c L w)
    (hh : v L = w L) :
    plus p c v - plus p c w = reflect p (L-c) * (minus p c v - minus p c w) := by
  rw [incident_right hl hv hw hh, reflect, ← mul_assoc,
    div_mul_cancel₀ _ (denom hp (sub_pos.mpr hl)).ne']
  have eq := mixed_error hv hw hh (left_mem_Icc.mpr hl.le)
  unfold plus
  linear_combination p * eq

theorem round_error (hf : Continuous f) (hc : 0 < c) (hl : c < L) (hp : 0 < p)
    (g h r : ℝ) :
    cycle f L c g h p r - plus p c (solve f 0 L g h) =
      reflect p (L-c) * reflect p c * (r - plus p c (solve f 0 L g h)) := by
  obtain ⟨a,b,d⟩ := left_data hf hc hp g r
  obtain ⟨j,k,m⟩ := right_data hf hl hp h (send f c g p r)
  rw [cycle, reflected_right hl hp j (restrict (equation hf 0 L g h) hc.le le_rfl)
    (k.trans (at_right f (hc.trans hl) _ h).symm), m, send,
    reflected_left hc hp a (restrict (equation hf 0 L g h) le_rfl hl.le)
      (b.trans (at_left f 0 L g h).symm), d, mul_assoc]

theorem strict (hp : 0 < p) (hd : 0 < d) : |reflect p d| < 1 := by
  rw [reflect, abs_div, abs_of_pos (denom hp hd), div_lt_one (denom hp hd), abs_lt]
  have := mul_pos hp hd
  constructor <;> linarith

theorem limit (hf : Continuous f) (hc : 0 < c) (hl : c < L) (hp : 0 < p)
    (g h r : ℝ) :
    Tendsto (fun n : ℕ => (cycle f L c g h p)^[n] r) atTop
      (𝓝 (plus p c (solve f 0 L g h))) := by
  have small : |reflect p (L-c) * reflect p c| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (strict hp hc).le).trans_lt
      (strict hp (sub_pos.mpr hl))
  let z := plus p c (solve f 0 L g h)
  have eq : (fun n : ℕ => (cycle f L c g h p)^[n] r) =
      fun n : ℕ => (reflect p (L-c) * reflect p c)^n * (r-z) + z :=
    funext fun n => sub_eq_iff_eq_add.mp (powers (round_error hf hc hl hp g h) r n)
  rw [eq]
  simpa only [zero_mul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_iff.mpr small).mul_const (r-z)).add_const z

theorem transparent (hc : 0 < c) (hl : c < L) (hp : 0 < p) :
    reflect p (L-c) * reflect p c = 0 ↔ p = 1/(L-c) ∨ p = 1/c := by
  rw [mul_eq_zero, reflect, reflect, div_eq_zero_iff, div_eq_zero_iff,
    or_iff_left (denom hp hc).ne', or_iff_left (denom hp (sub_pos.mpr hl)).ne',
    sub_eq_zero, sub_eq_zero, eq_div_iff (sub_pos.mpr hl).ne', eq_div_iff hc.ne']

def simultaneous (f : ℝ → ℝ) (L c g h p : ℝ) (s : ℝ × ℝ) :=
  (plus p c (right f L c h p s.2), send f c g p s.1)

theorem parallel_error (hf : Continuous f) (hc : 0 < c) (hl : c < L) (hp : 0 < p)
    (g h : ℝ) (s : ℝ × ℝ) :
    let w := solve f 0 L g h
    let out := simultaneous f L c g h p s
    out.1 - plus p c w = reflect p (L-c) * (s.2 - minus p c w) ∧
    out.2 - minus p c w = reflect p c * (s.1 - plus p c w) := by
  obtain ⟨a,b,d⟩ := left_data hf hc hp g s.1
  obtain ⟨j,k,m⟩ := right_data hf hl hp h s.2
  dsimp only [simultaneous, send]
  rw [reflected_right hl hp j (restrict (equation hf 0 L g h) hc.le le_rfl)
    (k.trans (at_right f (hc.trans hl) _ h).symm), m,
    reflected_left hc hp a (restrict (equation hf 0 L g h) le_rfl hl.le)
      (b.trans (at_left f 0 L g h).symm), d]
  exact ⟨rfl,rfl⟩

theorem signed_limit {e : ℕ → ℝ} {q : ℝ} (hq : |q| < 1)
    (rule : ∀ n, e (n+2) = q*e n) : Tendsto e atTop (𝓝 0) := by
  have lim := DDM.Parallel.two_step_limit (e := fun n => |e n|) (abs_nonneg q) hq
    (fun k => by rw [rule, abs_mul])
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq, sub_zero]
  exact hn

theorem parallel_limit (hf : Continuous f) (hc : 0 < c) (hl : c < L) (hp : 0 < p)
    (g h : ℝ) (s : ℝ × ℝ) :
    let u := solve f 0 L g h
    Tendsto (fun n : ℕ => (simultaneous f L c g h p)^[n] s) atTop
      (𝓝 (plus p c u, minus p c u)) := by
  let F := simultaneous f L c g h p
  let seq (n : ℕ) := F^[n] s
  let u := solve f 0 L g h
  have step (n : ℕ) : seq (n+1) = F (seq n) := Function.iterate_succ_apply' F n s
  have small : |reflect p (L-c) * reflect p c| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (strict hp hc).le).trans_lt
      (strict hp (sub_pos.mpr hl))
  have r := parallel_error hf hc hl hp g h
  have l1 := signed_limit (e := fun n => (seq n).1 - plus p c u) small (fun n => by
    rw [step, step]
    exact ((r (F (seq n))).1.trans (by rw [(r (seq n)).2, mul_assoc])))
  have l2 := signed_limit (e := fun n => (seq n).2 - minus p c u) small (fun n => by
    rw [step, step]
    exact ((r (F (seq n))).2.trans (by rw [(r (seq n)).1, mul_comm (reflect p (L-c)) (reflect p c), mul_assoc])))
  have i := l1.add_const (plus p c u)
  have j := l2.add_const (minus p c u)
  simp only [sub_add_cancel, zero_add] at i j
  exact i.prodMk_nhds j

end DDM.Robin
