module

public import DDM.Poisson
public import DDM.Bar
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
/-! Sequential Dirichlet transmission. The input is the old value at a.
All concrete local solves include the load and nonzero exterior data. -/
open Set Filter Topology DDM.Poisson
noncomputable section
namespace DDM.Schwarz

def advance (f : ℝ → ℝ) (L a b g h t : ℝ) :=
  solve f b L (solve f 0 a g t b) h a

def traceAt (f : ℝ → ℝ) (L a b g h t : ℝ) (n : ℕ) :=
  (advance f L a b g h)^[n] t

def first (f : ℝ → ℝ) (L a b g h t : ℝ) (n : ℕ) :=
  solve f 0 a g (traceAt f L a b g h t n)

def second (f : ℝ → ℝ) (L a b g h t : ℝ) (n : ℕ) :=
  solve f b L (first f L a b g h t n b) h

variable {f : ℝ → ℝ} {a b L x : ℝ}

theorem left_error (hf : Continuous f) (ha : 0 < a) (hl : a ≤ L)
    (g h t : ℝ) (hx : x ∈ Icc 0 a) :
    solve f 0 a g t x - solve f 0 L g h x = x/a*(t - solve f 0 L g h a) := by
  have e := interpolation ha (equation hf 0 a g t)
    (restrict (equation hf 0 L g h) le_rfl hl) hx
  simpa only [at_left, at_right f ha, sub_zero, sub_self, mul_zero, zero_add] using e

theorem right_error (hf : Continuous f) (hb : 0 ≤ b) (hl : b < L)
    (g h s : ℝ) (hx : x ∈ Icc b L) :
    solve f b L s h x - solve f 0 L g h x = (L-x)/(L-b)*(s - solve f 0 L g h b) := by
  have e := interpolation hl (equation hf b L s h)
    (restrict (equation hf 0 L g h) hb le_rfl) hx
  simpa only [at_left, at_right f hl, at_right f (hb.trans_lt hl), sub_self,
    mul_zero, add_zero] using e

theorem transfer (hf : Continuous f) (hb : 0 < b) (hba : b ≤ a) (ha : a < L)
    (g h t : ℝ) :
    advance f L a b g h t - solve f 0 L g h a =
      FEMNO.overlapFactor L a b * (t - solve f 0 L g h a) := by
  rw [advance, right_error hf hb.le (hba.trans_lt ha) g h _ ⟨hba,ha.le⟩,
    left_error hf (hb.trans_le hba) ha.le g h _ ⟨hb.le,hba⟩, FEMNO.overlapFactor]
  ring

theorem geometric (hf : Continuous f) (hb : 0 < b) (hba : b ≤ a) (ha : a < L)
    (g h t : ℝ) (n : ℕ) :
    traceAt f L a b g h t n - solve f 0 L g h a =
      FEMNO.overlapFactor L a b ^ n * (t - solve f 0 L g h a) := by
  unfold traceAt
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', transfer hf hb hba ha, ih, pow_succ']; ring

theorem no_overlap (f : ℝ → ℝ) (ha : 0 < a) (L g h t : ℝ) :
    advance f L a a g h t = t := by
  rw [advance, at_left, at_right f ha]

theorem stagnation (f : ℝ → ℝ) (ha : 0 < a) (L g h t : ℝ) (n : ℕ) :
    traceAt f L a a g h t n = t := by
  exact Function.iterate_fixed (no_overlap f ha L g h t) n

theorem ratio (hb : 0 < b) (hba : b < a) (ha : a < L) :
    0 < FEMNO.overlapFactor L a b ∧ FEMNO.overlapFactor L a b < 1 :=
  ⟨(FEMNO.overlap_decay hb hba ha).1, (FEMNO.overlap_decay hb hba ha).2.1⟩

theorem trace_limit (hf : Continuous f) (hb : 0 < b) (hba : b < a) (ha : a < L)
    (g h t : ℝ) :
    Tendsto (traceAt f L a b g h t) atTop (𝓝 (solve f 0 L g h a)) := by
  obtain ⟨p,q⟩ := ratio hb hba ha
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one p.le q
  have eq : traceAt f L a b g h t = fun n =>
      FEMNO.overlapFactor L a b ^ n * (t - solve f 0 L g h a) + solve f 0 L g h a :=
    funext fun n => sub_eq_iff_eq_add.mp (geometric hf hb hba.le ha g h t n)
  rw [eq]
  simpa only [zero_mul, zero_add] using
    (lim.mul_const (t - solve f 0 L g h a)).add_const (solve f 0 L g h a)

theorem overlap_iff (hf : Continuous f) (hb : 0 < b) (hba : b ≤ a) (ha : a < L)
    (g h : ℝ) :
    (∀ t, Tendsto (traceAt f L a b g h t) atTop (𝓝 (solve f 0 L g h a))) ↔ b < a := by
  refine ⟨fun H => ?_, fun hlt => trace_limit hf hb hlt ha g h⟩
  rcases hba.eq_or_lt with eq|lt
  · subst b
    let z := solve f 0 L g h a
    have fixed : traceAt f L a a g h (z+1) = fun _ => z+1 :=
      funext (stagnation f hb L g h (z+1))
    have lim := H (z+1)
    rw [fixed] at lim
    have bad : z+1 = z := tendsto_nhds_unique tendsto_const_nhds lim
    linarith
  · exact lt

theorem weight_bound {s d : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hd : 0 < d)
    (e : ℝ) : |s/d*e| ≤ |e| := by
  rw [abs_mul, abs_of_nonneg (div_nonneg hs hd.le)]
  exact mul_le_of_le_one_left (abs_nonneg e) ((div_le_one hd).mpr hsd)

theorem left_bound (hf : Continuous f) (ha : 0 < a) (hl : a ≤ L)
    (g h t : ℝ) (hx : x ∈ Icc 0 a) :
    |solve f 0 a g t x - solve f 0 L g h x| ≤ |t - solve f 0 L g h a| := by
  rw [left_error hf ha hl g h t hx]
  exact weight_bound hx.1 hx.2 ha _

theorem right_bound (hf : Continuous f) (hb : 0 ≤ b) (hl : b < L)
    (g h t : ℝ) (hx : x ∈ Icc b L) :
    |solve f b L t h x - solve f 0 L g h x| ≤ |t - solve f 0 L g h b| := by
  rw [right_error hf hb hl g h t hx]
  exact weight_bound (sub_nonneg.mpr hx.2) (sub_le_sub_left hx.1 L) (sub_pos.mpr hl) _

theorem uniform (hf : Continuous f) (hb : 0 < b) (hba : b < a) (ha : a < L)
    (g h t : ℝ) :
    TendstoUniformlyOn (first f L a b g h t) (solve f 0 L g h) atTop (Icc 0 a) ∧
    TendstoUniformlyOn (second f L a b g h t) (solve f 0 L g h) atTop (Icc b L) := by
  have lim := Metric.tendsto_nhds.mp (trace_limit hf hb hba ha g h t)
  have h1 := hb.trans hba
  have h2 := hba.trans ha
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [lim ε he] with n hn x hx
    rw [dist_comm, Real.dist_eq]
    rw [Real.dist_eq] at hn
    exact (left_bound hf h1 ha.le g h _ hx).trans_lt hn
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [lim ε he] with n hn x hx
    rw [dist_comm, Real.dist_eq]
    rw [Real.dist_eq] at hn
    exact (right_bound hf hb.le h2 g h _ hx).trans_lt
      ((left_bound hf h1 ha.le g h _ ⟨hb.le,hba.le⟩).trans_lt hn)

end DDM.Schwarz
