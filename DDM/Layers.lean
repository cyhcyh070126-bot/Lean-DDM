module

public import DDM.Transmission

@[expose] public section
/-! Two materials in one dimension. Both derivatives point right.
The inputs p and s are the two continuous sources normalized for u'' = p, v'' = s.
Classical derivatives at the endpoints use extensions, as in Poisson.Solves. -/
open Set Filter Topology DDM.Poisson DDM.Transmission
noncomputable section
namespace DDM.Layers

def Pair (p s : ℝ → ℝ) (c L k j g h : ℝ) (u v : ℝ → ℝ) : Prop :=
  Solves p 0 c u ∧ Solves s c L v ∧ u 0 = g ∧ v L = h ∧ u c = v c ∧
    k * deriv u c = j * deriv v c

def left (p : ℝ → ℝ) (c g t : ℝ) := solve p 0 c g t
def right (p s : ℝ → ℝ) (c L k j g h t : ℝ) :=
  mixed s c L (k / j * deriv (left p c g t) c) h
def ratio (c L k j : ℝ) := k * (L-c) / (j*c)
def exact (p s : ℝ → ℝ) (c L k j g h : ℝ) :=
  right p s c L k j g h 0 c / (1 + ratio c L k j)
def step (p s : ℝ → ℝ) (c L k j g h ω t : ℝ) :=
  (1-ω)*t + ω*right p s c L k j g h t c

variable {p s : ℝ → ℝ} {c L k j x : ℝ}

theorem positive (hc : 0 < c) (hl : c < L) (hk : 0 < k) (hj : 0 < j) :
    0 < ratio c L k j :=
  div_pos (mul_pos hk (sub_pos.mpr hl)) (mul_pos hj hc)

theorem fields (hp : Continuous p) (hs : Continuous s) (hc : 0 < c)
    (L k j g h t z : ℝ) :
    (∀ x ∈ Icc 0 c, left p c g t x - left p c g z x = x/c * (t-z)) ∧
    (∀ x ∈ Icc c L, right p s c L k j g h t x - right p s c L k j g h z x =
      (x-L)*(k/j*((t-z)/c))) := by
  have e := slope_gap hc (equation hp 0 c g t) (equation hp 0 c g z)
    (right_mem_Icc.mpr hc.le)
  simp only [at_left,at_right p hc,sub_self,sub_zero] at e
  constructor
  · intro x hx
    simpa only [left,at_left,at_right p hc,sub_self,mul_zero,zero_add,sub_zero] using
      interpolation hc (equation hp 0 c g t) (equation hp 0 c g z) hx
  · intro x hx
    obtain ⟨a,b,d⟩ := mixed_data hs c L (k/j*deriv (left p c g t) c) h
    obtain ⟨a',b',d'⟩ := mixed_data hs c L (k/j*deriv (left p c g z) c) h
    rw [right,right,mixed_error a a' (d.trans d'.symm) hx,b,b',← mul_sub,left,left,e]

theorem trace_gap (hp : Continuous p) (hs : Continuous s) (hc : 0 < c) (hl : c < L)
    (k j g h t z : ℝ) :
    right p s c L k j g h t c - right p s c L k j g h z c =
      -ratio c L k j * (t-z) := by
  rw [(fields hp hs hc L k j g h t z).2 c (left_mem_Icc.mpr hl.le), ratio]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem fixed_iff (hp : Continuous p) (hs : Continuous s) (hc : 0 < c) (hl : c < L)
    (hk : 0 < k) (hj : 0 < j) (g h t : ℝ) :
    right p s c L k j g h t c = t ↔ t = exact p s c L k j g h := by
  have hpos := add_pos zero_lt_one (positive hc hl hk hj)
  rw [exact,eq_div_iff hpos.ne']
  have e := trace_gap hp hs hc hl k j g h t 0
  constructor <;> intro a <;> linarith only [a,e]

theorem solution (hp : Continuous p) (hs : Continuous s) (hc : 0 < c) (hl : c < L)
    (hk : 0 < k) (hj : 0 < j) (g h : ℝ) :
    let z := exact p s c L k j g h
    let U := left p c g z
    let V := right p s c L k j g h z
    Pair p s c L k j g h U V ∧
      ∀ u v, Pair p s c L k j g h u v → EqOn u U (Icc 0 c) ∧ EqOn v V (Icc c L) := by
  intro z U V
  constructor
  · obtain ⟨a,b,d⟩ := mixed_data hs c L (k / j * deriv U c) h
    refine ⟨equation hp 0 c g z,a,at_left p 0 c g z,d,
      (at_right p hc g z).trans (((fixed_iff hp hs hc hl hk hj g h z).2 rfl).symm),?_⟩
    change k * deriv U c = j * deriv (mixed s c L (k / j * deriv U c) h) c
    rw [b]
    field_simp
  · rintro u v ⟨a,b,d,e,f,i⟩
    have grad := slope_gap hc a (equation hp 0 c g (u c)) (right_mem_Icc.mpr hc.le)
    simp only [d,at_left,at_right p hc,sub_self,zero_div] at grad
    obtain ⟨a',b',d'⟩ := mixed_data hs c L (k / j * deriv (left p c g (u c)) c) h
    have e1 : EqOn v (right p s c L k j g h (u c)) (Icc c L) := by
      refine mixed_unique b a' ?_ (e.trans d'.symm)
      rw [right,b',left,← sub_eq_zero.mp grad]
      field_simp
      linarith only [i]
    have hz : u c = z := (fixed_iff hp hs hc hl hk hj g h (u c)).mp
      ((e1 (left_mem_Icc.mpr hl.le)).symm.trans f.symm)
    rw [hz] at e1
    exact ⟨unique hc a (equation hp 0 c g z) (d.trans (at_left p 0 c g z).symm)
      (hz.trans (at_right p hc g z).symm),e1⟩

theorem one_round (hp : Continuous p) (hs : Continuous s) (hc : 0 < c) (hl : c < L)
    (hk : 0 < k) (hj : 0 < j) (g h ω t : ℝ) :
    let z := exact p s c L k j g h
    step p s c L k j g h ω t - z = (1-ω*(1+ratio c L k j))*(t-z) := by
  intro z
  have e := trace_gap hp hs hc hl k j g h t z
  rw [(fixed_iff hp hs hc hl hk hj g h z).mpr rfl] at e
  rw [step, sub_eq_iff_eq_add.mp e]
  ring

theorem optimal (hp : Continuous p) (hs : Continuous s) (hc : 0 < c) (hl : c < L)
    (hk : 0 < k) (hj : 0 < j) (g h t : ℝ) :
    step p s c L k j g h (1/(1+ratio c L k j)) t = exact p s c L k j g h := by
  apply sub_eq_zero.mp
  rw [one_round hp hs hc hl hk hj,div_mul_cancel₀ _ (add_pos zero_lt_one
    (positive hc hl hk hj)).ne', sub_self, zero_mul]

theorem trace_iff (hp : Continuous p) (hs : Continuous s) (hc : 0 < c) (hl : c < L)
    (hk : 0 < k) (hj : 0 < j) (g h ω : ℝ) :
    (∀ t, Tendsto (fun n : ℕ => (step p s c L k j g h ω)^[n] t) atTop
      (𝓝 (exact p s c L k j g h))) ↔ 0 < ω ∧ ω < 2/(1+ratio c L k j) := by
  have hpos := add_pos zero_lt_one (positive hc hl hk hj)
  rw [show 2/(1+ratio c L k j) = 2*(1/(1+ratio c L k j)) by ring]
  apply converges_iff (div_pos zero_lt_one hpos)
  intro t
  rw [one_div, div_inv_eq_mul]
  exact one_round hp hs hc hl hk hj g h ω t

theorem uniform_iff (hp : Continuous p) (hs : Continuous s) (hc : 0 < c) (hl : c < L)
    (hk : 0 < k) (hj : 0 < j) (g h ω : ℝ) :
    let z := exact p s c L k j g h
    let T := step p s c L k j g h ω
    (∀ t, TendstoUniformlyOn (fun n : ℕ => left p c g (T^[n] t)) (left p c g z)
      atTop (Icc 0 c) ∧
      TendstoUniformlyOn (fun n : ℕ => right p s c L k j g h (T^[n] t))
        (right p s c L k j g h z) atTop (Icc c L)) ↔
      0 < ω ∧ ω < 2/(1+ratio c L k j) := by
  intro z T
  rw [← trace_iff hp hs hc hl hk hj g h ω]
  constructor
  · intro lim t
    simpa only [left,at_right p hc] using (lim t).1.tendsto_at (right_mem_Icc.mpr hc.le)
  · intro lim t
    have bound := Metric.tendsto_nhds.mp (lim t)
    constructor
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε he
      filter_upwards [bound ε he] with n hn x hx
      rw [dist_comm, Real.dist_eq,(fields hp hs hc L k j g h _ z).1 x hx,abs_mul,
        abs_of_nonneg (div_nonneg hx.1 hc.le)]
      rw [Real.dist_eq] at hn
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hc).mpr hx.2)).trans_lt hn
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε he
      have pos := positive hc hl hk hj
      filter_upwards [bound _ (div_pos he pos)] with n hn x hx
      rw [dist_comm,Real.dist_eq,(fields hp hs hc L k j g h _ z).2 x hx,
          abs_mul,abs_mul,abs_of_pos (div_pos hk hj),abs_div,abs_of_pos hc,
          abs_of_nonpos (sub_nonpos.mpr hx.2)]
      rw [Real.dist_eq] at hn
      apply lt_of_le_of_lt _ ((lt_div_iff₀ pos).mp hn)
      change _ ≤ |T^[n] t - z| * ratio c L k j
      calc
        _ ≤ (L-c) * (k/j*(|T^[n] t - z|/c)) :=
          mul_le_mul_of_nonneg_right (by linarith [hx.1])
            (mul_nonneg (div_pos hk hj).le (div_nonneg (abs_nonneg _) hc.le))
        _ = _ := by simp only [ratio,div_eq_mul_inv,mul_inv]; ring

theorem half_fails (hp : Continuous p) (hs : Continuous s) (g h : ℝ) :
    ¬ ∀ t, Tendsto (fun n : ℕ => (step p s 1 2 3 1 g h (1/2))^[n] t) atTop
       (𝓝 (exact p s 1 2 3 1 g h)) := by
  rw [trace_iff hp hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [ratio]

end DDM.Layers
