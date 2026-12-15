module

public import DDM.Maximum
public import DDM.Schwarz

@[expose] public section
/-! The one-dimensional rate becomes a comparison bound on two overlapping rectangles. -/
open Set Filter Topology DDM.Maximum
noncomputable section
namespace DDM.Strips

def Faces (l r H : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Harmonic l r H u ∧ ∀ x ∈ Icc l r, u (x,0) = 0 ∧ u (x,H) = 0

def Exchange (L a b H : ℝ) (U V : ℕ → ℝ × ℝ → ℝ) : Prop :=
  ∀ n, Faces 0 a H (U n) ∧ Faces b L H (V n) ∧
    ∀ y ∈ Icc 0 H, U n (0,y) = 0 ∧ V n (L,y) = 0 ∧
      V n (b,y) = U n (b,y) ∧ U (n+1) (a,y) = V n (a,y)

variable {L a b H M x y : ℝ} {u : ℝ × ℝ → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}

theorem from_right (ha : 0 < a) (hm : 0 ≤ M) (hu : Faces 0 a H u)
    (bd : ∀ t ∈ Icc 0 H, u (0,t) = 0 ∧ |u (a,t)| ≤ M)
    (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 H) : |u (x,y)| ≤ x/a*M := by
  have barrier : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 H,
      s=0 ∨ s=a ∨ t=0 ∨ t=H → |u (s,t)| ≤ M/a*s+0 := by
    intro s i t j side
    have pos : 0 ≤ M/a*s+0 := by
      rw [add_zero]
      exact mul_nonneg (div_nonneg hm ha.le) i.1
    rcases side with e|e|e|e
    · rw [e, (bd t j).1, abs_zero, mul_zero, add_zero]
    · rw [e, add_zero, div_mul_cancel₀ _ ha.ne']
      exact (bd t j).2
    · rw [e, (hu.2 s i).1, abs_zero]; exact pos
    · rw [e, (hu.2 s i).2, abs_zero]; exact pos
  exact (compare_abs le_rfl hu.1 (M/a) 0 barrier hx hy).trans_eq (by ring)

theorem from_left (hb : 0 ≤ b) (hl : b < L) (hm : 0 ≤ M) (hu : Faces b L H u)
    (bd : ∀ t ∈ Icc 0 H, u (L,t) = 0 ∧ |u (b,t)| ≤ M)
    (hx : x ∈ Icc b L) (hy : y ∈ Icc 0 H) : |u (x,y)| ≤ (L-x)/(L-b)*M := by
  have d := sub_pos.mpr hl
  have eq (s : ℝ) : (-(M/(L-b)))*s + M/(L-b)*L = (L-s)/(L-b)*M := by ring
  have barrier : ∀ s ∈ Icc b L, ∀ t ∈ Icc 0 H,
      s=b ∨ s=L ∨ t=0 ∨ t=H → |u (s,t)| ≤ (-(M/(L-b)))*s + M/(L-b)*L := by
    intro s i t j side
    rw [eq]
    have pos := mul_nonneg (div_nonneg (sub_nonneg.mpr i.2) d.le) hm
    rcases side with e|e|e|e
    · rw [e, div_self d.ne', one_mul]; exact (bd t j).2
    · rw [e, (bd t j).1, abs_zero, sub_self, zero_div, zero_mul]
    · rw [e, (hu.2 s i).1, abs_zero]; exact pos
    · rw [e, (hu.2 s i).2, abs_zero]; exact pos
  exact (compare_abs hb hu.1 _ _ barrier hx hy).trans_eq (eq x)

theorem half_cycle (hb : 0 < b) (hba : b < a) (ha : a < L)
    (h : Exchange L a b H U V) (n : ℕ) (hm : 0 ≤ M)
    (start : ∀ t ∈ Icc 0 H, |U n (a,t)| ≤ M) (hy : y ∈ Icc 0 H) :
    ∀ s ∈ Icc b L, |V n (s,y)| ≤ (L-s)/(L-b)*(b/a*M) := by
  intro s hs
  have pos := div_pos hb (hb.trans hba)
  apply from_left hb.le (hba.trans ha) (mul_nonneg pos.le hm) (h n).2.1 _ hs hy
  intro t ht
  obtain ⟨_,z,link,_⟩ := (h n).2.2 t ht
  rw [link]
  exact ⟨z, from_right (hb.trans hba) hm (h n).1
    (fun v hv => ⟨((h n).2.2 v hv).1, start v hv⟩) ⟨hb.le,hba.le⟩ ht⟩

theorem trace_decay (hb : 0 < b) (hba : b < a) (ha : a < L)
    (h : Exchange L a b H U V) (hm : 0 ≤ M)
    (start : ∀ t ∈ Icc 0 H, |U 0 (a,t)| ≤ M) (n : ℕ) :
    ∀ t ∈ Icc 0 H, |U n (a,t)| ≤ M * FEMNO.overlapFactor L a b ^ n := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using start
  | succ n ih =>
    intro t ht
    rw [((h n).2.2 t ht).2.2.2]
    have pos := mul_nonneg hm (pow_nonneg (DDM.Schwarz.ratio hb hba ha).1.le n)
    apply (half_cycle hb hba ha h n pos ih ht a ⟨hba.le,ha.le⟩).trans_eq
    unfold FEMNO.overlapFactor
    ring

theorem both (hb : 0 < b) (hba : b < a) (ha : a < L)
    (h : Exchange L a b H U V) (hm : 0 ≤ M)
    (start : ∀ t ∈ Icc 0 H, |U 0 (a,t)| ≤ M) (n : ℕ) :
    (∀ z ∈ box 0 a H, |U n z| ≤ M * FEMNO.overlapFactor L a b ^ n) ∧
    (∀ z ∈ box b L H, |V n z| ≤ M * FEMNO.overlapFactor L a b ^ n) := by
  have pos := mul_nonneg hm (pow_nonneg (DDM.Schwarz.ratio hb hba ha).1.le n)
  have tr := trace_decay hb hba ha h hm start n
  have bound {s d C : ℝ} (hs : s ≤ d) (hd : 0 < d) (hc : 0 ≤ C) : s/d*C ≤ C :=
    mul_le_of_le_one_left hc ((div_le_one hd).mpr hs)
  constructor
  · rintro ⟨s,t⟩ ⟨i,j⟩
    exact (from_right (hb.trans hba) pos (h n).1
      (fun v hv => ⟨((h n).2.2 v hv).1, tr v hv⟩) i j).trans (bound i.2 (hb.trans hba) pos)
  · rintro ⟨s,t⟩ ⟨i,j⟩
    have p := mul_nonneg (div_pos hb (hb.trans hba)).le pos
    exact (half_cycle hb hba ha h n pos tr j s i).trans
      ((bound (sub_le_sub_left i.1 L) (sub_pos.mpr (hba.trans ha)) p).trans
        (bound hba.le (hb.trans hba) pos))

theorem uniform_zero (hb : 0 < b) (hba : b < a) (ha : a < L)
    (h : Exchange L a b H U V) (hm : 0 ≤ M)
    (start : ∀ t ∈ Icc 0 H, |U 0 (a,t)| ≤ M) :
    TendstoUniformlyOn U (fun _ => 0) atTop (box 0 a H) ∧
    TendstoUniformlyOn V (fun _ => 0) atTop (box b L H) := by
  obtain ⟨hp,hq⟩ := DDM.Schwarz.ratio hb hba ha
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hq).const_mul M
  rw [mul_zero] at lim
  have bd := both hb hba ha h hm start
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn z hz
    rw [Real.dist_eq, zero_sub, abs_neg]
    exact ((bd n).1 z hz).trans_lt hn
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn z hz
    rw [Real.dist_eq, zero_sub, abs_neg]
    exact ((bd n).2 z hz).trans_lt hn

end DDM.Strips
