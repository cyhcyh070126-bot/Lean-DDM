module

public import DDM.Schwarz

@[expose] public section
/-! Both solves read the same old pair of traces, ordered (value at a, value at b). -/
open Set Filter Topology DDM.Poisson DDM.Schwarz
noncomputable section
namespace DDM.Parallel

def update (f : ℝ → ℝ) (L a b g h : ℝ) (s : ℝ × ℝ) :=
  (solve f b L s.2 h a, solve f 0 a g s.1 b)

def err (f : ℝ → ℝ) (L a b g h : ℝ) (s : ℝ × ℝ) :=
  (s.1 - solve f 0 L g h a, s.2 - solve f 0 L g h b)

variable {f : ℝ → ℝ} {a b L : ℝ}

theorem exchange (hf : Continuous f) (hb : 0 < b) (hba : b ≤ a) (ha : a < L)
    (g h : ℝ) (s : ℝ × ℝ) :
    err f L a b g h (update f L a b g h s) =
      ((L-a)/(L-b) * (err f L a b g h s).2, b/a * (err f L a b g h s).1) := by
  exact Prod.ext (right_error hf hb.le (hba.trans_lt ha) g h s.2 ⟨hba,ha.le⟩)
    (left_error hf (hb.trans_le hba) ha.le g h s.1 ⟨hb.le,hba⟩)

theorem two_rounds (hf : Continuous f) (hb : 0 < b) (hba : b ≤ a) (ha : a < L)
    (g h : ℝ) (s : ℝ × ℝ) :
    err f L a b g h (update f L a b g h (update f L a b g h s)) =
      (FEMNO.overlapFactor L a b * (err f L a b g h s).1,
       FEMNO.overlapFactor L a b * (err f L a b g h s).2) := by
  rw [exchange hf hb hba ha, exchange hf hb hba ha]
  simp only [FEMNO.overlapFactor]
  apply Prod.ext <;> dsimp <;> ring

theorem swap (f : ℝ → ℝ) (ha : 0 < a) (L g h : ℝ) (s : ℝ × ℝ) :
    update f L a a g h s = (s.2,s.1) := by
  rw [update, at_left, at_right f ha]

theorem cycle (f : ℝ → ℝ) (ha : 0 < a) (L g h : ℝ) (s : ℝ × ℝ) :
    update f L a a g h (update f L a a g h s) = s := by
  rw [swap f ha, swap f ha]

theorem subsequences {e : ℕ → ℝ} {q : ℝ} (rule : ∀ k, e (k+2) = q*e k) (m r : ℕ) :
    e (2*m+r) = q^m * e r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+r = 2*m+r+2 by omega, rule, ih, pow_succ', mul_assoc]

theorem two_step_limit {e : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hlt : q < 1)
    (rule : ∀ k, e (k+2) = q*e k) : Tendsto e atTop (𝓝 0) := by
  have divlim : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).comp divlim).mul_const
    (max |e 0| |e 1|)
  rw [zero_mul] at h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ hn
  change |e n| ≤ q^(n/2) * max |e 0| |e 1|
  have split : e n = q^(n/2) * e (n%2) := by
    simpa only [Nat.div_add_mod] using subsequences rule (n/2) (n%2)
  rw [split, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  rcases (show n%2=0 ∨ n%2=1 by omega) with j|j
  · rw [j]; exact le_max_left _ _
  · rw [j]; exact le_max_right _ _

theorem limit_pair (hf : Continuous f) (hb : 0 < b) (hba : b < a) (ha : a < L)
    (g h : ℝ) (s : ℝ × ℝ) :
    Tendsto (fun n : ℕ => (update f L a b g h)^[n] s) atTop
      (𝓝 (solve f 0 L g h a, solve f 0 L g h b)) := by
  obtain ⟨hp,hq⟩ := ratio hb hba ha
  let seq (n : ℕ) := (update f L a b g h)^[n] s
  have rule (k : ℕ) : err f L a b g h (seq (k+2)) =
      (FEMNO.overlapFactor L a b * (err f L a b g h (seq k)).1,
       FEMNO.overlapFactor L a b * (err f L a b g h (seq k)).2) := by
    unfold seq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact two_rounds hf hb hba.le ha g h _
  have fst := two_step_limit (e := fun n => (seq n).1 - solve f 0 L g h a)
    hp.le hq (fun k => congrArg Prod.fst (rule k))
  have snd := two_step_limit (e := fun n => (seq n).2 - solve f 0 L g h b)
    hp.le hq (fun k => congrArg Prod.snd (rule k))
  have l := fst.add_const (solve f 0 L g h a)
  have r := snd.add_const (solve f 0 L g h b)
  simp only [sub_add_cancel, zero_add] at l r
  exact l.prodMk_nhds r

end DDM.Parallel
