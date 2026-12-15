module

public import DDM.Layers
public import DDM.Modes

@[expose] public section
/-! Minimax relaxation for an interval of material ratios. An actual pair of
Dirichlet and mixed solves realizes the absolute error multiplier. -/
open Set Filter Topology DDM.Layers
noncomputable section
namespace DDM.Contrast

def weight (a b : ℝ) := 2 / ((1+a)+(1+b))
def rate (a b : ℝ) := (b-a) / ((1+a)+(1+b))

def Controls (a b ω R : ℝ) : Prop :=
  ∀ μ ∈ Icc a b, |1-ω*(1+μ)| ≤ R

variable {a b μ ω R : ℝ}

theorem balanced (ha : 0 < a) (hab : a ≤ b) :
    1-weight a b*(1+a) = rate a b ∧ 1-weight a b*(1+b) = -rate a b ∧
    0 ≤ rate a b ∧ rate a b < 1 := by
  have hd : 0 < (1+a)+(1+b) := by linarith
  unfold weight rate
  refine ⟨?_,?_,div_nonneg (sub_nonneg.mpr hab) hd.le,(div_lt_one hd).mpr (by linarith)⟩
  · field_simp; ring
  · field_simp; ring

theorem optimal (ha : 0 < a) (hab : a ≤ b) :
    Controls a b (weight a b) (rate a b) := by
  obtain ⟨e,f,_⟩ := balanced ha hab
  have hw : 0 ≤ weight a b := div_nonneg (by norm_num) (by linarith)
  intro μ hμ
  rw [abs_le]
  constructor
  · rw [← f]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith [hμ.2]) hw) _
  · rw [← e]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith [hμ.1]) hw) _

theorem minimal (ha : 0 < a) (hab : a ≤ b) (h : Controls a b ω R) : rate a b ≤ R := by
  have t := (Modes.optimum (a := 1+a) (b := 1+b) (L := 0) (by linarith) le_rfl
    (by linarith) ω).2
  have hv : Modes.worst (1+a) (1+b) 0 ω ≤ R := by
    have e := abs_le.mp (h a (left_mem_Icc.mpr hab))
    have f := abs_le.mp (h b (right_mem_Icc.mpr hab))
    simp only [Modes.worst,sub_zero,add_zero,max_le_iff]
    exact ⟨e.2,by linarith [f.1]⟩
  rw [show 1+b-(1+a)+2*0 = b-a by ring] at t
  exact t.trans hv

theorem unique (ha : 0 < a) (hab : a ≤ b) :
    Controls a b ω (rate a b) ↔ ω = weight a b := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ optimal ha hab⟩
  obtain ⟨e,f,_⟩ := balanced ha hab
  have p := (abs_le.mp (h a (left_mem_Icc.mpr hab))).2
  have q := (abs_le.mp (h b (right_mem_Icc.mpr hab))).1
  exact le_antisymm ((mul_le_mul_iff_left₀ (show 0 < 1+b by linarith)).mp (by linarith))
    ((mul_le_mul_iff_left₀ (show 0 < 1+a by linarith)).mp (by linarith))

variable {p s : ℝ → ℝ}

theorem realize (hp : Continuous p) (hs : Continuous s) (hm : 0 < μ) (g h w : ℝ) :
    let z := Layers.exact p s 1 2 μ 1 g h
    Pair p s 1 2 μ 1 g h (left p 1 g z) (right p s 1 2 μ 1 g h z) ∧
    step p s 1 2 μ 1 g h w (z+1) - z = 1-w*(1+μ) := by
  intro z
  refine ⟨(solution hp hs zero_lt_one one_lt_two hm zero_lt_one g h).1, ?_⟩
  have e := one_round hp hs zero_lt_one one_lt_two hm zero_lt_one g h w (z+1)
  change step p s 1 2 μ 1 g h w (z+1) - z = _ * (z+1-z) at e
  rw [e,add_sub_cancel_left,mul_one,show ratio 1 2 μ 1 = μ by norm_num [ratio]]

theorem physical_iff (ha : 0 < a) (hp : Continuous p) (hs : Continuous s) (g h : ℝ) :
    Controls a b ω R ↔ ∀ μ ∈ Icc a b, ∀ t : ℝ,
      let z := Layers.exact p s 1 2 μ 1 g h
      |step p s 1 2 μ 1 g h ω t-z| ≤ R*|t-z| := by
  constructor
  · intro bound μ hμ t z
    have e := one_round hp hs zero_lt_one one_lt_two (ha.trans_le hμ.1) zero_lt_one g h ω t
    change step p s 1 2 μ 1 g h ω t-z = _ * (t-z) at e
    rw [e,show ratio 1 2 μ 1 = μ by norm_num [ratio],abs_mul]
    exact mul_le_mul_of_nonneg_right (bound μ hμ) (abs_nonneg _)
  · intro bound μ hμ
    let z := Layers.exact p s 1 2 μ 1 g h
    have q := bound μ hμ (z+1)
    change |step p s 1 2 μ 1 g h ω (z+1)-z| ≤ R*|z+1-z| at q
    rw [(realize hp hs (ha.trans_le hμ.1) g h ω).2,add_sub_cancel_left,abs_one,mul_one] at q
    exact q

theorem uniform_range (ha : 0 < a) (hab : a ≤ b) (hp : Continuous p) (hs : Continuous s)
    (g h : ℝ) :
    (∀ μ ∈ Icc a b, ∀ t : ℝ,
      let z := Layers.exact p s 1 2 μ 1 g h
      let T := step p s 1 2 μ 1 g h ω
      TendstoUniformlyOn (fun n : ℕ => left p 1 g (T^[n] t)) (left p 1 g z) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun n : ℕ => right p s 1 2 μ 1 g h (T^[n] t))
        (right p s 1 2 μ 1 g h z) atTop (Icc 1 2)) ↔
      0 < ω ∧ ω < 2/(1+b) := by
  have eq (μ : ℝ) (hm : μ ∈ Icc a b) :=
    Layers.uniform_iff hp hs zero_lt_one one_lt_two (ha.trans_le hm.1) zero_lt_one g h ω
  constructor
  · intro H
    have e := (eq b (right_mem_Icc.mpr hab)).mp (H b (right_mem_Icc.mpr hab))
    norm_num [ratio] at e
    exact e
  · intro hw μ hm
    apply (eq μ hm).mpr
    rw [show ratio 1 2 μ 1 = μ by norm_num [ratio]]
    exact ⟨hw.1,hw.2.trans_le (div_le_div_of_nonneg_left (by norm_num)
      (by linarith [hm.1]) (by linarith [hm.2]))⟩

end DDM.Contrast
