module
public import OverlapFit

@[expose] public section
noncomputable section
open DDM.OverlapMap DDM.OverlapFit Filter Topology
namespace DDM.OverlapBounds
variable {m k : ℕ} {b : Pair}

/-- Squared trace eigenvalue before dividing by L, relative to the full curvature. -/
def factor (m k : ℕ) (s : ℝ) := s^2/(s^2+H m k)
def loss (m k : ℕ) (b : Pair) := 1 - bulk m k b (opt b m k (F m k b)) / mass b

theorem endpoints (h2 : 2 ≤ m) (hk : 1 ≤ k) (hm : k ≤ m) (hb : 0 < mass b) :
    factor m k (L m k-k) ≤ relation m k b ∧
    relation m k b ≤ factor m k (L m k+k) := by
  obtain ⟨_,hd,hh,hf⟩ := positive h2 hk hm hb
  have a := (spectrum m k b).1
  have c := (spectrum m k b).2.1
  unfold factor relation
  rw [div_le_div_iff₀ (by positivity) hf,div_le_div_iff₀ hf (by positivity)]
  unfold F
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a hh.le]
  · linarith only [mul_le_mul_of_nonneg_right c hh.le]

theorem attained (h2 : 2 ≤ m) (hk : 1 ≤ k) (hm : k ≤ m) :
    relation m k (1,1) = factor m k (L m k-k) ∧
    relation m k (1,-1) = factor m k (L m k+k) := by
  have hh := (positive h2 hk hm (b:=(1,1)) (by norm_num [mass])).2.2.1
  have hp := (positive h2 hk hm (b:=(1,1)) (by norm_num [mass])).2.2.2
  have hn := (positive h2 hk hm (b:=(1,-1)) (by norm_num [mass])).2.2.2
  unfold relation factor
  rw [div_eq_div_iff hp.ne' (by positivity),div_eq_div_iff hn.ne' (by positivity)]
  constructor <;> simp [F,D,mass] <;> ring

theorem directional_bounds (h2 : 2 ≤ m) (hk : 1 ≤ k) (hm : k ≤ m)
    {s : ℝ} (hs : 0 < s) :
    s^2/(s^2+(m:ℝ)^3) ≤ factor m k s ∧ factor m k s ≤ 8*s^2/(m:ℝ)^3 := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh := (positive h2 hk hm (b:=(1,1)) (by norm_num [mass])).2.2.1
  have hb := H_bounds h2 hm
  unfold factor
  constructor
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hb.2])
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb.1 (sq_nonneg s),sq_nonneg (s^2)]

theorem uniform (h2 : 2 ≤ m) (hk : 1 ≤ k) (hm : k ≤ m) (hb : 0 < mass b) :
    0 < relation m k b ∧ relation m k b ≤ 72/(m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨_,hd,_,hf⟩ := positive h2 hk hm hb
  have hs := (geometry hk hm).2.2.1
  have hn : 0 < L m k + (k:ℝ) := by rw [hs]; positivity
  refine ⟨div_pos hd hf, (endpoints h2 hk hm hb).2.trans
    ((directional_bounds h2 hk hm hn).2.trans ?_)⟩
  have hl : (L m k+k)^2 ≤ (3*(m:ℝ))^2 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact pow_le_pow_left₀ hn.le (by linarith) _
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right hl hp.le]

theorem improvement (h2 : 2 ≤ m) (hk : 1 ≤ k) (hm : k ≤ m) (hb : 0 < mass b) :
    0 ≤ loss m k b ∧ loss m k b ≤ relation m k b := by
  obtain ⟨hg,hd,_,hf⟩ := positive h2 hk hm hb
  have h : loss m k b = (G m k b)^2/(F m k b * mass b) := by
    rw [loss,bulk_poly hm,opt]
    field_simp
    ring
  rw [h,relation]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) hf]
  linarith only [mul_le_mul_of_nonneg_right (spectrum m k b).2.2.2 hf.le]

/-- Both the step ratio and the best relative decrease of the squared
    full residual go to zero along every admissible sequence. -/
theorem any_schedule (K : ℕ → ℕ) (z : ℕ → Pair)
    (ok : ∀ m, 2 ≤ m → 1 ≤ K m ∧ K m ≤ m ∧ 0 < mass (z m)) :
    Tendsto (fun m => alpha m (K m) (opt (z m) m (K m) (F m (K m) (z m))) /
      alpha m (K m) (opt (z m) m (K m) (D m (K m) (z m)))) atTop (𝓝 0) ∧
    Tendsto (fun m => bulk m (K m) (z m) (opt (z m) m (K m) (F m (K m) (z m))) /
      mass (z m)) atTop (𝓝 1) := by
  have up := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 72
  simp only [mul_zero,← mul_div_assoc,mul_one] at up
  have ht : Tendsto (fun m => relation m (K m) (z m)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ up
    · filter_upwards [eventually_ge_atTop 2] with m hm
      obtain ⟨a,b,c⟩ := ok m hm
      exact (uniform hm a b c).1.le
    · filter_upwards [eventually_ge_atTop 2] with m hm
      obtain ⟨a,b,c⟩ := ok m hm
      exact (uniform hm a b c).2
  constructor
  · apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨a,b,c⟩ := ok m hm
    exact (minimizers hm a b c 0).2.2.symm
  · have hx : Tendsto (fun m => loss m (K m) (z m)) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ ht
      · filter_upwards [eventually_ge_atTop 2] with m hm
        obtain ⟨a,b,c⟩ := ok m hm
        exact (improvement hm a b c).1
      · filter_upwards [eventually_ge_atTop 2] with m hm
        obtain ⟨a,b,c⟩ := ok m hm
        exact (improvement hm a b c).2
    simpa only [loss,sub_sub_cancel,sub_zero] using hx.const_sub 1

end DDM.OverlapBounds
