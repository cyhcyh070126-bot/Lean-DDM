module
public import NoisyTrace

@[expose] public section
noncomputable section
open Matrix Filter Topology DDM.MatrixEnergy DDM.TraceRatio DDM.NoisyTrace
namespace DDM.VaryingTrace

variable {s d : ℕ → ℝ}

theorem level_test (hd : ∀ n, 0 ≤ d n) :
    Tendsto (fun n => level (s n) (d n)) atTop (𝓝 0) ↔
      (∀ᶠ n in atTop, 0 < s n) ∧ Tendsto (fun n => d n / s n) atTop (𝓝 0) := by
  constructor
  · intro h
    have he : ∀ᶠ n in atTop, d n < s n := by
      filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one] with n hn
      by_contra! e
      simp [level,e] at hn
    refine ⟨he.mono (fun n hn => (hd n).trans_lt hn), (tendsto_congr' ?_).mp h⟩
    filter_upwards [he] with n hn
    exact ite_eq_right hn.not_ge
  · rintro ⟨hs,ht⟩
    apply (tendsto_congr' _).mpr ht
    filter_upwards [hs,(tendsto_order.mp ht).2 1 zero_lt_one] with n hn en
    exact ite_eq_right ((div_lt_one hn).mp en).not_ge

theorem saturation (hs : ∀ n, 0 ≤ s n)
    (bad : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ s n) :
    ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ N : ℕ, ∃ n ≥ N, level (s n) (d n) = 1 := by
  classical
  have small (k : ℕ) : ∃ j ≥ k, s j < 1 / ((k:ℝ)+1) := by
    by_contra! h
    exact bad ⟨_, by positivity, eventually_atTop.mpr ⟨k,h⟩⟩
  choose j hj hj' using small
  let e := fun n => if n ∈ Set.range j then s n else 0
  have ep (n) : 0 ≤ e n := by
    unfold e
    split <;> simp [hs]
  refine ⟨e,ep,tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall
    (fun n => ha.trans_le (ep n)), ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 b hb)
    have late : ∀ᶠ n in atTop, ∀ i ∈ Set.Iio K, j i < n :=
      (eventually_all_finite (Set.finite_Iio K)).mpr fun i _ => eventually_gt_atTop (j i)
    filter_upwards [late] with n hn
    unfold e
    split
    · rename_i h
      obtain ⟨i,rfl⟩ := h
      exact (hj' i).trans (hK i (le_of_not_gt fun hi => lt_irrefl _ (hn i hi)))
    · exact hb
  · intro N
    refine ⟨j N,hj N,?_⟩
    simp [level,e]

theorem robust_iff (hs : ∀ n, 0 ≤ s n) :
    (∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) → Tendsto d atTop (𝓝 0) →
      Tendsto (fun n => level (s n) (d n)) atTop (𝓝 0)) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ s n := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨d,hd,ht,he⟩ := saturation hs bad
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp (h d hd ht)).2 1 zero_lt_one)
    obtain ⟨n,hn,e⟩ := he N
    exact (hN n hn).ne e
  · rintro ⟨c,hc,hu⟩ d hd ht
    have hp := hu.mono fun _ h => hc.trans_le h
    refine (level_test hd).mpr ⟨hp,?_⟩
    have hh := ht.div_const c
    rw [zero_div] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (hp.mono fun n hn => div_nonneg (hd n) hn.le)
      (hu.mono fun n hn => div_le_div_of_nonneg_left (hd n) hc hn)

variable {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  [∀ n, Nonempty (I n)] {A B C : ∀ n, Matrix (I n) (I n) ℝ}

def Consistent (A B C : ∀ n, Matrix (I n) (I n) ℝ) (d : ℕ → ℝ) : Prop :=
  ∃ (D : ∀ n, (I n → ℝ) → I n → ℝ) (r : ℕ → ℝ),
    Tendsto r atTop (𝓝 0) ∧ ∀ n, Safe (A n) (B n) (C n) (d n) (D n) (r n)

def floorSq (A B C : ∀ n, Matrix (I n) (I n) ℝ) (n : ℕ) :=
  (gain (A n) (B n) (C n))^2

theorem consistency (ha : ∀ n, (A n).PosDef) (hb : ∀ n, (B n).PosDef)
    (hd : ∀ n, 0 ≤ d n) :
    Consistent A B C d ↔
    Tendsto (fun n => level (floorSq A B C n) (d n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨D,r,ht,hr⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · exact fun n => (budget _ (sq_nonneg _) (hd n)).1
    · exact fun n => (minimax (ha n) (hb n) (hd n) (C n)).2 ⟨D n,hr n⟩
  · intro h
    have ex (n) := (minimax (ha n) (hb n) (hd n) (C n)).1
    unfold achievable at ex
    simp only [Set.mem_ofPred_eq] at ex
    choose D hD using ex
    exact ⟨D,_,h,hD⟩

theorem schedule (ha : ∀ n, (A n).PosDef) (hb : ∀ n, (B n).PosDef)
    (hd : ∀ n, 0 ≤ d n) :
    Consistent A B C d ↔ (∀ᶠ n in atTop, 0 < floorSq A B C n) ∧
      Tendsto (fun n => d n / floorSq A B C n) atTop (𝓝 0) :=
  (consistency ha hb hd).trans (level_test hd)

theorem all_schedules (ha : ∀ n, (A n).PosDef) (hb : ∀ n, (B n).PosDef) :
    (∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) → Tendsto d atTop (𝓝 0) → Consistent A B C d) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ floorSq A B C n := by
  rw [← robust_iff (s := floorSq A B C) (fun n => sq_nonneg _)]
  exact forall_congr' fun _ => forall_congr' fun hd =>
    forall_congr' fun _ => consistency ha hb hd

end DDM.VaryingTrace
