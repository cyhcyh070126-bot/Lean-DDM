module

public import DDM.XZ

@[expose] public section
/-! A single arbitrarily slow orbit. See docs/Blueprint/Slow.md. -/
open Filter Topology DDM.Many DDM.XZ DDM.Cyclic
noncomputable section
namespace DDM.Slow
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem perturb (A : V →L[ℝ] V) (ha : ‖A‖ = 1) (y : V) {r : ℝ} (hr : 0 < r) :
    ∃ v : V, dist y v ≤ r ∧ 3*r/4 < ‖A v‖ := by
  have h : ∃ u : V, (3/4 : ℝ)*‖u‖ < ‖A u‖ := by
    by_contra! he
    have hb := A.opNorm_le_bound (by norm_num : (0:ℝ) ≤ 3/4) he
    linarith
  obtain ⟨u,hu⟩ := h
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr (by intro e; simp [e] at hu)
  let z := (r/‖u‖) • u
  have hz : ‖z‖ = r := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hp), div_mul_cancel₀ _ hp.ne']
  have hb : 3*r/4 < ‖A z‖ := by
    unfold z
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hp)]
    have hmul := mul_lt_mul_of_pos_left hu (div_pos hr hp)
    rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hp.ne'] at hmul
    linarith only [hmul]
  by_cases h : 3*r/4 < ‖A (y+z)‖
  · exact ⟨y+z, by simp [hz],h⟩
  refine ⟨y-z,by simp [hz],?_⟩
  have hsub := norm_sub_le (A (y+z)) (A (y-z))
  rw [← map_sub, show (y+z)-(y-z) = (2:ℝ) • z by rw [two_smul]; abel,
      map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hsub
  linarith

theorem horizons {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ → ℕ, ∀ n : ℕ, ∃ k : ℕ,
      n ≤ N k ∧ a n < C * (1/4)^k / 4 := by
  obtain ⟨b,hb⟩ := ha.isBoundedUnder_le.bddAbove_range
  let C := 4*(|b|+1)
  have hc : 0 < C := by unfold C; positivity
  have tail (k : ℕ) : ∃ m : ℕ, ∀ n ≥ m, a n < C * (1/4)^(k+1) / 4 :=
    eventually_atTop.1 (ha.eventually (gt_mem_nhds (by positivity)))
  choose m hm using tail
  let N := fun k => max k (m k)
  refine ⟨C,hc,N,fun n => ?_⟩
  have H : ∃ k, n ≤ N k := ⟨n,le_max_left _ _⟩
  refine ⟨Nat.find H,Nat.find_spec H,?_⟩
  cases e : Nat.find H with
  | zero =>
    have he : a n ≤ b := hb (Set.mem_range_self _)
    rw [pow_zero,mul_one]
    unfold C
    linarith [le_abs_self b]
  | succ k =>
    have hh : ¬ n ≤ N k := Nat.find_min H (by rw [e]; exact Nat.lt_succ_self _)
    exact hm k n ((le_max_right _ _).trans (le_of_not_ge hh))

theorem simultaneous [CompleteSpace V] (A : ℕ → V →L[ℝ] V) (hA : ∀ n, ‖A n‖ = 1)
    (mono : ∀ x, Antitone fun n => ‖A n x‖) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ x, ∀ n, a n < ‖A n x‖ := by
  obtain ⟨C,hc,N,hN⟩ := horizons ha
  have step (k : ℕ) (y : V) := perturb (A (N k)) (hA _) y
    (by positivity : 0 < C*(1/4)^k)
  choose f hf using step
  let y : ℕ → V := Nat.rec 0 f
  have hd (k : ℕ) : dist (y k) (y (k+1)) ≤ C*(1/4)^k := (hf k (y k)).1
  have hq : (1/4:ℝ) < 1 := by norm_num
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq hd)
  refine ⟨x, fun n => ?_⟩
  obtain ⟨k,hk,hn⟩ := hN n
  refine lt_of_lt_of_le ?_ (mono x hk)
  have hl := dist_le_of_le_geometric_of_tendsto _ _ hq hd hx (k+1)
  rw [pow_succ,dist_eq_norm] at hl
  have hm := (A (N k)).le_opNorm (y (k+1) - x)
  rw [map_sub,hA,one_mul] at hm
  have hs : 3*(C*(1/4)^k)/4 < ‖A (N k) (y (k+1))‖ := (hf k (y k)).2
  have ht := norm_sub_norm_le (A (N k) (y (k+1))) (A (N k) x)
  change a n < ‖A (N k) x‖
  have H : ‖y (k+1)-x‖ ≤ C*(1/4)^k/3 := hl.trans_eq (by ring)
  have hpos : 0 < C*(1/4)^k := by positivity
  linarith only [hn,H,hm,hs,ht,hpos]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : I → Submodule ℝ E) [∀ i, (P i).HasOrthogonalProjection]

def repeatList (l : List I) : ℕ → List I
  | 0 => []
  | n+1 => l ++ repeatList l n

theorem concat (l m : List I) (x : E) :
    sequential P (l++m) x = sequential P m (sequential P l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (DDM.Projection.correct (P i) x)

theorem iterate (l : List I) (x : E) (n : ℕ) :
    product P (repeatList l n) x = (sequential P l)^[n] x := by
  rw [product_apply]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [repeatList,concat,Function.iterate_succ_apply,ih]

omit [∀ i, (P i).HasOrthogonalProjection] in
theorem span_append (l m : List I) : total P (l ++ m) = total P l ⊔ total P m := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp only [List.cons_append,total,ih,sup_assoc]

omit [∀ i, (P i).HasOrthogonalProjection] in
theorem contained (l : List I) (n : ℕ) : total P (repeatList l n) ≤ total P l := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [repeatList,span_append]
    exact sup_le le_rfl ih

variable [CompleteSpace E]

theorem norm_one (l : List I) (hp : total P l ≠ ⊤) (n : ℕ) :
    ‖product P (repeatList l n)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [one_mul] using nonexpansive P (repeatList l n) x
  · by_contra! h
    have h1 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [one_pow] at h1
    have ht := (strict_iff P _).mp h1
    exact hp (top_unique (ht ▸ contained P l n : ⊤ ≤ total P l))

theorem arbitrarily_slow (l : List I) (hd : (total P l).topologicalClosure = ⊤)
    (hp : total P l ≠ ⊤) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ x : E, Tendsto (fun n : ℕ => (sequential P l)^[n] x) atTop (𝓝 0) ∧
      ∀ n : ℕ, a n < ‖(sequential P l)^[n] x‖ := by
  have mono (x : E) : Antitone fun n => ‖product P (repeatList l n) x‖ := by
    apply antitone_nat_of_succ_le
    intro n
    rw [iterate,iterate,Function.iterate_succ_apply']
    simpa only [product_apply] using nonexpansive P l ((sequential P l)^[n] x)
  obtain ⟨x,hx⟩ := simultaneous _ (norm_one P l hp) mono ha
  refine ⟨x,(strong_iff P l).mpr hd x,fun n => ?_⟩
  rw [← iterate]
  exact hx n

end DDM.Slow
