module

public import DDM.Obstruction

@[expose] public section
/-! The Step 3 obstruction survives every sequence of Step 2 thresholds.
See docs/Blueprint/Obstruction.md for indexing and scope. -/
noncomputable section
namespace DDM.Threshold
open DDM.Obstruction

def size (k : ℕ) : ℝ := ((2*k+1:ℕ):ℝ)+1
def factor (k : ℕ) := (Real.sqrt (size k^2+1))⁻¹
def pair (g : ℕ → H) (k : ℕ) := factor k • even g k

theorem normalize (k : ℕ) :
    factor k * factor k * (size k ^ 2 + 1) = 1 := by
  unfold factor
  rw [← mul_inv,← sq,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem grams (k : ℕ) :
    inner ℝ (even p k) (even p k) = size k^2+1 ∧
    inner ℝ (even q k) (even q k) = size k^2+1 ∧
    inner ℝ (even p k) (even q k) = size k^2 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [size,even,p,q,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,orthonormal_iff_ite.mp u.orthonormal] <;>
    split_ifs <;> first | omega | ring

theorem unit_and_angle (k : ℕ) :
    ‖pair p k‖ = 1 ∧ ‖pair q k‖ = 1 ∧
      inner ℝ (pair p k) (pair q k) = size k^2/(size k^2+1) := by
  have h (g : ℕ → H) (hg : inner ℝ (even g k) (even g k) = size k^2+1) :
      ‖pair g k‖ = 1 := by
    have hs : ‖pair g k‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,pair,real_inner_smul_left,real_inner_smul_right,hg,
        ← mul_assoc,normalize]
    nlinarith [norm_nonneg (pair g k)]
  obtain ⟨a,b,c⟩ := grams k
  refine ⟨h p a,h q b,?_⟩
  rw [pair,pair,real_inner_smul_left,real_inner_smul_right,c,eq_div_iff (by positivity)]
  calc
    _ = (factor k * factor k * (size k^2+1))*size k^2 := by ring
    _ = _ := by rw [normalize,one_mul]

theorem separate {i j : ℕ} (h : i ≠ j) :
    inner ℝ (pair p i) (pair p j) = 0 ∧ inner ℝ (pair p i) (pair q j) = 0 ∧
    inner ℝ (pair q i) (pair q j) = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [pair,even,p,q,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,orthonormal_iff_ite.mp u.orthonormal] <;>
    split_ifs <;> first | omega | ring

theorem choose_indices (a : ℕ → ℝ) (ha : ∀ j, a j < 1) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ ∀ j, a j < inner ℝ (pair p (K j)) (pair q (K j)) := by
  choose m hm using fun j => exists_nat_gt (1/(1-a j))
  let K : ℕ → ℕ := Nat.rec (m 0) (fun j prev => prev+1+m (j+1))
  have hbound (j : ℕ) : m j ≤ K j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact Nat.le_add_left _ _
  refine ⟨K,strictMono_nat_of_lt_succ ?_,fun j => ?_⟩
  · intro j
    change K j < K j + 1 + m (j+1)
    omega
  · rw [(unit_and_angle _).2.2,lt_div_iff₀ (by positivity)]
    have h1 : 1/(1-a j) < (↑(m j) : ℝ) := hm j
    have h2 : (↑(m j) : ℝ) ≤ size (K j)^2+1 := by
      apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr (hbound j))
      unfold size
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) (K j)]
    have he := (div_lt_iff₀ (sub_pos.mpr (ha j))).mp (h1.trans_le h2)
    linarith only [he]

theorem missed (K : ℕ → ℕ) :
    hull p ≠ hull (pair p ∘ K) ⊔
      (hull p ⊓ (hull (pair p ∘ K))ᗮ ⊓ (hull (pair q ∘ K))ᗮ) := by
  let x := p (2*K 0+2)
  have hx : x ∈ hull p := generator _ _
  have ho : x ∈ (hull (pair p ∘ K))ᗮ := by
    apply test
    intro j
    simp only [Function.comp_apply,x,pair,even,p,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,orthonormal_iff_ite.mp u.orthonormal]
    split_ifs <;> first | omega | ring
  have ht : inner ℝ ((pair q ∘ K) 0) x = factor (K 0) := by
    simp only [Function.comp_apply,x,pair,even,q,p,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,orthonormal_iff_ite.mp u.orthonormal]
    split_ifs <;> first | omega | ring
  intro he
  rw [he] at hx
  obtain ⟨e,he',v,hv,hs⟩ := Submodule.mem_sup.mp hx
  have hz : e ∈ (hull (pair p ∘ K))ᗮ := by
    rw [← hs] at ho
    simpa only [add_sub_cancel_right] using (hull (pair p ∘ K))ᗮ.sub_mem ho hv.1.2
  have ez : e = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hz e he')
  rw [ez,zero_add] at hs
  have hc := (Submodule.mem_orthogonal _ _).mp hv.2 _ (generator (pair q ∘ K) 0)
  rw [hs,ht] at hc
  exact (show 0 < factor (K 0) by unfold factor; positivity).ne' hc

theorem step_two_insufficient (a : ℕ → ℝ) (ha : ∀ j, a j < 1) :
    hull p ⊓ hull q = ⊥ ∧ ¬ IsClosed (↑(hull p ⊔ hull q) : Set H) ∧
    ∃ e f : ℕ → H,
      (∀ i, e i ∈ hull p ∧ f i ∈ hull q ∧ ‖e i‖ = 1 ∧ ‖f i‖ = 1 ∧ a i < inner ℝ (e i) (f i)) ∧
      (∀ i j, i ≠ j → inner ℝ (e i) (e j) = 0 ∧ inner ℝ (e i) (f j) = 0 ∧
        inner ℝ (f i) (f j) = 0) ∧
      hull p ≠ (hull p ⊓ hull q) ⊔ hull e ⊔ (hull p ⊓ (hull e)ᗮ ⊓ (hull f)ᗮ) := by
  obtain ⟨K,hK,hb⟩ := choose_indices a ha
  refine ⟨DDM.Obstruction.disjoint,nonclosed,pair p ∘ K,pair q ∘ K,fun i => ?_,
    fun i j h => separate (hK.injective.ne h),?_⟩
  · have mem (g : ℕ → H) : (pair g ∘ K) i ∈ hull g :=
      (hull g).smul_mem _ (generator _ _)
    exact ⟨mem p,mem q,(unit_and_angle _).1,(unit_and_angle _).2.1,hb i⟩
  · rw [DDM.Obstruction.disjoint,bot_sup_eq]
    exact missed K

end DDM.Threshold
