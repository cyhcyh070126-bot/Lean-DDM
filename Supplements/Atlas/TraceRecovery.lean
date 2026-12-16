module
public import OverlapBounds

@[expose] public section
noncomputable section
open DDM.OverlapMap DDM.OverlapFit DDM.KrylovTrace.Family

namespace DDM.TraceRecovery

/-- Full preconditioned right-hand side plus the two harmonic extensions. -/
def recover (m k : ℕ) (r : State) (y : Pair) := r + extRows m k y

def gap (m k : ℕ) (r : State) (y : Pair) := pick k r - B m k y

/-- Sum on retained coordinates. Values outside the finite grid do not enter. -/
def sqRows (m : ℕ) (x : State) :=
  ∑ j ∈ Finset.range (m+1), (x.1 j ^ 2 + x.2 j ^ 2)

def moment (m : ℕ) : ℝ := (m:ℝ)*(m+1)*(2*m+1)/6

variable {m k : ℕ} {r x : State}

theorem residual (m k : ℕ) (r : State) (y : Pair) :
    r - A m k (recover m k r y) = extRows m k (gap m k r y) := by
  simp only [A,B,recover,gap,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,map_sub,map_add]
  abel

theorem norm_ext (m k : ℕ) (b : Pair) :
    sqRows m (extRows m k b) = moment m / (L m k)^2 * mass b := by
  unfold sqRows
  have h : ∀ j ∈ Finset.range (m+1),
      (extRows m k b).1 j ^ 2 + (extRows m k b).2 j ^ 2 =
      (j:ℝ)^2 * (mass b / (L m k)^2) := by
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp [extRows,DDM.OverlapMap.slope,hj',mass]
    ring
  rw [Finset.sum_congr rfl h,← Finset.sum_mul,squares,moment]
  ring

theorem residual_norm (m k : ℕ) (r : State) (y : Pair) :
    sqRows m (r - A m k (recover m k r y)) =
    moment m / (L m k)^2 * mass (gap m k r y) := by
  rw [residual,norm_ext]

/-- A reduced minimizer minimizes the full residual among affine reconstructions. -/
theorem comparison (h : 1 ≤ m) (k : ℕ) (r : State) (y z : Pair) :
    sqRows m (r - A m k (recover m k r y)) ≤ sqRows m (r - A m k (recover m k r z)) ↔
    mass (gap m k r y) ≤ mass (gap m k r z) := by
  have hp := pos m k
  have ht : (0:ℝ) < m := by exact_mod_cast h
  rw [residual_norm,residual_norm,mul_le_mul_iff_right₀ (by unfold moment; positivity)]

theorem exact_split (hx : A m k x = r) (y : Pair) :
    x - recover m k r y = extRows m k (pick k x - y) ∧
    gap m k r y = B m k (pick k x - y) := by
  subst r
  constructor
  · simp only [A,recover,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
    abel
  · rw [gap,intertwine,map_sub]

theorem scaling (hm : k ≤ m) (b : Pair) :
    mass (B m k b) * (L m k)^2 = D m k b := by
  have hp := pos m k
  simp [mass,B,pick,extRows,DDM.OverlapMap.slope,hm,D]
  field_simp

/-- Two-sided coefficient error for distributed data, without a support condition on r. -/
theorem enclosure (hm : k ≤ m) (hx : A m k x = r) (y : Pair) :
    (L m k-k)^2 * sqRows m (x - recover m k r y) ≤ moment m * mass (gap m k r y) ∧
    moment m * mass (gap m k r y) ≤ (L m k+k)^2 * sqRows m (x - recover m k r y) := by
  obtain ⟨he,hg⟩ := exact_split hx y
  rw [he,hg,norm_ext]
  have hp := pos m k
  have hn : 0 ≤ moment m := by unfold moment; positivity
  have ht := spectrum m k (pick k x - y)
  have hu := scaling hm (pick k x - y)
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left ht.1 hn,congrArg (moment m * ·) hu]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left ht.2.1 hn,congrArg (moment m * ·) hu]

theorem bound (hk : 1 ≤ k) (hm : k ≤ m) (hx : A m k x = r) (y : Pair) :
    sqRows m (x - recover m k r y) ≤
    moment m / (L m k-k)^2 * mass (gap m k r y) := by
  have hp := sub_pos.mpr (geometry hk hm).2.2.2
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact (enclosure hm hx y).1

/-- Squared nodal error evaluated from the even and odd components of the true residual. -/
def estimate (m k : ℕ) (g : Pair) :=
  moment m / 2 * (((g.1+g.2)/(L m k-k))^2 + ((g.1-g.2)/(L m k+k))^2)

theorem modes (hk : 1 ≤ k) (hm : k ≤ m) (b : Pair) :
    estimate m k (B m k b) = moment m / (L m k)^2 * mass b := by
  have hp := pos m k
  have h1 := sub_pos.mpr (geometry hk hm).2.2.2
  have h2 : 0 < L m k + k := by positivity
  have a : ((B m k b).1+(B m k b).2)/(L m k-k) = (b.1+b.2)/L m k := by
    simp [B,pick,extRows,DDM.OverlapMap.slope,hm]
    field_simp
    ring
  have c : ((B m k b).1-(B m k b).2)/(L m k+k) = (b.1-b.2)/L m k := by
    simp [B,pick,extRows,DDM.OverlapMap.slope,hm]
    field_simp
    ring
  rw [estimate,a,c,mass]
  ring

theorem exact_error (hk : 1 ≤ k) (hm : k ≤ m) (hx : A m k x = r) (y : Pair) :
    sqRows m (x - recover m k r y) = estimate m k (gap m k r y) := by
  obtain ⟨he,hg⟩ := exact_split hx y
  rw [he,norm_ext,hg,modes hk hm]

theorem attained (hk : 1 ≤ k) (hm : k ≤ m) (s : ℝ) :
    estimate m k (s,s) = moment m / (L m k-k)^2 * mass (s,s) ∧
    estimate m k (s,-s) = moment m / (L m k+k)^2 * mass (s,-s) := by
  have h1 := sub_pos.mpr (geometry hk hm).2.2.2
  have hp := pos m k
  have h2 : 0 < L m k + k := by positivity
  constructor <;> simp [estimate,mass] <;> field_simp <;> ring

theorem sqRows_add (m : ℕ) (a b : State) (t : ℝ) (ht : 0 < t) :
    sqRows m (a+b) ≤ (1+t)*sqRows m a + (1+1/t)*sqRows m b := by
  have scalar (u v : ℝ) : (u+v)^2 ≤ (1+t)*u^2+(1+1/t)*v^2 := by
    field_simp
    linarith only [sq_nonneg (t*u-v)]
  rw [sqRows,sqRows,sqRows,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  change (a.1 j + b.1 j)^2 + (a.2 j + b.2 j)^2 ≤ _
  linarith only [scalar (a.1 j) (b.1 j),scalar (a.2 j) (b.2 j)]

/-- An independently supplied field may disagree with harmonic reconstruction. -/
theorem inexact (hk : 1 ≤ k) (hm : k ≤ m) (hx : A m k x = r)
    (y : Pair) (v : State) (t : ℝ) (ht : 0 < t) :
    sqRows m (x - v) ≤ (1+t) * estimate m k (gap m k r y) +
      (1+1/t) * sqRows m (recover m k r y - v) := by
  rw [← exact_error hk hm hx]
  simpa only [sub_add_sub_cancel] using
    sqRows_add m (x - recover m k r y) (recover m k r y - v) t ht

theorem realizable (hk : 1 ≤ k) (hm : k ≤ m) (r : State) (g : Pair) :
    ∃ y, gap m k r y = g := by
  obtain ⟨y,_,hy⟩ := (reach hk hm).2 (pick k r - g)
  exact ⟨y, by rw [gap,hy,sub_sub_cancel]⟩

/-- For the trace of an arbitrary candidate, the consistency defect is exactly
    the full preconditioned residual. Both terms on the right are observable. -/
theorem field_bound (hk : 1 ≤ k) (hm : k ≤ m) (hx : A m k x = r)
    (v : State) (t : ℝ) (ht : 0 < t) :
    sqRows m (x - v) ≤ (1+t) * estimate m k (pick k (r - A m k v)) +
      (1+1/t) * sqRows m (r - A m k v) := by
  have h : recover m k r (pick k v) - v = r - A m k v := by
    simp only [recover,A,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
    abel
  have he := inexact hk hm hx (pick k v) v t ht
  rw [h] at he
  rw [map_sub,intertwine]
  exact he

/-- A unit interior spike misses both trace coordinates, for any admissible cut. -/
theorem invisible (h2 : 2 ≤ m) (k : ℕ) :
    ∃ v, pick k ((0 : State) - A m k v) = 0 ∧ sqRows m (0 - v) = 1 := by
  let j := if k = 1 then 2 else 1
  have hj : j ≤ m := by unfold j; split <;> omega
  have hjk : k ≠ j := by unfold j; split <;> omega
  let v := load j (1,0)
  have hz : pick k v = 0 := by simp [v,pick,load,pulse,hjk]
  refine ⟨v,by rw [map_sub,intertwine,hz,map_zero,map_zero,sub_zero],?_⟩
  have hj' : j ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  simp [sqRows,v,load,pulse,ite_pow,hj']

end DDM.TraceRecovery
