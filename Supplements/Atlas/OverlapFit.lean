module
public import OverlapMap

@[expose] public section
noncomputable section
open DDM.OverlapMap DDM.KrylovTrace.Family

namespace DDM.OverlapFit
variable {m k : ℕ}

def mass (b : Pair) := b.1^2+b.2^2
def H (m k : ℕ) := (∑ j ∈ Finset.range (m+1), (j:ℝ)^2) - (k:ℝ)^2
def G (m k : ℕ) (b : Pair) := L m k * mass b - 2*k*b.1*b.2
def D (m k : ℕ) (b : Pair) :=
  (L m k*b.1 - k*b.2)^2 + (L m k*b.2 - k*b.1)^2
def F (m k : ℕ) (b : Pair) := D m k b + H m k * mass b
def alpha (m k : ℕ) (t : ℝ) := L m k*t

def error (m k : ℕ) (b : Pair) (t : ℝ) :=
  load k b - A m k (alpha m k t • load k b)

def bulk (m k : ℕ) (b : Pair) (t : ℝ) :=
  ∑ j ∈ Finset.range (m+1), ((error m k b t).1 j ^2 + (error m k b t).2 j ^2)

def face (m k : ℕ) (b : Pair) (t : ℝ) := mass (b - B m k (alpha m k t • b))

theorem error_trace (m k : ℕ) (b : Pair) (t : ℝ) :
    pick k (error m k b t) = b - B m k (alpha m k t • b) := by
  rw [error,map_sub,intertwine,map_smul,load_trace]

theorem trace_poly (hm : k ≤ m) (b : Pair) (t : ℝ) :
    face m k b t = mass b - 2 * G m k b * t + D m k b * t^2 := by
  have hp := pos m k
  simp [face,B,pick,extRows,mass,DDM.OverlapMap.slope,hm,G,D,alpha]
  field_simp
  ring

theorem rows (b : Pair) (t : ℝ) (j : ℕ) (hj : j ≤ m) :
    (error m k b t).1 j ^2 + (error m k b t).2 j ^2 =
    (j:ℝ)^2 * (t^2 * mass b) +
    if j = k then face m k b t - (k:ℝ)^2 * (t^2 * mass b) else 0 := by
  by_cases h : j=k
  · subst j
    rw [ite_eq_left rfl,add_sub_cancel]
    unfold face
    rw [← error_trace]
    rfl
  · have hp := pos m k
    simp [error,A,extRows,load,pick,pulse,DDM.OverlapMap.slope,h,hj,mass,alpha]
    field_simp
    ring

theorem bulk_split (hm : k ≤ m) (b : Pair) (t : ℝ) :
    bulk m k b t = face m k b t + H m k * mass b * t^2 := by
  unfold bulk
  rw [Finset.sum_congr rfl (fun j hj => rows (m := m) (k := k) b t j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))),Finset.sum_add_distrib,
    ← Finset.sum_mul,Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr (by omega)),H]
  ring

theorem bulk_poly (hm : k ≤ m) (b : Pair) (t : ℝ) :
    bulk m k b t = mass b - 2 * G m k b * t + F m k b * t^2 := by
  rw [bulk_split hm,trace_poly hm,F]
  ring

theorem H_bounds (h2 : 2 ≤ m) (hm : k ≤ m) :
    (m:ℝ)^3/8 ≤ H m k ∧ H m k ≤ (m:ℝ)^3 := by
  have he : (2:ℝ) ≤ m := by exact_mod_cast h2
  have hk : (k:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 ≤ (k:ℝ) := by positivity
  have ht : 0 ≤ (m:ℝ)-2 := by linarith
  rw [H,squares]
  constructor
  · nlinarith [pow_nonneg ht 3, sq_nonneg ((m:ℝ)-2),mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ (m:ℝ)+k by positivity)]
  · nlinarith [pow_nonneg ht 3,sq_nonneg ((m:ℝ)-2),sq_nonneg (k:ℝ)]

theorem spectrum (m k : ℕ) (b : Pair) :
    (L m k-k)^2*mass b ≤ D m k b ∧ D m k b ≤ (L m k+k)^2*mass b ∧
    (L m k-k)*mass b ≤ G m k b ∧ (G m k b)^2 ≤ D m k b * mass b := by
  have hl := pos m k
  have x : 0 ≤ 2*L m k*k*(b.1-b.2)^2 := by positivity
  have y : 0 ≤ 2*L m k*k*(b.1+b.2)^2 := by positivity
  have z : 0 ≤ (k:ℝ)*(b.1-b.2)^2 := by positivity
  have w := sq_nonneg ((k:ℝ)*(b.1^2-b.2^2))
  unfold D G mass
  exact ⟨by linarith only [x],by linarith only [y],by linarith only [z],by linarith only [w]⟩

theorem positive (h2 : 2 ≤ m) (hk : 1 ≤ k) (hm : k ≤ m)
    {b : Pair} (hb : 0 < mass b) :
    0 < G m k b ∧ 0 < D m k b ∧ 0 < H m k ∧ 0 < F m k b := by
  have h := spectrum m k b
  have hw := sub_pos.mpr (geometry hk hm).2.2.2
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs : 0 < H m k := lt_of_lt_of_le (by positivity) (H_bounds h2 hm).1
  have hd : 0 < D m k b := lt_of_lt_of_le (by positivity) h.1
  exact ⟨lt_of_lt_of_le (by positivity) h.2.2.1,hd,hs,by unfold F; positivity⟩

def opt (b : Pair) (m k : ℕ) (c : ℝ) := G m k b / c
def relation (m k : ℕ) (b : Pair) := D m k b / F m k b

theorem min_poly {c g : ℝ} (hc : 0 < c) (s t : ℝ) :
    (s - 2*g*t + c*t^2 ≤ s - 2*g*(g/c) + c*(g/c)^2 ↔ t = g/c) := by
  have e : s - 2*g*t + c*t^2 - (s - 2*g*(g/c) + c*(g/c)^2) = c*(t-g/c)^2 := by
    field_simp
    ring
  rw [← sub_nonpos,e]
  constructor
  · intro h
    by_contra hn
    exact (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).not_ge h
  · rintro rfl
    simp

theorem minimizers (h2 : 2 ≤ m) (hk : 1 ≤ k) (hm : k ≤ m)
    {b : Pair} (hb : 0 < mass b) (t : ℝ) :
    (bulk m k b t ≤ bulk m k b (opt b m k (F m k b)) ↔ t = opt b m k (F m k b)) ∧
    (face m k b t ≤ face m k b (opt b m k (D m k b)) ↔ t = opt b m k (D m k b)) ∧
    alpha m k (opt b m k (F m k b)) / alpha m k (opt b m k (D m k b)) = relation m k b := by
  obtain ⟨hg,hd,_,hf⟩ := positive h2 hk hm hb
  have hl := pos m k
  simp only [opt,bulk_poly hm,trace_poly hm]
  refine ⟨min_poly hf _ _,min_poly hd _ _,?_⟩
  unfold alpha relation
  field_simp

end DDM.OverlapFit
