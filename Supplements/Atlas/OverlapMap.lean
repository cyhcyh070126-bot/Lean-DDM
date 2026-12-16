module
public import TraceRank

@[expose] public section
noncomputable section
open DDM.KrylovTrace DDM.KrylovTrace.Family
namespace DDM.OverlapMap

/-- Each half is indexed from its exterior boundary. Only 1,...,m are retained. -/
abbrev Half := ℕ → ℝ
abbrev State := Half × Half
abbrev Pair := ℝ × ℝ

def last (m k : ℕ) := 2*m-1-k
def L (m k : ℕ) : ℝ := (last m k : ℝ) + 2
def mirror (m : ℕ) (x y : Half) (j : ℕ) := if j ≤ m then x j else y (2*m+1-j)
def slope (m k j : ℕ) : ℝ := if j ≤ m then (j:ℝ) / L m k else 0

def pick (k : ℕ) : State →ₗ[ℝ] Pair where
  toFun x := (x.1 k,x.2 k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extRows (m k : ℕ) : Pair →ₗ[ℝ] State where
  toFun b := (fun j => slope m k j*b.2, fun j => slope m k j*b.1)
  map_add' a b := by ext j <;> simp [mul_add]
  map_smul' t b := by ext j <;> simp <;> ring

def A (m k : ℕ) : State →ₗ[ℝ] State := LinearMap.id - (extRows m k).comp (pick k)
def B (m k : ℕ) : Pair →ₗ[ℝ] Pair := LinearMap.id - (pick k).comp (extRows m k)

variable {m k : ℕ}

theorem geometry (hk : 1 ≤ k) (hm : k ≤ m) :
    m < last m k + 2 ∧ 2*m+1-(last m k + 2) = k ∧
    L m k + (k:ℝ) = 2*m+1 ∧ (k:ℝ) < L m k := by
  have h : last m k + 2 + k = 2*m+1 := by unfold last; omega
  have h1 : m < last m k + 2 := by omega
  refine ⟨h1,by omega,?_,?_⟩
  · unfold L
    exact_mod_cast h
  · unfold L
    exact_mod_cast (show k < last m k + 2 by omega)

theorem pos (m k : ℕ) : 0 < L m k := by unfold L; positivity

theorem side (hk : 1 ≤ k) (hm : k ≤ m) (x y : Half) (hx : x 0 = 0) :
    (∃ u, solves (last m k) (mirror m x y) u) ∧
    ∀ u, solves (last m k) (mirror m x y) u →
      ∀ j ≤ m, u j = x j - slope m k j*y k := by
  obtain ⟨hl,hr,_,_⟩ := geometry hk hm
  have h0 : mirror m x y 0 = 0 := by simp [mirror,hx]
  refine ⟨⟨_,solves_patch _ _ h0⟩,?_⟩
  intro u hu j hj
  rw [unique_patch _ _ _ h0 hu j (by omega)]
  have h : mirror m x y (last m k+2) = y k := by
    simp only [mirror,ite_eq_right (not_le.mpr hl),hr]
  rw [localField,h]
  simp only [mirror,ite_eq_left hj,slope,L]
  ring

theorem assemble (hk : 1 ≤ k) (hm : k ≤ m) (x : State)
    (hz : x.1 0 = 0 ∧ x.2 0 = 0) (u v : Half)
    (hu : solves (last m k) (mirror m x.1 x.2) u)
    (hv : solves (last m k) (mirror m x.2 x.1) v) (j : ℕ) (hj : j ≤ m) :
    (u j,v j) = ((A m k x).1 j,(A m k x).2 j) :=
  Prod.ext ((side hk hm _ _ hz.1).2 u hu j hj) ((side hk hm _ _ hz.2).2 v hv j hj)

theorem intertwine (m k : ℕ) (x : State) :
    pick k (A m k x) = B m k (pick k x) := rfl

theorem swap_twice (m k : ℕ) (b : Pair) :
    pick k (extRows m k (pick k (extRows m k b))) = (slope m k k)^2 • b := by
  ext <;> simp [pick,extRows] <;> ring

theorem reach (hk : 1 ≤ k) (hm : k ≤ m) :
    (∀ r, TraceRank.Reaches (A m k) r 3) ∧ (∀ b, TraceRank.Reaches (B m k) b 2) := by
  have hp := pos m k
  have hs : slope m k k < 1 := by
    rw [slope,ite_eq_left hm,div_lt_one hp]
    exact (geometry hk hm).2.2.2
  have hn : 0 ≤ slope m k k := by rw [slope,ite_eq_left hm]; positivity
  exact TraceRank.two_traces _ _ (pick k) (extRows m k) (by nlinarith : (slope m k k)^2 ≠ 1)
    (fun _ => rfl) (fun _ => rfl) (swap_twice m k)

theorem range (m k n : ℕ) (x : State) :
    (space (A m k) x n).map (pick k) = space (B m k) (pick k x) n :=
  restriction _ _ _ (intertwine m k) x n

/-- Thus any trace-supported right-hand side has a homogeneous-boundary lifting. -/
def pulse (k : ℕ) (s : ℝ) (j : ℕ) := if j = k then s else 0
def load (k : ℕ) (b : Pair) : State := (pulse k b.1,pulse k b.2)

theorem load_trace (k : ℕ) (b : Pair) : pick k (load k b) = b := by simp [pick,load,pulse]

theorem lifting (hk : 1 ≤ k) (hm : k ≤ m) (b : Pair) :
    ∃ x : State, (x.1 0 = 0 ∧ x.2 0 = 0) ∧ A m k x = load k b ∧
      (∀ j > m, x.1 j = 0 ∧ x.2 j = 0) := by
  obtain ⟨x,_,hx⟩ := (reach hk hm).1 (load k b)
  have h (j : ℕ) (hj : j ≠ k) (hs : slope m k j = 0) : x.1 j = 0 ∧ x.2 j = 0 := by
    have a := congrFun (congrArg Prod.fst hx) j
    have c := congrFun (congrArg Prod.snd hx) j
    simp [A,extRows,load,pulse,hs,hj] at a c
    exact ⟨a,c⟩
  exact ⟨x,h 0 (by omega) (by simp [slope]),hx,fun j hj =>
    h j (by omega) (by simp [slope,not_le.mpr hj])⟩

end DDM.OverlapMap
