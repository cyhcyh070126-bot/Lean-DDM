module
public import RestrictedBasis

@[expose] public section
noncomputable section
open DDM.KrylovTrace
namespace DDM.TraceRank

variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]

def Reaches (A : V →ₗ[ℝ] V) (r : V) (m : ℕ) := ∃ x ∈ space A r m, A x = r

theorem trial (A : V →ₗ[ℝ] V) (r : V) {i m : ℕ} (hi : i < m) :
    A^[i] r ∈ space A r m :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,hi⟩,rfl⟩)

theorem second (A J : V →ₗ[ℝ] V) (r : V) {θ : ℝ}
    (act : ∀ x, A x = x - J x) (hθ : θ ≠ 1) (he : J (J r) = θ • r) :
    Reaches A r 2 := by
  have hn : 1-θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  have h0 : r ∈ space A r 2 := trial A r (i:=0) (by decide)
  have h1 : A r ∈ space A r 2 := trial A r (i:=1) (by decide)
  have hj : J r ∈ space A r 2 := by
    simpa only [act,sub_sub_cancel] using Submodule.sub_mem _ h0 h1
  refine ⟨(1-θ)⁻¹ • (r+J r),Submodule.smul_mem _ _ (Submodule.add_mem _ h0 hj),?_⟩
  rw [map_smul,map_add,act,act,he,show r-J r+(J r-θ • r)=(1-θ) • r by
    rw [sub_smul,one_smul]; abel,inv_smul_smul₀ hn]

theorem third (A J : V →ₗ[ℝ] V) (r : V) {θ : ℝ}
    (act : ∀ x, A x = x - J x) (hθ : θ ≠ 1) (he : J (J (J r)) = θ • J r) :
    Reaches A r 3 := by
  have hn : 1-θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  have h0 : r ∈ space A r 3 := trial A r (i:=0) (by decide)
  have h1 : A r ∈ space A r 3 := trial A r (i:=1) (by decide)
  have h2 : A (A r) ∈ space A r 3 := trial A r (i:=2) (by decide)
  have hj : J r ∈ space A r 3 := by
    simpa only [act,sub_sub_cancel] using Submodule.sub_mem _ h0 h1
  have hj2 : J (J r) ∈ space A r 3 := by
    have h : A (J r) ∈ space A r 3 := by
      simpa only [act r,map_sub,sub_sub_cancel] using Submodule.sub_mem _ h1 h2
    simpa only [act,sub_sub_cancel] using Submodule.sub_mem _ hj h
  refine ⟨r + (1-θ)⁻¹ • (J r + J (J r)), Submodule.add_mem _ h0
    (Submodule.smul_mem _ _ (Submodule.add_mem _ hj hj2)),?_⟩
  rw [map_add,map_smul,map_add,act,act,act,he,
    show J r - J (J r) + (J (J r)-θ • J r) = (1-θ) • J r by
      rw [sub_smul,one_smul]; abel,inv_smul_smul₀ hn,sub_add_cancel]

theorem two_traces (A : V →ₗ[ℝ] V) (B : U →ₗ[ℝ] U)
    (T : V →ₗ[ℝ] U) (E : U →ₗ[ℝ] V) {θ : ℝ} (hθ : θ ≠ 1)
    (full : ∀ x, A x = x - E (T x)) (face : ∀ x, B x = x - T (E x))
    (cycle : ∀ x, T (E (T (E x))) = θ • x) :
    (∀ r, Reaches A r 3) ∧ (∀ y, Reaches B y 2) := by
  constructor
  · intro r
    apply third A (E.comp T) r full hθ
    exact (congrArg E (cycle (T r))).trans (map_smul E θ (T r))
  · exact fun y => second B (T.comp E) y face hθ (cycle y)

def extend : Face →ₗ[ℝ] Full where
  toFun y := ![y 1/4,y 1/2,y 0/2,y 0/4]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring

theorem four_nodes :
    (∀ r, Reaches fullOp r 3) ∧ (∀ y, Reaches faceOp y 2) := by
  apply two_traces fullOp faceOp R extend (θ:=1/16) (by norm_num)
  · intro x
    change lhs x = x - extend (trace x)
    rw [action]
    funext i
    fin_cases i <;> rfl
  · intro y
    change reduced y = y - trace (extend y)
    rw [reduced,action]
    funext i
    fin_cases i <;> rfl
  · intro y
    change trace (extend (trace (extend y))) = _
    funext i
    fin_cases i <;> simp [trace,extend] <;> ring

open DDM.RestrictedBasis

def wall : Submodule ℝ Full where
  carrier := {x | 4*x 0 = 3*x 1}
  add_mem' := by
    intro x y hx hy
    change 4*x 0 = 3*x 1 at hx
    change 4*y 0 = 3*y 1 at hy
    change 4*(x 0+y 0) = 3*(x 1+y 1)
    linarith
  zero_mem' := by change (4:ℝ)*0=3*0; norm_num
  smul_mem' := by
    intro a x hx
    change 4*x 0 = 3*x 1 at hx
    change 4*(a*x 0) = 3*(a*x 1)
    linarith [congrArg (fun t => a*t) hx]

theorem needs_three : ¬ Reaches fullOp q 2 := by
  have h : space fullOp q 2 ≤ wall := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · change 4*q 0 = 3*q 1
      norm_num [load_solved.2]
    · change 4*lhs q 0 = 3*lhs q 1
      norm_num [action,load_solved.2]
  rintro ⟨v,hv,e⟩
  have eq : 4*v 0 = 3*v 1 := h hv
  change lhs v = q at e
  rw [action,load_solved.2] at e
  have a := congrFun e 0
  have b := congrFun e 1
  have c := congrFun e 3
  norm_num at a b c
  linarith

theorem needs_two : ¬ Reaches faceOp (R q) 1 := by
  have h : space faceOp (R q) 1 ≤ LinearMap.ker (LinearMap.proj 1 : Face →ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    change trace q 1 = 0
    norm_num [trace,load_solved.2]
  rintro ⟨v,hv,e⟩
  have eq : v 1 = 0 := h hv
  change reduced v = trace q at e
  rw [reduced,action,load_solved.2] at e
  have a := congrFun e 0
  have b := congrFun e 1
  norm_num [trace,liftFace] at a b
  linarith

theorem sharp :
    (Reaches fullOp q 3 ∧ ¬ Reaches fullOp q 2) ∧
    (Reaches faceOp (R q) 2 ∧ ¬ Reaches faceOp (R q) 1) :=
  ⟨⟨four_nodes.1 q,needs_three⟩,four_nodes.2 (R q),needs_two⟩

end DDM.TraceRank
