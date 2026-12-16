module
public import KrylovTrace

@[expose] public section
noncomputable section
open Matrix DDM.KrylovTrace

namespace DDM.RestrictedBasis

/-- This loading gives a unit preconditioned residual at the zero iterate. -/
def f : Full := ![2/5,4/5,-2/5,0]
def q := ras f

theorem load_solved :
    stiffness ![16/25,22/25,8/25,4/25] = f ∧
    q = ![3/5,4/5,0,0] := by
  constructor
  · funext i
    fin_cases i <;> norm_num [stiffness, f]
  · funext i
    fin_cases i <;> norm_num [q, f, ras, solve]

theorem image (m : ℕ) :
    (space fullOp q m).map R = space faceOp (R q) m :=
  restriction fullOp faceOp R intertwines q m

theorem norm_loss :
    (∑ i, q i ^ 2) = 1 ∧ (∑ i, trace q i ^ 2) = 9/25 := by
  rw [load_solved.2]
  norm_num [Fin.sum_univ_succ,KrylovTrace.trace]

theorem no_breakdown :
    (∀ a : ℝ, lhs q ≠ a • q) ∧
    (∀ a : ℝ, reduced (trace q) ≠ a • trace q) := by
  constructor
  · intro a e
    have h := congrFun e 3
    norm_num [action,load_solved.2] at h
  · intro a e
    have h := congrFun e 1
    norm_num [reduced,action,KrylovTrace.trace,liftFace,load_solved.2] at h

theorem restricted_column :
    (∀ m, (space fullOp q m).map R = space faceOp (R q) m) ∧
    (∑ i, q i ^ 2) = 1 ∧ (∑ i, trace q i ^ 2) ≠ 1 ∧
    (∀ a : ℝ, lhs q ≠ a • q) ∧ (∀ a : ℝ, reduced (trace q) ≠ a • trace q) :=
  ⟨image,norm_loss.1,by rw [norm_loss.2]; norm_num,no_breakdown⟩

section Parametrization
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable {Z : Type*} (A : V →ₗ[ℝ] V) (B : U →ₗ[ℝ] U) (T : V →ₗ[ℝ] U)

/-- The trial map Q may even have duplicate columns after restriction.
    H is the full residual represented in any convenient coordinates. -/
theorem parametric_iff {r : V} {m : ℕ} (h : ∀ x, T (A x) = B (T x))
    (Q H : Z → V) (basis : Set.range Q = ↑(space A r m))
    (res : ∀ t, H t = r - A (Q t)) (score : U → ℝ) (t : Z) :
    (∀ s, score (T (H t)) ≤ score (T (H s))) ↔
    ∀ v ∈ space B (T r) m, score (T r - B (T (Q t))) ≤ score (T r - B v) := by
  have link (s : Z) : T (H s) = T r - B (T (Q s)) := by rw [res,map_sub,h]
  rw [← restriction A B T h]
  constructor
  · intro opt v hv
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨s,rfl⟩ := (show x ∈ Set.range Q by rw [basis]; exact hx)
    simpa only [link] using opt s
  · intro opt s
    rw [link,link]
    exact opt _ (Submodule.mem_map.mpr ⟨Q s,
      show Q s ∈ (space A r m : Set V) by rw [← basis];exact ⟨s,rfl⟩,rfl⟩)

end Parametrization
end DDM.RestrictedBasis
