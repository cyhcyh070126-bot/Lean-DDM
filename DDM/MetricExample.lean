module

public import DDM.SharpDN
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
/-! An optimal, convergent D–N step can increase the Euclidean error.
Everything here concerns two real degrees of freedom and zero loads. -/
open Matrix Filter Topology DDM.MatrixEnergy DDM.SharpDN
noncomputable section
namespace DDM.MetricExample

def N : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,1]
def D : Matrix (Fin 2) (Fin 2) ℝ := !![4,4;4,4]

theorem energies (x : Fin 2 → ℝ) :
    Q N x = (x 0)^2+(x 0+x 1)^2 ∧ Q D x = 4*(x 0+x 1)^2 := by
  simp [Q,N,D,mulVec,dotProduct,Fin.sum_univ_two]
  constructor <;> ring

theorem data : N.PosDef ∧ D.PosSemidef ∧ N * D ≠ D * N := by
  have n : N.IsHermitian := by
    unfold IsHermitian
    ext i j
    revert i j
    simp [N,Fin.forall_fin_two]
  have d : D.IsHermitian := by
    unfold IsHermitian
    ext i j
    revert i j
    simp [D,Fin.forall_fin_two]
  refine ⟨PosDef.of_dotProduct_mulVec_pos n ?_, PosSemidef.of_dotProduct_mulVec_nonneg d ?_, ?_⟩
  · intro x hx
    rw [star_trivial]
    change 0 < Q N x
    rw [(energies x).1]
    by_contra! h
    have e : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0),sq_nonneg (x 0+x 1)])
    rw [e,zero_add] at h
    have f : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 1)])
    exact hx (funext (Fin.forall_fin_two.mpr ⟨e,f⟩))
  · intro x
    rw [star_trivial]
    change 0 ≤ Q D x
    rw [(energies x).2]
    positivity
  · intro h
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [N,D,Matrix.mul_apply,Fin.sum_univ_two] at e

theorem interval : Ends N (N+D) 1 5 := by
  have q (x : Fin 2 → ℝ) : Q (N+D) x = Q N x + Q D x := by
    rw [Q,Q,Q,add_mulVec,dotProduct_add]
  refine ⟨zero_lt_one,by norm_num,fun x => ?_,⟨![1,-1],?_,?_⟩,⟨![0,1],?_,?_⟩⟩
  · rw [q,(energies x).1,(energies x).2]
    constructor <;> linarith [sq_nonneg (x 0),sq_nonneg (x 0 + x 1)]
  · intro h
    have e := congrFun h 0
    norm_num at e
  · rw [q]
    norm_num [(energies _).2]
  · intro h
    have e := congrFun h 1
    norm_num at e
  · rw [q,(energies _).1,(energies _).2]
    norm_num

theorem optimal_step :
    Uniform N D 0 0 0 (1/3) (2/3) ∧
    (∀ w r, 0 ≤ r → Uniform N D 0 0 0 w r → 2/3 ≤ r) ∧
    (∀ x, Tendsto (fun n : ℕ => (update N D 0 0 (1/3))^[n] x) atTop (𝓝 0)) := by
  have hz : (N+D) *ᵥ 0 = 0+0 := by simp
  have opt := optimal data.1 data.2.1 interval hz
  norm_num at opt
  refine ⟨opt.1,opt.2,fun x => ?_⟩
  apply (energy_topology data.1 _ 0).mpr
  exact (convergence_iff data.1 data.2.1 interval hz).mpr (by norm_num) x

theorem transient :
    let x : Fin 2 → ℝ := ![1,0]
    let y := update N D 0 0 (1/3) x
    y = ![2/3,-4/3] ∧ Q N y < Q N x ∧ x ⬝ᵥ x < y ⬝ᵥ y := by
  intro x y
  have hz : (N+D) *ᵥ 0 = 0+0 := by simp
  have e : y = ![2/3,-4/3] := by
    apply data.1.mulVec_injective
    have h := link data.1 hz (1/3) x
    rw [sub_zero,sub_zero] at h
    refine h.trans ?_
    apply funext
    rw [Fin.forall_fin_two]
    norm_num [x,N,D,mulVec,dotProduct,Fin.sum_univ_two]
  refine ⟨e,?_⟩
  rw [e,(energies _).1,(energies _).1]
  norm_num [x,dotProduct,Fin.sum_univ_two]

end DDM.MetricExample
