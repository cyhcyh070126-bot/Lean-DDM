module

public import DDM.Guard

@[expose] public section
/-! Exact rational two-component test case. -/
namespace FEMNO.Pair
open FEMNO.Interface
abbrev V := Bool → Rat
def ids : List Bool := [false,true]
def vec (x y : Rat) : V := fun i => if i then y else x
def F (x : V) : V :=
  vec (4*x false - x true - 1/5) (4*x true - x false - 7/10)
def z : V := vec (1/10) (1/5)
def backup (x : V) : V := fun i => x i - (F x i)/4
def proposal (x : V) : V :=
  fun i => x i - (F x i + vec (3/100) (-3/100) i)/4
def biased : V := vec (47/500) (103/500)

theorem root (i : Bool) : F z i = 0 := by
  cases i <;> decide +kernel

theorem coercive : Strong ids F 3 := by
  intro x y
  have he := Lean.Grind.OrderedRing.sq_nonneg
    (a := (x false-y false)-(x true-y true))
  simp [ids,norm2,dot,diff,F,vec]
  grind

theorem backup_ratio (x : V) :
    merit ids F (backup x) = (1/16)*merit ids F x := by
  simp [merit,ids,norm2,dot,F,backup,vec]
  grind

theorem rejected_fixed_point :
    proposal biased = biased ∧ merit ids F biased = 9/5000 ∧
    choose (merit ids F) (1/16) biased (proposal biased) (backup biased) = backup biased ∧
    norm2 ids (diff biased z) > (1/1000)^2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    cases i <;> decide +kernel
  · decide +kernel
  · unfold choose
    rw [ite_eq_right (by decide +kernel)]
  · decide +kernel

/- An end-to-end certificate valid even for a changing, arbitrary proposal sequence. -/
theorem certified (x y : Nat → V)
    (link : ∀ k, x (k+1) = choose (merit ids F) (1/16) (x k) (y k) (backup (x k)))
    (n : Nat) : 3^2*norm2 ids (diff (x n) z) ≤ (1/16)^n*norm2 ids (F (x 0)) := by
  apply guarded_error ids F (by decide +kernel) coercive z root
    (by decide +kernel) x y (fun k => backup (x k)) _ link n
  intro k
  have := backup_ratio (x k); grind

end FEMNO.Pair
