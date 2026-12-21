module
public import GameEnergy

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
namespace Momentum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B A : Form V} {Z : V →ₗ[ℝ] V} {q t : ℝ}
variable {x y a : V} {f : Load V}

def half (q : ℝ) := (q^2-1)/2

def Scale (B A : Form V) (Z : V →ₗ[ℝ] V) (q : ℝ) : Prop :=
  ∀ x, A x = B (x + half q • (x + Z x))

theorem inject (hb : PD B) (e : B x = B y) : x = y := by
  by_contra hn
  have ne := (hb.2 _ (sub_ne_zero.mpr hn)).ne'
  apply ne
  rw [map_sub B,e,sub_self,LinearMap.zero_apply]

theorem make_scale [FiniteDimensional ℝ V] (hb : PD B) (A : Form V) (hq : 1 < q) :
    ∃ Z, Scale B A Z q := by
  let T := (B.toDual hb.nondegenerate).symm.toLinearMap.comp A
  have eq (x : V) : B (T x) = A x := (B.toDual hb.nondegenerate).apply_symm_apply _
  let I := LinearMap.id (R := ℝ) (M := V)
  have ne : half q ≠ 0 := by unfold half; nlinarith
  refine ⟨(half q)⁻¹ • (T-I) - I,fun x => ?_⟩
  change A x = B (x + half q • (x + ((half q)⁻¹ • (T x-x) - x)))
  rw [show x + ((half q)⁻¹ • (T x-x) - x) = (half q)⁻¹ • (T x-x) by abel,smul_inv_smul₀ ne,show x+(T x-x)=T x by abel,eq]

theorem Scale.eval (sc : Scale B A Z q) (x y : V) :
    A x y = B x y + half q * (B x y + B (Z x) y) := by
  rw [sc x]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem contractions (hb : PD B) (fit : Fits B (q^2 • B) A) (hq : 1 < q)
    (sc : Scale B A Z q) :
    (∀ x y, A (Z x) y = A x (Z y)) ∧ ∀ x, A (Z x) (Z x) ≤ A x x := by
  have hp : 0 < half q := by unfold half; nlinarith
  have sa := (hb.increase fit.1).1.1
  have sym (x y : V) : B (Z x) y = B x (Z y) := by
    apply mul_left_cancel₀ hp.ne'
    have eq := sa.eq x y
    rw [sc.eval,sc.eval y x,hb.1.1.eq y x,hb.1.1.eq (Z y) x] at eq
    linarith only [eq]
  have lo (x : V) : 0 ≤ B x x + B (Z x) x := by
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [fit.1.bounds x,sc.eval x x]
  have hi (x : V) : B (Z x) x ≤ B x x := by
    apply le_of_mul_le_mul_left _ hp
    have h : A x x ≤ q^2 * B x x := fit.2.bounds x
    have p := sc.eval x x
    unfold half at p ⊢
    linarith only [h,p]
  constructor
  · intro x y
    rw [sc.eval,sc.eval x (Z y),sym x y,sym (Z x) y]
  intro x
  have p := lo (x-Z x)
  have r := hi (x+Z x)
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
    sym (Z x) x,hb.1.1.eq x (Z x)] at p r
  have le : 0 ≤ B x x - B (Z x) (Z x) := by linarith only [p,r]
  rw [sc.eval,sc.eval x x]
  linarith only [le,mul_le_mul_of_nonneg_left r hp.le]

end Momentum

end DDM.Probes.Game
