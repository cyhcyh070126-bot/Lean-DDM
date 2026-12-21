module
public import MomentumIdentity

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
namespace Momentum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B A : Form V} {Z : V →ₗ[ℝ] V} {q t : ℝ}
variable {x y a : V} {f : Load V}

def alpha (q : ℝ) := 4 / (q+1)^2

theorem cost_init (hq : 1 < q) (sa : Pos A) (hy : A y = f)
    (ha : a = y + half q • (y + Z y)) :
    charge A Z (q⁻¹ • a-y) ((half q/q) • y) = rate q * One.spanWidth q f a := by
  have hp : 0 < q := by linarith
  have hh : 0 < q+1 := by linarith
  have start (v : V) :
      charge A Z (Z v + rate q • v) v =
        (1+rate q^2)*A v v + 2*rate q*A v (Z v) := by
    have e := sa.expand (Z v) v 1 (rate q)
    rw [one_smul,sa.1.eq (Z v) v] at e
    rw [charge,e]
    ring
  rw [init_eq hq ha,start,One.spanWidth,ha]
  simp only [map_add,map_smul,LinearMap.smul_apply,smul_eq_mul,hy]
  unfold rate half
  field_simp
  ring

theorem error_step (hb : PD B) (sc : Scale B A Z q) (hq : 1 < q) (hy : A y = f)
    {p r : V} (step : B r = B (x + rate q^2 • (x-p)) + alpha q • (f-A x)) :
    r-y = (-2*rate q) • Z (x-y) - rate q^2 • (p-y) := by
  have hq' : 0 < q+1 := by linarith
  have a1 : alpha q * half q = 2*rate q := by unfold rate half alpha; field_simp; ring
  have a2 : 1 + rate q^2 = alpha q + 2*rate q := by unfold rate alpha; field_simp; ring
  rw [← hy,← map_sub A,sc,← map_smul B,← map_add B] at step
  rw [inject hb step,show y-x = -(x-y) by abel,map_neg Z]
  calc
    _ = ((1+rate q^2) - alpha q - alpha q*half q) • (x-y)
        + (-(alpha q*half q)) • Z (x-y) - rate q^2 • (p-y) := by module
    _ = _ := by rw [a1,a2]; module

/-- The two entries store the previous and current traces. Each new step uses
only one unknown reaction at the current trace and a solve with B. -/
def Run (B A : Form V) (f : Load V) (a : V) (q : ℝ) (p x : ℕ → V) : Prop :=
  p 0 = -(q⁻¹ • a) ∧ x 0 = q⁻¹ • a ∧ ∀ i, p (i+1) = x i ∧
    B (x (i+1)) = B (x i + rate q^2 • (x i - p i)) + alpha q • (f-A (x i))

/-- Optimal squared energy loss for fixed-coefficient momentum with a symmetric start. -/
theorem solver [FiniteDimensional ℝ V] (hb : PD B) (ha : B a = f) (hq : 1 < q)
    (fit : Fits B (q^2 • B) A) (hy : A y = f)
    {p x : ℕ → V} (run : Run B A f a q p x) (n : ℕ) :
    loss A (x n) y ≤ rate q * width q n f a := by
  obtain ⟨Z,sc⟩ := make_scale hb A hq
  obtain ⟨sym,le⟩ := contractions hb fit hq sc
  have e := inject hb ((ha.trans hy.symm).trans (sc y))
  have sa := (hb.increase fit.1).1
  have inv (k : ℕ) : ∃ v, tracks Z (rate q) (p k-y) (x k-y) v ∧
      charge A Z (x k-y) v = rate q * width q k f a := by
    induction k with
    | zero =>
      rw [run.1,run.2.1,width,pow_zero,one_mul]
      exact ⟨_,init_track hq e,cost_init hq sa hy e⟩
    | succ i ih =>
      obtain ⟨v,tr,en⟩ := ih
      obtain ⟨w,tw,ew⟩ := propagate sa sym tr (error_step hb sc hq hy (run.2.2 i).2)
      rw [(run.2.2 i).1]
      refine ⟨w,tw,?_⟩
      rw [ew,en,width,width,pow_succ (rate q^2) i]
      ring
  obtain ⟨v,_,eq⟩ := inv n
  rw [← eq,charge,loss]
  linarith only [le v]

end Momentum

end DDM.Probes.Game
