module
public import HiddenPair

@[expose] public section
noncomputable section
namespace DDM.Probes
namespace One
open Pair
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : Form V} {d e a w : V} {f : Load V} {q z : ℝ}


/-- One displacement is chosen before its entire column is observed. -/
def Resolves (B U : Form V) (f : Load V) (w : V) (δ : ℝ) : Prop :=
  ∀ G H u v, Fits B U G → Fits B U H → G w = H w → G u = f → H v = f → f (u-v) ≤ δ

def spanWidth (q : ℝ) (f : Load V) (a : V) := (1-(q^2)⁻¹)*f a

def price (q : ℝ) (f : Load V) (a : V) := rate q^2 * spanWidth q f a

theorem cap_gap (hb : PD B) (hq : 1 < q) : Pos (q^2 • B - B) := by
  constructor
  · constructor
    intro x y
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,hb.1.1.eq x y]
  intro x
  change 0 ≤ q^2*B x x - B x x
  rw [← sub_one_mul]
  exact mul_nonneg (by nlinarith) (hb.1.2 x)

theorem scaled_solution (ha : B a = f) (hq : 1 < q) :
    (q^2 • B) ((q^2)⁻¹ • a) = f := by
  have hp : 0 < q := by linarith
  rw [LinearMap.smul_apply,map_smul,smul_inv_smul₀ (by positivity),ha]

theorem outside_work (h : Frame B d e) (hb : PD B) (ha : B a = f) :
    B (a-f d • d) (a-f d • d) = f a - (f d)^2 := by
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hb.1.1.eq d a,ha,h.1]
  ring

theorem exact_separation (h : Frame B d e) (hb : PD B) (ha : B a = f)
    (he : f e = 0) (hq : 1 < q) (hz : z^2 = q/2) :
    f (trial a d e (f d) 1 (u q z) - trial a d e (f d) (q^2) (v q z)) =
      price q f a + (1-rate q^2)*(1-(q^2)⁻¹)*B (a-f d • d) (a-f d • d) := by
  have k := (saturate hq hz).2.2.2
  have ee (x : Space) : Pair.f x = x.1 := by simp [Pair.f,row]
  simp only [ee,Prod.fst_sub,Pair.a,last] at k
  rw [outside_work h hb ha]
  simp only [trial,price,spanWidth,lift,map_sub,map_add,map_smul,he,smul_eq_mul,
    inv_one,mul_zero,add_zero]
  have g := congrArg (fun r : ℝ => (f d)^2*r) k
  linarith only [g]

theorem plane_lower {δ : ℝ} (h : Frame B d e) (hb : PD B) (ha : B a = f)
    (he : f e = 0) (hq : 1 < q) {t : ℝ} (hw : w = t • d)
    (ok : Resolves B (q^2 • B) f w δ) :
    price q f a + (1-rate q^2)*(1-(q^2)⁻¹)*B (a-f d • d) (a-f d • d) ≤ δ := by
  let z := Real.sqrt (q/2)
  have hz : z^2 = q/2 := Real.sq_sqrt (by linarith)
  obtain ⟨hu,hv⟩ := plane_order hq hz h hb
  obtain ⟨eu,ev,_⟩ := saturate hq hz
  have hq0 : 0 < q := by linarith only [hq]
  rw [← exact_separation h hb ha he hq hz]
  apply ok _ _ _ _ hu hv
  · rw [hw]
    exact same_column q z h hb t
  · exact plane_solution h hb ha he one_pos eu
  exact plane_solution h hb ha he (pow_pos hq0 _) ev

theorem strict_parts (hq : 1 < q) : 0 < 1 - rate q^2 ∧ 0 < 1-(q^2)⁻¹ := by
  have hp : 0 < q := by linarith
  have hr : 0 < rate q := div_pos (by linarith) (by positivity)
  have ht : rate q < 1 := (div_lt_one (by positivity : 0 < q+1)).mpr (by linarith)
  constructor
  · nlinarith
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))

theorem idle {δ : ℝ} (hb : PD B) (ha : B a = f) (hq : 1 < q)
    (ok : Resolves B (q^2 • B) f 0 δ) : spanWidth q f a ≤ δ := by
  have hd := cap_gap hb hq
  have s := ok _ _ _ _ (endpoints hd (.inl rfl)) (endpoints hd (.inr rfl))
    (by rw [map_zero,map_zero]) ha (scaled_solution ha hq)
  rw [map_sub,map_smul,smul_eq_mul] at s
  unfold spanWidth
  linarith only [s]

end One
end DDM.Probes
