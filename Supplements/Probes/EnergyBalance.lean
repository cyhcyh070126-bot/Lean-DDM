module
public import ReactionData

@[expose] public section
/-! A certificate for a single trace when the measuring energy is unknown.
No simultaneous eigenbasis or inverse of a gap matrix is used. -/
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A D : Form V} {a b y : V} {t : ℝ} {f : Load V}

/-- A bound relative to the lower endpoint. -/
def slack (t : ℝ) (L U : Form V) := (1+t)^2 • L - (1-t)^2 • U

def blend (t : ℝ) (a b : V) : V := ((1-t)/2) • a + ((1+t)/2) • b

def leftVec (t : ℝ) (a z : V) : V := (2*t) • a + (1+t) • z

def rightVec (t : ℝ) (b z : V) : V := (2*t) • b + (t-1) • z

def loss (A : Form V) (x y : V) := A (x-y) (x-y)

theorem Pos.plus_gap (hl : Pos L) (hd : Pos (U-L)) : Pos U := by
  convert hd.sum hl using 1
  abel

theorem compliance (hl : Pos L) (hd : Pos (U-L)) (ha : L a = f) (hb : U b = f) :
    (U-L) a b = f (a-b) ∧ f (a-b) = L (a-b) (a-b) + (U-L) b b := by
  have hu := hl.plus_gap hd
  constructor
  · simp only [LinearMap.sub_apply,hu.1.eq a b,ha,hb,map_sub]
  simp only [map_sub,LinearMap.sub_apply,hl.1.eq b a,ha,hb]
  ring

theorem compliance_nonneg (hl : Pos L) (hd : Pos (U-L)) (ha : L a = f) (hb : U b = f) :
    0 ≤ (U-L) a b := by
  rw [(compliance hl hd ha hb).1,(compliance hl hd ha hb).2]
  exact add_nonneg (hl.2 _) (hd.2 _)

theorem blend_shift (t : ℝ) (a b : V) :
    blend t b a - blend t a b = t • (a-b) := by
  unfold blend
  module

theorem two_vectors (t : ℝ) (a b z : V) :
    leftVec t a z = (1+t) • (blend t b a + z) + (t-1) • blend t a b ∧
    rightVec t b z = (1+t) • blend t a b + (t-1) • (blend t b a + z) := by
  unfold leftVec rightVec blend
  constructor <;> module

theorem vector_difference (hp : Pos A) (t : ℝ) (a b z : V) :
    A (leftVec t a z) (leftVec t a z) - A (rightVec t b z) (rightVec t b z) =
    4*t*(A (blend t b a + z) (blend t b a + z) - A (blend t a b) (blend t a b)) := by
  rw [(two_vectors t a b z).1, (two_vectors t a b z).2, hp.expand, hp.expand,
    hp.1.eq (blend t b a + z) (blend t a b)]
  ring

theorem endpoint_balance (hl : Pos L) (hu : Pos U) (ha : L a = f) (hb : U b = f)
    (t : ℝ) (z : V) :
    slack t L U z z - L (leftVec t a z) (leftVec t a z) +
      U (rightVec t b z) (rightVec t b z) = -4*t^2*f (a-b) - 8*t*f z := by
  rw [leftVec,rightVec, hl.expand, hu.expand]
  simp only [slack,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,ha,hb,map_sub]
  ring

theorem loss_balance (hp : Pos A) (hy : A y = f) (x : V) :
    A y y - A x x = 2*f (y-x) - loss A x y := by
  simp only [loss,map_sub,LinearMap.sub_apply,hp.1.eq x y,hy]
  ring

/-- Exact nonnegative decomposition. Each square vanishes at a sharp witness. -/
theorem energy_identity (hl : Pos L) (h : Fits L U A) (ha : L a = f) (hb : U b = f)
    (t : ℝ) (z : V) (hy : A (blend t b a + z) = f) :
    4*t*(t*f (a-b) - loss A (blend t a b) (blend t b a + z)) =
      slack t L U z z +
      (A-L) (leftVec t a z) (leftVec t a z) +
      (U-A) (rightVec t b z) (rightVec t b z) := by
  have hp := hl.plus_gap h.1
  have e := vector_difference hp t a b z
  rw [loss_balance hp hy,add_sub_right_comm,blend_shift,map_add,map_smul,smul_eq_mul] at e
  have d := endpoint_balance hl (hl.plus_gap h.gap) ha hb t z
  simp only [LinearMap.sub_apply]
  linarith only [d,e]

theorem energy_upper (hl : Pos L) (h : Fits L U A) (ha : L a = f) (hb : U b = f)
    (ht : 0 < t) (hk : Pos (slack t L U)) (hy : A y = f) :
    loss A (blend t a b) y ≤ t * f (a-b) := by
  let z := y - blend t b a
  have hz : blend t b a + z = y := add_sub_cancel _ _
  have e := energy_identity hl h ha hb t z (by rw [hz,hy])
  rw [hz] at e
  have kn := add_nonneg (add_nonneg (hk.2 z) (h.1.2 (leftVec t a z))) (h.2.2 (rightVec t b z))
  rw [← e] at kn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right kn (by linarith only [ht]))

end DDM.Probes
