module
public import TrialEnergy

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A D : Form V} {x y z : V} {r : ℝ} {f : Load V}

def pencil (L U : Form V) (r : ℝ) : Form V := L - r^2 • U

def auxiliary (L U : Form V) (f : Load V) (r : ℝ) (x z : V) : Prop :=
  ∀ v, pencil L U r z v = (1-r^2)*f v - r*(U-L) x v

def certificate (L U : Form V) (f : Load V) (r : ℝ) (x z : V) :=
  (pencil U L r x x + pencil L U r z z) / (1-r^2) - 2*f x

theorem Pos.shift (h : Pos A) (y x : V) (r : ℝ) :
    A (y-r • x) (y-r • x) = A y y - 2*r*A x y + r^2*A x x := by
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h.1.eq y x]
  ring

theorem split_shift (h : Fits L U A) (x y : V) (r : ℝ) :
    (A-L) (y-r • x) (y-r • x) + (U-A) (x-r • y) (x-r • y) =
    pencil U L r x x - pencil L U r y y -
    (1-r^2)*(A x x - A y y) - 2*r*(U-L) x y := by
  rw [h.1.shift,h.2.shift,h.2.1.eq y x]
  simp only [pencil,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem auxiliary_balance (hk : Pos (pencil L U r)) (hz : auxiliary L U f r x z) (y : V) :
    pencil L U r (z-y) (z-y) = pencil L U r z z + pencil L U r y y -
      2*((1-r^2)*f y - r*(U-L) x y) := by
  simp only [map_sub,LinearMap.sub_apply,hk.1.eq y z,hz y]
  ring

/-- Identity for any chosen trial, including a trial produced by an external solver. -/
theorem certificate_identity (hl : Pos L) (h : Fits L U A) (hy : A y = f)
    (hk : Pos (pencil L U r)) (hz : auxiliary L U f r x z) :
    pencil U L r x x + pencil L U r z z - (1-r^2)*(loss A x y + 2*f x) =
      pencil L U r (z-y) (z-y) + ((A-L) (y-r • x) (y-r • x) +
        (U-A) (x-r • y) (x-r • y)) := by
  have e := loss_balance (hl.plus_gap h.1) hy x
  rw [map_sub] at e
  rw [auxiliary_balance hk hz,split_shift h]
  have g := congrArg (fun s : ℝ => (1-r^2)*s) e
  linarith only [g]

theorem certified_trial (hl : Pos L) (h : Fits L U A) (hy : A y = f)
    (hr : r^2 < 1) (hk : Pos (pencil L U r)) (hz : auxiliary L U f r x z) :
    loss A x y ≤ certificate L U f r x z := by
  rw [certificate,le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr hr),mul_comm]
  apply sub_nonneg.mp
  rw [certificate_identity hl h hy hk hz]
  exact add_nonneg (hk.2 _) (add_nonneg (h.1.2 _) (h.2.2 _))

theorem matched_equilibrium (hr : r^2 < 1) (hz : auxiliary L U f r x z)
    (hp : (A-L) (z-r • x) = 0) (hq : (U-A) (x-r • z) = 0) : A z = f := by
  apply LinearMap.ext
  intro w
  have P := congrArg (fun g : Load V => g w) hp
  have Q := congrArg (fun g : Load V => r*g w) hq
  have K := hz w
  simp only [map_sub,map_smul,pencil,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.zero_apply] at P Q K
  apply (mul_right_inj' (sub_pos.mpr hr).ne').mp
  linarith only [P,Q,K]

theorem matched_trial (hl : Pos L) (hd : Pos (U-L)) (hr : r^2 < 1)
    (hk : Pos (pencil L U r)) (hz : auxiliary L U f r x z)
    (he : (U-L) (z-r • x) (x-r • z) = 0) :
    ∃ M, Fits L U M ∧ M z = f ∧ loss M x z = certificate L U f r x z := by
  obtain ⟨M,hm,hp,hq⟩ := extremizer hd he
  have hy := matched_equilibrium hr hz hp hq
  refine ⟨M,hm,hy,?_⟩
  have e := certificate_identity hl hm hy hk hz
  simp only [hp,hq,sub_self,map_zero,LinearMap.zero_apply,add_zero] at e
  rw [certificate,eq_sub_iff_add_eq,eq_div_iff (sub_pos.mpr hr).ne',mul_comm]
  exact (sub_eq_zero.mp e).symm

end DDM.Probes
