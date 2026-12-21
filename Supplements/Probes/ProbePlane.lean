module
public import RateExample

@[expose] public section
noncomputable section
namespace DDM.Probes
namespace One
open Pair
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : Form V} {d e a w : V} {f : Load V} {q z : ℝ}


def coords (B : Form V) (d e : V) := (B d).prod (B e)

def residual (B : Form V) (d e : V) := B - pull (coords B d e) L

def lift (d e : V) (x : Space) : V := x.1 • d + x.2 • e

def Frame (B : Form V) (d e : V) : Prop :=
  B d d = 1 ∧ B e e = 1 ∧ B d e = 0

theorem unit_factor (hb : PD B) (hw : w ≠ 0) :
    ∃ t : ℝ, ∃ d, w = t • d ∧ B d d = 1 := by
  have h := hb.2 w hw
  have hp := Real.sqrt_pos.mpr h
  refine ⟨Real.sqrt (B w w), (Real.sqrt (B w w))⁻¹ • w,
    (smul_inv_smul₀ hp.ne' w).symm,?_⟩
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  exact (Real.sq_sqrt h.le).symm

theorem hidden [FiniteDimensional ℝ V] (dim : 3 ≤ Module.finrank ℝ V)
    (hb : PD B) (hd : B d d = 1) (f : Load V) :
    ∃ e, Frame B d e ∧ f e = 0 := by
  let T := (B d).prod f
  have ne : ∃ h : V, h ≠ 0 ∧ T h = 0 := by
    by_contra! hn
    have inj : Function.Injective T := by
      intro x y he
      by_contra h
      exact hn (x-y) (sub_ne_zero.mpr h) (by rw [map_sub,he,sub_self])
    have e := LinearMap.finrank_le_finrank_of_injective inj
    have hh : Module.finrank ℝ Space = 2 := by simp [Space,Module.finrank_prod]
    exact (by omega : ¬ 3 ≤ 2) ((dim.trans e).trans_eq hh)
  obtain ⟨h,hn,hz⟩ := ne
  have hdh : B d h = 0 := congrArg Prod.fst hz
  have hfh : f h = 0 := congrArg Prod.snd hz
  let u := (Real.sqrt (B h h))⁻¹ • h
  have hp := hb.2 h hn
  have hs := Real.sqrt_pos.mpr hp
  refine ⟨u,⟨hd,?_,by simp [u,hdh]⟩,by simp [u,hfh]⟩
  simp only [u,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  exact (Real.sq_sqrt hp.le).symm

theorem coord_apply (B : Form V) (d e x : V) :
    coords B d e x = (B d x,B e x) := rfl

theorem residual_apply (B : Form V) (d e x y : V) :
    residual B d e x y = B x y - (B d x*B d y + B e x*B e y) := by
  simp [residual,pull_eval,coord_apply,L,mat_apply]

theorem Frame.coord (h : Frame B d e) (hb : PD B) (x : Space) :
    coords B d e (lift d e x) = x := by
  rw [coord_apply]
  simp [lift,h.1,h.2.1,h.2.2,hb.1.1.eq e d]

theorem Frame.kills (h : Frame B d e) (hb : PD B) (x : Space) :
    residual B d e (lift d e x) = 0 := by
  apply LinearMap.ext
  intro y
  rw [residual_apply]
  simp [lift,h.1,h.2.1,h.2.2,hb.1.1.eq e d]

theorem Frame.pos (h : Frame B d e) (hb : PD B) :
    Pos (residual B d e) := by
  constructor
  · constructor
    intro x y
    rw [residual_apply,residual_apply,hb.1.1.eq x y]
    ring
  intro x
  let v := lift d e (coords B d e x)
  have hp := hb.1.2 (x-v)
  have hz : residual B d e v = 0 := h.kills hb _
  have hj : coords B d e (x-v) = 0 := by rw [map_sub,h.coord hb,sub_self]
  have e1 : residual B d e (x-v) (x-v) = B (x-v) (x-v) := by
    simp only [residual,LinearMap.sub_apply,pull_eval,hj,map_zero,sub_zero]
  have e2 : residual B d e x v = 0 := by
    rw [residual_apply]
    have hdv : B d v = B d x := congrArg Prod.fst (h.coord hb (coords B d e x))
    have hev : B e v = B e x := congrArg Prod.snd (h.coord hb (coords B d e x))
    rw [hdv,hev,hb.1.1.eq x v]
    simp only [v,lift,coord_apply,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
    ring
  rw [← e1,map_sub (residual B d e) x v,hz,sub_zero,map_sub,e2,sub_zero] at hp
  exact hp

end One
end DDM.Probes
