module
public import ProbePlane

@[expose] public section
noncomputable section
namespace DDM.Probes
namespace One
open Pair
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : Form V} {d e a w : V} {f : Load V} {q z : ℝ}


def extend (B : Form V) (d e : V) (s : ℝ) (K : Form Space) :=
  s • residual B d e + pull (coords B d e) K

def trial (a d e : V) (r s : ℝ) (x : Space) :=
  s⁻¹ • (a-r • d) + r • lift d e x

theorem extend_base (B : Form V) (d e : V) (q : ℝ) :
    extend B d e 1 L = B ∧ extend B d e (q^2) (top q) = q^2 • B := by
  constructor
  · rw [extend,one_smul,residual]
    abel
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [extend,residual_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    pull_eval,coord_apply,top,mat_apply]
  ring

theorem extend_order {s t : ℝ} {K J : Form Space}
    (h : Frame B d e) (hb : PD B) (hs : s ≤ t) (hk : Pos (J-K)) :
    Pos (extend B d e t J - extend B d e s K) := by
  have pos : Pos ((t-s) • residual B d e) := by
    have p := h.pos hb
    exact ⟨⟨fun x y => by simp only [LinearMap.smul_apply,p.1.eq x y]⟩,
      fun x => mul_nonneg (sub_nonneg.mpr hs) (p.2 x)⟩
  convert pos.sum (hk.pullback (coords B d e)) using 1
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [extend,pull_sub,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem plane_order (hq : 1 < q) (hz : z^2 = q/2) (h : Frame B d e) (hb : PD B) :
    Fits B (q^2 • B) (extend B d e 1 (lo q z)) ∧
    Fits B (q^2 • B) (extend B d e (q^2) (hi q z)) := by
  obtain ⟨hl,hm⟩ := nested hq hz
  have hh := hl.legal (initial q)
  rw [actual hq z] at hh
  have hu := ((posterior hh).mp (endpoints hh.2.2 (.inr rfl))).1.2
  rw [(cuts hq hz).2] at hu
  have h1 := extend_order h hb (le_refl 1) hl.1
  have h2 := extend_order h hb (show 1 ≤ q^2 by nlinarith) hm
  have h3 := extend_order h hb (le_refl (q^2)) hu
  rw [(extend_base B d e q).1] at h1
  rw [(extend_base B d e q).2] at h3
  refine ⟨⟨h1,?_⟩,⟨?_,h3⟩⟩
  · convert h3.sum h2 using 1
    abel
  convert h2.sum h1 using 1
  abel

theorem same_column (q z : ℝ) (h : Frame B d e) (hb : PD B) (t : ℝ) :
    extend B d e 1 (lo q z) (t • d) = extend B d e (q^2) (hi q z) (t • d) := by
  have kill : residual B d e d = 0 := by simpa [lift] using h.kills hb (1,0)
  have ej : coords B d e d = (1,0) := by simpa [lift] using h.coord hb (1,0)
  rw [map_smul,map_smul]
  apply congrArg
  apply LinearMap.ext
  intro x
  simp [extend,kill,pull_eval,ej,lo,hi,mat_apply]

theorem plane_solution (h : Frame B d e) (hb : PD B) (ha : B a = f)
    (he : f e = 0) {s : ℝ} (hs : 0 < s) {K : Form Space} {x : Space} (hk : K x = Pair.f) :
    extend B d e s K (trial a d e (f d) s x) = f := by
  have eq : coords B d e (a-f d • d) = 0 := by
    simp [coord_apply,hb.1.1.eq d a,hb.1.1.eq e a,hb.1.1.eq e d,h.1,h.2.2,ha,he]
  let p := a-f d • d
  have ep (y : V) : residual B d e p y = f y - f d*B d y := by
    simp only [residual,LinearMap.sub_apply,pull_eval,show coords B d e p = 0 from eq,
      map_zero,LinearMap.zero_apply,sub_zero]
    simp only [p,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,ha]
  have et : residual B d e (trial a d e (f d) s x) = s⁻¹ • residual B d e p := by
    rw [trial,map_add,map_smul,map_smul,h.kills hb,smul_zero,add_zero]
  have ej : coords B d e (trial a d e (f d) s x) = f d • x := by
    rw [trial,map_add,map_smul,map_smul,h.coord hb,eq,smul_zero,zero_add]
  apply LinearMap.ext
  intro y
  rw [extend,LinearMap.add_apply,LinearMap.add_apply,pull_eval,ej,map_smul K,
    hk,LinearMap.smul_apply,et,LinearMap.smul_apply,LinearMap.smul_apply,ep]
  simp [Pair.f,row,coord_apply,hs.ne']

end One
end DDM.Probes
