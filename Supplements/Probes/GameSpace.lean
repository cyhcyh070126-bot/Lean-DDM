module
public import OneQuery

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {B : Form V} {d w : V} {q l u m h : ℝ}

def sqForm (g : Load V) : Form V := g.smulRight g

theorem sqForm_apply (g : Load V) (x y : V) : sqForm g x y = g x * g y := rfl

theorem sqForm_symm (g : Load V) : (sqForm g).IsSymm :=
  ⟨fun x y => mul_comm (g x) (g y)⟩

def slice (B : Form V) (d : V) (k l : ℝ) : Form V :=
  k • B + (l-k) • sqForm (B d)

theorem slice_apply (x : V) (k l : ℝ) :
    slice B d k l x x = k*B x x+(l-k)*(B d x)^2 := by
  simp only [slice,LinearMap.add_apply,LinearMap.smul_apply,sqForm_apply,smul_eq_mul,sq]

theorem scale_symm {A : Form V} (ha : A.IsSymm) (k : ℝ) : (k • A).IsSymm :=
  ⟨fun x y => congrArg (k * ·) (ha.eq x y)⟩

theorem slice_symm (hb : PD B) (d : V) (k l : ℝ) : (slice B d k l).IsSymm :=
  (scale_symm hb.1.1 k).add (scale_symm (sqForm_symm _) _)

theorem slice_solve (hd : B d d = 1) (k : ℝ) (hl : 0 < l) :
    slice B d k l (l⁻¹ • d) = B d := by
  ext x
  simp only [slice,LinearMap.add_apply,LinearMap.smul_apply,map_smul,
    smul_eq_mul,sqForm_apply,hd]
  field_simp
  ring

def rest (B : Form V) (d : V) (J : W →ₗ[ℝ] V) (R : V →ₗ[ℝ] W) : Form V :=
  B - sqForm (B d) - pull R (pull J B)

structure Split (B : Form V) (d w : V) (J : W →ₗ[ℝ] V) (R : V →ₗ[ℝ] W) : Prop where
  unit : B d d = 1
  definite : PD (pull J B)
  orth : ∀ v, B d (J v) = 0
  back : ∀ v, R (J v) = v
  load : R d = 0
  query : R w = 0
  pos : Pos (rest B d J R)
  kill : rest B d J R d = 0
  vanish : ∀ v, rest B d J R (J v) = 0

variable {J : W →ₗ[ℝ] V} {R : V →ₗ[ℝ] W}

theorem splitting (hb : PD B) (hd : B d d = 1)
    (hj : Function.Injective J) (od : ∀ v, B d (J v) = 0)
    (ow : ∀ v, B w (J v) = 0)
    (pr : ∀ z v, B (J (R z)) (J v) = B z (J v)) : Split B d w J R := by
  have hw := hb.pull_inj hj
  have van (z : V) (hh : ∀ v, B z (J v) = 0) : R z = 0 := by
    by_contra ne
    exact (hw.2 (R z) ne).ne' ((pr z (R z)).trans (hh (R z)))
  have rd := van d od
  have back (v : W) : R (J v) = v := by
    by_contra ne
    have eq : pull J B (R (J v)) = pull J B v := LinearMap.ext (pr (J v))
    have zz := (hw.2 _ (sub_ne_zero.mpr ne)).ne'
    apply zz
    rw [map_sub (pull J B),eq,sub_self,LinearMap.zero_apply]
  have pos : Pos (rest B d J R) := by
    refine ⟨(hb.1.1.sub (sqForm_symm _)).sub (hw.1.pullback R).1,?_⟩
    intro x
    have h1 := hb.1.2 (x - B d x • d - J (R x))
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      hd, hb.1.1.eq x d, hb.1.1.eq (J (R x)) d, od, hb.1.1.eq (J (R x)) x,
      pr x (R x)] at h1
    change 0 ≤ B x x - B d x * B d x - B (J (R x)) (J (R x))
    linarith only [h1,pr x (R x)]
  refine ⟨hd,hw,od,back,rd,van w ow,pos,pos.zero_action ?_,fun v => pos.zero_action ?_⟩
  · simp only [rest,LinearMap.sub_apply,sqForm_apply,hd,rd,pull_eval,map_zero,
      one_mul,sub_self]
  · simp only [rest,LinearMap.sub_apply,sqForm_apply,od,pull_eval,back,
      zero_mul,sub_zero,sub_self]

def hiddenSpace (B : Form V) (d w : V) := LinearMap.ker ((B d).prod (B w))

theorem enough [FiniteDimensional ℝ V] {n : ℕ} (dim : 2*(n+1)+1 ≤ Module.finrank ℝ V) :
    2*n+1 ≤ Module.finrank ℝ ↥(hiddenSpace B d w) := by
  let T := (B d).prod (B w)
  have hr := T.finrank_range_add_finrank_ker
  have le := T.range.finrank_le
  have eq : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  change 2*n+1 ≤ Module.finrank ℝ ↥T.ker
  omega

theorem hide [FiniteDimensional ℝ V] (hb : PD B) (hd : B d d = 1) (w : V) :
    ∃ R, Split B d w (hiddenSpace B d w).subtype R := by
  let S := hiddenSpace B d w
  obtain ⟨R,pr⟩ := project hb.1 S.subtype
  refine ⟨R,splitting hb hd S.subtype_injective ?_ ?_ pr⟩
  · intro v
    exact congrArg Prod.fst (show (B d).prod (B w) v.val = 0 from v.property)
  · intro v
    exact congrArg Prod.snd (show (B d).prod (B w) v.val = 0 from v.property)

end DDM.Probes.Game
