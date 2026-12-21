module
public import GameSpace
public import GameStep

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {B : Form V} {d w : V} {q l u m h : ℝ}

variable {J : W →ₗ[ℝ] V} {R : V →ₗ[ℝ] W} {e : W} {A : Form W}

/-- Known part of the response. The remaining term is Rᵀ A R. -/
def known (B : Form V) (d : V) (J : W →ₗ[ℝ] V) (R : V →ₗ[ℝ] W)
    (e : W) (m h : ℝ) : Form V :=
  rest B d J R + m • sqForm (B d + h • ((pull J B e).comp R))

theorem known_value (x : V) :
    (known B d J R e m h + pull R A) x x =
      rest B d J R x x + m*(B d x+h*pull J B e (R x))^2 + A (R x) (R x) := by
  simp only [known,LinearMap.add_apply,LinearMap.smul_apply,sqForm_apply,
    LinearMap.comp_apply,smul_eq_mul,pull_eval,sq]

theorem balance (J : W →ₗ[ℝ] V) (R : V →ₗ[ℝ] W) (x : V) (k z : ℝ) :
    slice B d k z x x =
      k*rest B d J R x x + z*(B d x)^2 + k*pull J B (R x) (R x) := by
  rw [slice_apply]
  simp only [rest,LinearMap.sub_apply,sqForm_apply,pull_eval]
  ring

theorem Split.extend (s : Split B d w J R) (hb : PD B)
    (hq : 1 < q) (step : Step q l u m h)
    (fit : Fits (slice (pull J B) e 1 (lo q)) (slice (pull J B) e (q^2) (hi q)) A) :
    Fits (slice B d 1 l) (slice B d (q^2) u) (known B d J R e m h + pull R A) := by
  have sa := (slice_symm s.definite e 1 (lo q)).add fit.1.1
  have sym : A.IsSymm := by convert sa using 1; abel
  have sym' : (pull R A).IsSymm := ⟨fun x y => sym.eq (R x) (R y)⟩
  have symK : (known B d J R e m h).IsSymm :=
    s.pos.1.add (scale_symm (sqForm_symm _) m)
  refine ⟨⟨(symK.add sym').sub (slice_symm hb d 1 l),?_⟩,
    ⟨(slice_symm hb d _ _).sub (symK.add sym'),?_⟩⟩
  · intro x
    apply sub_nonneg.mpr
    rw [known_value,balance J R]
    have hl := fit.1.bounds (R x)
    rw [slice_apply] at hl
    linarith only [hl,(step.squares (B d x) (pull J B e (R x))).1]
  · intro x
    apply sub_nonneg.mpr
    rw [known_value,balance J R]
    have hu := fit.2.bounds (R x)
    rw [slice_apply] at hu
    have hc := mul_nonneg (show 0 ≤ q^2-1 by nlinarith) (s.pos.2 x)
    linarith only [hu,hc,(step.squares (B d x) (pull J B e (R x))).2]

def solution (d : V) (J : W →ₗ[ℝ] V) (j : Load W) (m h : ℝ) (y : W) : V :=
  (m⁻¹ + h^2*j y) • d - h • J y

theorem Split.value (s : Split B d w J R) (j : Load W) (m h : ℝ) (y : W) :
    B d (solution d J j m h y) = m⁻¹+h^2*j y := by
  simp only [solution,map_sub,map_smul,smul_eq_mul,s.unit,s.orth,mul_one,mul_zero,sub_zero]

theorem Split.lift (s : Split B d w J R) (hm : 0 < m) (h : ℝ)
    {y : W} (hy : A y = pull J B e) :
    (known B d J R e m h + pull R A) (solution d J (pull J B e) m h y) = B d := by
  let x := solution d J (pull J B e) m h y
  have hh : rest B d J R x = 0 := by
    simp only [x,solution,map_sub,map_smul,s.kill,s.vanish,smul_zero,sub_zero]
  have hx : R x = -(h • y) := by
    simp only [x,solution,map_sub,map_smul,s.load,s.back,smul_zero,zero_sub]
  have v : B d x = m⁻¹+h^2*pull J B e y := s.value _ _ _ _
  ext z
  change rest B d J R x z +
    m*((B d x + h*pull J B e (R x))*(B d z + h*pull J B e (R z))) +
    A (R x) (R z) = B d z
  rw [hh,LinearMap.zero_apply,hx,v,map_neg A,map_smul A,hy]
  simp only [map_neg,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  ring

end DDM.Probes.Game
