module
public import EnergyMinimax

@[expose] public section
noncomputable section
namespace DDM.Probes.Pair

abbrev Space := ℝ × ℝ

def row (a b : ℝ) : Load Space where
  toFun w := a*w.1+b*w.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' t x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    ring

def mat (a b c : ℝ) : Form Space where
  toFun x := row (a*x.1+b*x.2) (b*x.1+c*x.2)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    simp [row]
    ring
  map_smul' t x := by
    apply LinearMap.ext
    intro v
    simp [row]
    ring

theorem mat_apply (a b c : ℝ) (x y : Space) :
    mat a b c x y = (a*x.1+b*x.2)*y.1+(b*x.1+c*x.2)*y.2 := rfl

def L := mat 1 0 1
def U := mat 3 0 9
def A := mat 2 (-2) 5
def f := row 1 0
def a : Space := (1,0)
def b : Space := (1/3,0)
def c : Space := (1/2,0)
def y : Space := (5/6,1/3)
def h : Space := (0,1)

theorem symmetric (i j k : ℝ) : (mat i j k).IsSymm := by
  constructor
  intro x w
  rw [mat_apply,mat_apply]
  ring

theorem positive : Pos L := by
  refine ⟨symmetric _ _ _,fun x => ?_⟩
  rw [L,mat_apply]
  nlinarith only [sq_nonneg x.1,sq_nonneg x.2]

theorem completion : Fits L U A := by
  have symm (i j k p q r : ℝ) : (mat i j k - mat p q r).IsSymm := by
    constructor
    intro x w
    simp only [LinearMap.sub_apply,(symmetric i j k).eq x w,(symmetric p q r).eq x w]
  refine ⟨⟨symm _ _ _ _ _ _,fun x => ?_⟩,⟨symm _ _ _ _ _ _,fun x => ?_⟩⟩
  · simp only [L,A,LinearMap.sub_apply,mat_apply]
    linarith only [sq_nonneg (x.1-2*x.2)]
  simp only [U,A,LinearMap.sub_apply,mat_apply]
  linarith only [sq_nonneg (x.1+2*x.2)]

theorem solutions : L a = f ∧ U b = f ∧ A y = f := by
  refine ⟨?_,?_,?_⟩ <;> apply LinearMap.ext <;> intro v <;>
    simp [L,U,A,a,b,y,mat_apply,f,row]
  ring

theorem optimal : Sharp (Fits L U) L f c (1/3) := by
  have hk : Pos (slack (1/2) L U) := by
    constructor
    · constructor
      intro x z
      simp only [slack,LinearMap.sub_apply,LinearMap.smul_apply,L,U,
        (symmetric 1 0 1).eq x z,(symmetric 3 0 9).eq x z]
    intro x
    simp only [slack,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,L,U,mat_apply]
    linarith only [sq_nonneg x.1]
  have hh : slack (1/2) L U h h = 0 := by
    norm_num [slack,L,U,h,mat_apply]
  have hm : 0 < (U-L) h h := by norm_num [U,L,h,mat_apply]
  have e := minimax_energy positive completion.gap solutions.1 solutions.2.1
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hk hh hm
  rw [show blend (1/2) a b = c by ext <;> norm_num [blend,a,b,c],
    show 1/2*f (a-b) = 1/3 by norm_num [a,b,f,row]] at e
  exact e

/-- Both endpoints pass a squared tolerance of 1/4. The coupled witness fails it. -/
theorem endpoint_trap :
    loss L c a = 1/4 ∧ loss U c b = 1/12 ∧ loss A c y = 1/3 ∧
    ¬ (∀ M u, Fits L U M → M u = f → loss M c u ≤ 1/4) := by
  have hit : loss A c y = 1/3 := by norm_num [loss,A,mat_apply,c,y]
  refine ⟨by norm_num [loss,L,mat_apply,c,a],by norm_num [loss,U,mat_apply,c,b],hit,?_⟩
  intro ok
  linarith only [ok A y completion solutions.2.2,hit]

/-- The unloaded direction recovers the whole operator in one query. -/
theorem one_column : condition L U [(h,A h)] = some (A,A) := by
  have hp : lower L h (A h) = A := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simp only [lower,LinearMap.add_apply,spike_apply,LinearMap.sub_apply,L,A,h,mat_apply]
    ring
  have hq : upper U h (A h) = A := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simp only [upper,LinearMap.sub_apply,spike_apply,U,A,h,mat_apply]
    ring
  have hz : Pos (A-A) := by rw [show A-A = 0 by abel]; exact pos_zero
  rw [condition,ite_eq_left (completion.legal h),hp,hq,condition,ite_eq_left hz]

end DDM.Probes.Pair
