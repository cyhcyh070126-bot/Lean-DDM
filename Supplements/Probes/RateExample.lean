module
public import CenterRun
public import CoupledExample

@[expose] public section
noncomputable section
namespace DDM.Probes.Pair
variable {q z : ℝ}

def top (q : ℝ) := mat (q^2) 0 (q^2)
def lo (q z : ℝ) := mat q ((q-1)*z) (1+q*(q-1)/2)
def hi (q z : ℝ) := mat q ((q-1)*z) (q^2-(q-1)/2)
def initial (q : ℝ) : Space := (q⁻¹,0)
def last (q : ℝ) : Space := ((q^2)⁻¹,0)
def column (q z : ℝ) := row 1 ((q-1)*z/q)
def u (q z : ℝ) : Space := ((2+q*(q-1))/(q*(q+1)),-2*(q-1)*z/(q*(q+1)))
def v (q z : ℝ) : Space := ((2*q^2-(q-1))/(q^2*(q+1)),-2*(q-1)*z/(q^2*(q+1)))

theorem initial_bounds (hq : 1 < q) : PD L ∧ Pos (top q-L) ∧
    (∀ x, top q x x = q^2*L x x) ∧ top q (last q) = f ∧
    initial q = blend (rate q) a (last q) := by
  have h : 0 < q := by linarith
  have eq (x : Space) : top q x x = q^2*L x x := by simp only [top,L,mat_apply]; ring
  refine ⟨⟨positive,?_⟩,⟨?_,?_⟩,eq,?_,?_⟩
  · intro x hx
    by_contra! hn
    simp only [L,mat_apply] at hn
    apply hx
    ext <;> simp <;> nlinarith only [hn,sq_nonneg x.1,sq_nonneg x.2]
  · constructor
    intro x w
    simp only [LinearMap.sub_apply,top,L,(symmetric (q^2) 0 (q^2)).eq x w,
      (symmetric 1 0 1).eq x w]
  · intro x
    change 0 ≤ top q x x - L x x
    rw [eq,← sub_one_mul]
    exact mul_nonneg (by nlinarith) (positive.2 x)
  · apply LinearMap.ext
    intro w
    simp [top,last,f,mat_apply,row,h.ne']
  ext <;> simp [initial,blend,rate,a,last]
  field_simp
  ring

theorem nested (hq : 1 < q) (hz : z^2 = q/2) :
    Fits L (top q) (lo q z) ∧ Pos (hi q z-lo q z) := by
  have h : 0 < q := by linarith
  have symm (i j k p r s : ℝ) : (mat i j k - mat p r s).IsSymm := by
    constructor
    intro x w
    simp only [LinearMap.sub_apply,(symmetric i j k).eq x w,(symmetric p r s).eq x w]
  have g : Pos (hi q z-lo q z) := by
    refine ⟨symm _ _ _ _ _ _,fun x => ?_⟩
    simp only [LinearMap.sub_apply,hi,lo,mat_apply]
    linarith only [mul_nonneg (show 0 ≤ q^2-1 by nlinarith) (sq_nonneg x.2)]
  have e : Pos (top q-hi q z) := by
    refine ⟨symm _ _ _ _ _ _,fun x => ?_⟩
    simp only [LinearMap.sub_apply,hi,top,mat_apply]
    have eq := congrArg (fun r : ℝ => (q-1)*r*x.1^2) hz
    linarith only [eq,mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg (2*z*x.1-x.2))]
  refine ⟨⟨⟨symm _ _ _ _ _ _,fun x => ?_⟩,?_⟩,g⟩
  · simp only [LinearMap.sub_apply,lo,L,mat_apply]
    have eq := congrArg (fun r : ℝ => (q-1)*r*x.2^2) hz
    linarith only [eq,mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg (x.1+z*x.2))]
  convert e.sum g using 1
  abel

theorem actual (hq : 1 < q) (z : ℝ) : lo q z (initial q) = column q z := by
  have h : 0 < q := by linarith
  apply LinearMap.ext
  intro w
  simp [column,initial,mat_apply,lo,row]
  field_simp

theorem cuts (hq : 1 < q) (hz : z^2 = q/2) :
    lower L (initial q) (column q z) = lo q z ∧
    upper (top q) (initial q) (column q z) = hi q z := by
  have h : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have hp : (column q z - L (initial q)) (initial q) = (q-1)/q^2 := by
    simp [initial,L,column,mat_apply,row]
    field_simp
  have hr : (top q (initial q) - column q z) (initial q) = (q-1)/q := by
    simp [initial,top,column,mat_apply,row]
    field_simp
  constructor
  · apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro w
    rw [lower,LinearMap.add_apply,LinearMap.add_apply,spike_apply,hp]
    simp [L,lo,mat_apply,column,initial,row]
    field_simp
    ring_nf
    simp only [hz]
    ring
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro w
  rw [upper,LinearMap.sub_apply,LinearMap.sub_apply,spike_apply,hr]
  simp [top,hi,mat_apply,column,initial,row]
  field_simp
  ring_nf
  simp only [hz]
  ring

theorem saturate (hq : 1 < q) (hz : z^2 = q/2) :
    lo q z (u q z) = f ∧ hi q z (v q z) = f ∧ 0 < f (a-last q) ∧
    f (u q z-v q z) = rate q ^ 2 * f (a-last q) := by
  have h : 0 < q := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · apply LinearMap.ext
    intro w
    simp [f,u,lo,mat_apply,row]
    field_simp
    ring_nf
    simp only [hz]
    ring
  · apply LinearMap.ext
    intro w
    simp [f,v,hi,mat_apply,row]
    field_simp
    ring_nf
    simp only [hz]
    ring
  · simp [f,a,last,row]
    field_simp
    nlinarith
  simp [f,u,v,a,last,row,rate]
  field_simp
  ring

/-- For each spectral ceiling q² there is an actual one-column posterior
whose width ratio is exactly the proved constant. -/
theorem sharp_rate (hq : 1 < q) :
    let z := Real.sqrt (q/2)
    let w := blend (rate q) a (last q)
    condition L (top q) [(w,lo q z w)] = some (lo q z,hi q z) ∧
      lo q z (u q z) = f ∧ hi q z (v q z) = f ∧ 0 < f (a-last q) ∧
      f (u q z-v q z) = rate q ^ 2 * f (a-last q) := by
  dsimp only
  let z := Real.sqrt (q/2)
  have hz : z^2 = q/2 := Real.sq_sqrt (by linarith)
  obtain ⟨hl,hg⟩ := nested hq hz
  refine ⟨?_,saturate hq hz⟩
  rw [← (initial_bounds hq).2.2.2.2,condition,ite_eq_left (hl.legal _),actual hq,
    (cuts hq hz).1,(cuts hq hz).2,condition,ite_eq_left hg]

end DDM.Probes.Pair
