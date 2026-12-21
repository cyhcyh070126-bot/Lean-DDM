module
public import ReactionForms

@[expose] public section
/-! Exact worst error of a scalar work prediction over a Loewner interval. -/
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A D : Form V}

def center (L U : Form V) (x g : V) : ℝ := (L x g + U x g) / 2
def radius (D : Form V) (x g : V) : ℝ := Real.sqrt (D x x * D g g) / 2

theorem radius_nonneg (D : Form V) (x g : V) : 0 ≤ radius D x g :=
  div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem radius_mono {E : Form V} (hd : Pos D) (he : Pos (E-D)) (x g : V) :
    radius D x g ≤ radius E x g := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (he.bounds x) (he.bounds g) (hd.2 g) ((hd.2 x).trans (he.bounds x))

theorem paired_cauchy {p q s t u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : u^2 ≤ p*s) (hv : v^2 ≤ q*t) :
    (u-v)^2 ≤ (p+q)*(s+t) := by
  have hprod := mul_le_mul hu hv (sq_nonneg v) (mul_nonneg hp hs)
  have cross : -(2*u*v) ≤ p*t+q*s := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hp ht) (mul_nonneg hq hs))
    linarith only [hprod, sq_nonneg (p*t-q*s)]
  linarith only [hu,hv,cross]

theorem Fits.work (h : Fits L U A) (x g : V) :
    |A x g - center L U x g| ≤ radius (U-L) x g := by
  have k := paired_cauchy (h.1.2 x) (h.2.2 x) (h.1.2 g) (h.2.2 g)
    (h.1.cauchy x g) (h.2.cauchy x g)
  have m := le_of_sq_le_sq (a := |(A-L) x g - (U-A) x g|)
    (b := Real.sqrt ((U-L) x x * (U-L) g g)) (by
      rw [sq_abs,Real.sq_sqrt (mul_nonneg (h.gap.2 x) (h.gap.2 g))]
      simp only [LinearMap.sub_apply] at k ⊢
      linarith only [k]) (Real.sqrt_nonneg _)
  rw [abs_le] at m ⊢
  simp only [LinearMap.sub_apply] at m
  unfold center radius
  simp only [LinearMap.sub_apply]
  constructor <;> linarith only [m.1,m.2]

/-- A scaled sum gives a sharp direction without dividing by either seminorm. -/
def extremal (D : Form V) (x g : V) : V :=
  Real.sqrt (D g g) • x + Real.sqrt (D x x) • g

theorem spike_scalar {a b c : ℝ} (h : c^2 ≤ a^2*b^2) :
    (a*(c+a*b)) * (b*(c+a*b)) / (2*a*b*(c+a*b)) = (c+a*b)/2 := by
  by_cases hz : c+a*b = 0
  · rw [hz]
    simp
  have hn : a*b ≠ 0 := by
    intro e
    have hc : c = 0 := by
      rw [← mul_pow,e] at h
      nlinarith
    exact hz (by rw [hc,e,zero_add])
  rw [show 2*a*b*(c+a*b) = 2*(a*b)*(c+a*b) by ring]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hn) hz)]
  ring

theorem Pos.spike_mixed (hd : Pos D) (x g : V) :
    let t := extremal D x g
    spike t (D t) x g = (D x g + Real.sqrt (D x x * D g g)) / 2 := by
  let a := Real.sqrt (D x x)
  let b := Real.sqrt (D g g)
  have ha : a^2 = D x x := Real.sq_sqrt (hd.2 x)
  have hb : b^2 = D g g := Real.sq_sqrt (hd.2 g)
  have hx : D (b • x + a • g) x = a*(D x g+a*b) := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hd.1.eq g x]
    rw [← ha]
    ring
  have hg : D (b • x + a • g) g = b*(D x g+a*b) := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [← hb]
    ring
  have ht : D (b • x + a • g) (b • x + a • g) = 2*a*b*(D x g+a*b) := by
    rw [hd.expand,← ha,← hb]
    ring
  change spike (b • x + a • g) (D (b • x + a • g)) x g = _
  rw [spike_apply, hx,hg,ht,Real.sqrt_mul (hd.2 x)]
  exact spike_scalar (a:=a) (b:=b) (by rw [ha,hb]; exact hd.cauchy x g)

theorem work_extremes (h : Pos (U-L)) (x g : V) :
    (∃ A, Fits L U A ∧ A x g = center L U x g + radius (U-L) x g) ∧
    (∃ B, Fits L U B ∧ B x g = center L U x g - radius (U-L) x g) := by
  let t := extremal (U-L) x g
  let R := spike t ((U-L) t)
  have hr : Pos R := spike_pos (h.2 t)
  have hr' : Pos ((U-L)-R) := h.short_pos t
  have he : R x g = ((U-L) x g + Real.sqrt ((U-L) x x * (U-L) g g))/2 :=
    h.spike_mixed x g
  constructor
  · refine ⟨L+R, ⟨?_,?_⟩, ?_⟩
    · convert hr using 1; abel
    · convert hr' using 1; abel
    simp only [center,radius,LinearMap.add_apply,he,LinearMap.sub_apply]
    ring
  · refine ⟨U-R, ⟨?_,?_⟩, ?_⟩
    · convert hr' using 1; abel
    · convert hr using 1; abel
    simp only [center,radius,he,LinearMap.sub_apply]
    ring

/-- Sharp even when the scalar forecast came from an arbitrary nonlinear procedure. -/
theorem guarantee_iff (h : Pos (U-L)) (x g : V) (p ε : ℝ) :
    (∀ A, Fits L U A → |A x g - p| ≤ ε) ↔
      |center L U x g - p| + radius (U-L) x g ≤ ε := by
  constructor
  · intro all
    obtain ⟨⟨A,ha,ea⟩,⟨B,hb,eb⟩⟩ := work_extremes h x g
    have a := (abs_le.mp (all A ha)).2
    have b := (abs_le.mp (all B hb)).1
    rw [ea] at a
    rw [eb] at b
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [a,b]
  intro hp A ha
  calc
    _ ≤ |A x g - center L U x g| + |center L U x g - p| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [ha.work x g,hp]

end DDM.Probes
