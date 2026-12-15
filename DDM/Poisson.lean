module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Classical solutions on closed intervals, with ordinary derivatives
of extensions at both ends. Uniqueness means equality on the interval. -/
open Set
noncomputable section
namespace DDM.Poisson

def Solves (f : ℝ → ℝ) (l r : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc l r, DifferentiableAt ℝ u x ∧ HasDerivAt (deriv u) (f x) x

def integral (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

def base (f : ℝ → ℝ) := integral (integral f)

def slopeD (f : ℝ → ℝ) (l r y z : ℝ) := (z - base f r - (y - base f l)) / (r-l)

def solve (f : ℝ → ℝ) (l r y z x : ℝ) :=
  base f x + (y - base f l) + (x-l) * slopeD f l r y z

variable {f u v : ℝ → ℝ} {l r x : ℝ}

theorem primitive (hf : Continuous f) (x : ℝ) : HasDerivAt (integral f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem base_deriv (hf : Continuous f) (x : ℝ) :
    HasDerivAt (base f) (integral f x) x :=
  primitive (continuous_iff_continuousAt.mpr (fun a => (primitive hf a).continuousAt)) x

theorem shifted_deriv (hf : Continuous f) (s c m x : ℝ) :
    HasDerivAt (fun t => base f t + c + (t-s)*m) (integral f x + m) x := by
  have h := ((base_deriv hf x).add_const c).add (((hasDerivAt_id' x).sub_const s).mul_const m)
  rw [one_mul] at h
  exact h

theorem shifted (hf : Continuous f) (l r s c m : ℝ) :
    Solves f l r (fun t => base f t + c + (t-s)*m) := by
  intro x _
  refine ⟨(shifted_deriv hf s c m x).differentiableAt, ?_⟩
  rw [show deriv (fun t => base f t + c + (t-s)*m) = fun t => integral f t + m from
    funext (fun t => (shifted_deriv hf s c m t).deriv)]
  exact (primitive hf x).add_const m

theorem equation (hf : Continuous f) (l r y z : ℝ) : Solves f l r (solve f l r y z) :=
  shifted hf l r _ _ _

theorem at_left (f : ℝ → ℝ) (l r y z : ℝ) : solve f l r y z l = y := by
  unfold solve
  ring

theorem at_right (f : ℝ → ℝ) (h : l < r) (y z : ℝ) : solve f l r y z r = z := by
  rw [solve, slopeD, mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  ring

theorem restrict {a b : ℝ} (hu : Solves f l r u) (ha : l ≤ a) (hb : b ≤ r) :
    Solves f a b u := fun t ht => hu t ⟨ha.trans ht.1, ht.2.trans hb⟩

theorem constant_slope (h : l ≤ r) (m : ℝ)
    (hu : ∀ t ∈ Icc l r, HasDerivAt u m t) : u r - u l = (r-l)*m := by
  rcases h.eq_or_lt with he|hlt
  · simp [he]
  obtain ⟨_, _, e⟩ := exists_hasDerivAt_eq_slope u (fun _ => m) hlt
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => hu t ⟨ht.1.le, ht.2.le⟩)
  rw [e, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]

theorem gradient_gap (hu : Solves f l r u) (hv : Solves f l r v) (hx : x ∈ Icc l r) :
    deriv u x - deriv v x = deriv u l - deriv v l := by
  have h := constant_slope (u := fun t => deriv u t - deriv v t) hx.1 0 (by
    intro t ht
    have hi : t ∈ Icc l r := ⟨ht.1, ht.2.trans hx.2⟩
    have hd := (hu t hi).2.sub (hv t hi).2
    rw [sub_self] at hd
    exact hd)
  exact sub_eq_zero.mp (h.trans (mul_zero _))

theorem affine_gap (hu : Solves f l r u) (hv : Solves f l r v) (hx : x ∈ Icc l r) :
    u x - v x - (u l - v l) = (x-l)*(deriv u l - deriv v l) := by
  apply constant_slope (u := fun t => u t - v t) hx.1
  intro t ht
  have hi : t ∈ Icc l r := ⟨ht.1, ht.2.trans hx.2⟩
  rw [← gradient_gap hu hv hi]
  exact (hu t hi).1.hasDerivAt.sub (hv t hi).1.hasDerivAt

theorem slope_gap (h : l < r) (hu : Solves f l r u) (hv : Solves f l r v)
    (hx : x ∈ Icc l r) :
    deriv u x - deriv v x = (u r - v r - (u l - v l))/(r-l) := by
  rw [gradient_gap hu hv hx, affine_gap hu hv (right_mem_Icc.mpr h.le),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.ne')]

theorem interpolation (h : l < r) (hu : Solves f l r u) (hv : Solves f l r v)
    (hx : x ∈ Icc l r) :
    u x - v x = (r-x)/(r-l)*(u l-v l) + (x-l)/(r-l)*(u r-v r) := by
  have e := affine_gap hu hv hx
  rw [slope_gap h hu hv (left_mem_Icc.mpr h.le)] at e
  rw [← sub_add_cancel (u x - v x) (u l - v l), e]
  have hn := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem unique (h : l < r) (hu : Solves f l r u) (hv : Solves f l r v)
    (hl : u l = v l) (hr : u r = v r) : EqOn u v (Icc l r) := by
  intro x hx
  apply sub_eq_zero.mp
  simpa only [hl, hr, sub_self, mul_zero, add_zero] using interpolation h hu hv hx

theorem dirichlet (hf : Continuous f) (h : l < r) (y z : ℝ) :
    ∃ w, Solves f l r w ∧ w l = y ∧ w r = z ∧
      ∀ v, Solves f l r v → v l = y → v r = z → EqOn v w (Icc l r) := by
  refine ⟨solve f l r y z, equation hf l r y z, at_left f l r y z, at_right f h y z, ?_⟩
  intro v hv a b
  exact unique h hv (equation hf l r y z) (a.trans (at_left f l r y z).symm) (b.trans (at_right f h y z).symm)

end DDM.Poisson
