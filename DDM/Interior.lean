module

public import DDM.Alternating
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
/-! Uniform limits on a rectangle. Normalize holomorphic representatives
at the center of a disk, then control their imaginary parts on a smaller disk. -/
open Set Filter Metric Topology DDM.Maximum
noncomputable section
namespace DDM.Interior

def pt (p : ℝ × ℝ) : ℂ := p.1 + p.2 * Complex.I

def val (F : ℂ → ℂ) (p : ℝ × ℝ) : ℝ := (F (pt p)).re

theorem pt_continuous : Continuous pt := by unfold pt; fun_prop

theorem complete_on {X Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {F : ℕ → X → Y} {s : Set X} (h : UniformCauchySeqOn F atTop s) :
    ∃ f, TendstoUniformlyOn F f atTop s := by
  refine ⟨fun x => limUnder atTop (fun n => F n x), h.tendstoUniformlyOn_of_tendsto ?_⟩
  intro x hx
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchySeq hx))

theorem along {F : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ F s) {g : ℝ → ℝ} (t : ℝ) (b c : ℂ)
    (ht : b + t*c ∈ s) (hg : ∀ᶠ v : ℝ in 𝓝 t, g v = (F (b+v*c)).re) :
    Curves g t ((deriv (deriv F) (b+t*c) * c * c).re) := by
  let L (z : ℂ) := b + z*c
  have dL (z : ℂ) : HasDerivAt L c z := by
    simpa [L] using (((hasDerivAt_id' z).mul_const c).const_add b)
  refine ⟨fun v => ((deriv F (L v)) * c).re, ?_, ?_⟩
  · have hh : ∀ᶠ v : ℝ in 𝓝 t, L v ∈ s :=
      (show Continuous (fun v : ℝ => L v) by unfold L; fun_prop).continuousAt.eventually
        (hs.eventually_mem ht)
    filter_upwards [hh, eventually_eventually_nhds.mpr hg] with v hv he
    have hd := (hf.differentiableAt (hs.mem_nhds hv)).hasDerivAt.comp (v : ℂ) (dL v)
    exact hd.real_of_complex.congr_of_eventuallyEq he
  · have hd := ((hf.deriv hs).differentiableAt (hs.mem_nhds ht)).hasDerivAt.comp
      (t : ℂ) (dL t)
    simpa only [Function.comp_apply, L, mul_assoc, mul_left_comm, mul_comm] using
      (hd.mul_const c).real_of_complex

theorem chart {u : ℝ × ℝ → ℝ} {x y : ℝ} {s : Set ℂ} {F : ℂ → ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ F s) (hz : pt (x,y) ∈ s)
    (he : ∀ᶠ p in 𝓝 (x,y), u p = val F p) :
    ∃ a : ℝ, Curves (fun t => u (t,y)) x a ∧ Curves (fun t => u (x,t)) y (-a) := by
  refine ⟨(deriv (deriv F) (pt (x,y))).re, ?_, ?_⟩
  · have e := (show Continuous (fun t : ℝ => (t,y)) by fun_prop).continuousAt
        (x := x) |>.eventually he
    have h := along hs hf (g := fun t => u (t,y)) x (y*Complex.I) 1
      (by simpa [pt,add_comm] using hz) (by simpa [val,pt,add_comm] using e)
    simpa [pt,add_comm] using h
  · have e := (show Continuous (fun t : ℝ => (x,t)) by fun_prop).continuousAt
        (x := y) |>.eventually he
    have h := along hs hf (g := fun t => u (x,t)) y x Complex.I hz e
    simpa only [pt,mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.neg_re] using h

theorem entire {F : ℂ → ℂ} (hf : Differentiable ℂ F) (l r H : ℝ) :
    Harmonic l r H (val F) := by
  refine ⟨(Complex.continuous_re.comp (hf.continuous.comp pt_continuous)).continuousOn, ?_⟩
  intro x _ y _
  exact chart isOpen_univ hf.differentiableOn (mem_univ _) (Eventually.of_forall fun _ => rfl)

def offset (F : ℂ → ℂ) (z w : ℂ) := F (z+w) - F z

theorem inner_control {R ε : ℝ} (hr : 0 < R) (he : 0 < ε)
    {F G : ℂ → ℂ} (hf : Differentiable ℂ F) (hg : Differentiable ℂ G) (z : ℂ)
    (h : ∀ w ∈ ball (0 : ℂ) R, |(F (z+w)).re - (G (z+w)).re| < ε / 4)
    (w : ℂ) (hw : w ∈ ball (0 : ℂ) (R/2)) : dist (offset F z w) (offset G z w) < ε := by
  let D (v : ℂ) := offset F z v - offset G z v
  have hd : Differentiable ℂ D := by unfold D offset; fun_prop
  have h0 := (abs_lt.mp (h 0 (mem_ball_self hr))).1
  rw [add_zero] at h0
  have hu : MapsTo D (ball 0 R) {z | z.re ≤ ε/2} := by
    intro v hv
    change (D v).re ≤ ε/2
    simp only [D,offset,Complex.sub_re]
    linarith only [h0,(abs_lt.mp (h v hv)).2]
  have hh := mem_ball_zero_iff.mp hw
  have hrw : ‖w‖ < R := by linarith
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Complex.borelCaratheodory_zero (half_pos he) hd.differentiableOn
    hu hr (mem_ball_zero_iff.mpr hrw) (by simp [D,offset]))
  rw [div_lt_iff₀ (sub_pos.mpr hrw)]
  nlinarith [mul_pos he (show 0 < R - 2 * ‖w‖ by linarith)]

theorem recover {F : ℕ → ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (F n))
    {s : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (h : TendstoUniformlyOn (fun n => val (F n)) u atTop s)
    {p : ℝ × ℝ} (hp : s ∈ 𝓝 p) :
    ∃ (G : ℂ → ℂ) (D : Set ℂ), IsOpen D ∧ DifferentiableOn ℂ G D ∧ pt p ∈ D ∧
      ∀ᶠ q in 𝓝 p, u q = val G q := by
  let z := pt p
  let coord (w : ℂ) := ((z+w).re, (z+w).im)
  have cp : coord 0 = p := by simp [coord,z,pt]
  have cz (v : ℂ) : pt (coord v) = z+v := Complex.re_add_im (z+v)
  have hc : Continuous coord := by unfold coord; fun_prop
  obtain ⟨R,hr,inc⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (x := 0) (show s ∈ 𝓝 (coord 0) by rw [cp]; exact hp))
  have hca : UniformCauchySeqOn (fun n => offset (F n) z) atTop (ball 0 (R/2)) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn
      (ε/4) (by positivity)
    refine ⟨N, fun m hm n hn => inner_control hr he (hf m) (hf n) z ?_⟩
    intro v hv
    have hmn := hN m hm n hn (coord v) (inc hv)
    simpa only [val,cz,Real.dist_eq] using hmn
  obtain ⟨A,ha⟩ := complete_on hca
  have hol := ha.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (show Differentiable ℂ (offset (F n) z) by
      unfold offset; fun_prop).differentiableOn) isOpen_ball
  let D := {w : ℂ | w-z ∈ ball 0 (R/2)}
  have cd : Continuous (fun w : ℂ => w-z) := by fun_prop
  have op : IsOpen D := isOpen_ball.preimage cd
  have mem : pt p ∈ D := by
    change z-z ∈ ball (0 : ℂ) (R/2)
    rw [sub_self]
    exact mem_ball_self (half_pos hr)
  refine ⟨fun w => A (w-z) + (u p : ℂ), D, op,
    (hol.comp (show DifferentiableOn ℂ (fun w => w-z) D by fun_prop)
      (fun _ hv => hv)).add_const _, mem, ?_⟩
  filter_upwards [hp,pt_continuous.continuousAt.eventually (op.eventually_mem mem)] with q hq hq'
  have tr := (Complex.continuous_re.tendsto _).comp (ha.tendsto_at hq')
  have ts := (h.tendsto_at hq).sub (h.tendsto_at (mem_of_mem_nhds hp))
  have heq : (A (pt q-z)).re = u q - u p := by
    apply tendsto_nhds_unique tr
    simpa only [Function.comp_def,offset,Complex.sub_re,add_sub_cancel,val,z] using ts
  simp only [val,Complex.add_re,Complex.ofReal_re,heq,sub_add_cancel]

theorem limit {l r H : ℝ} {F : ℕ → ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (F n))
    {u : ℝ × ℝ → ℝ} (h : TendstoUniformlyOn (fun n => val (F n)) u atTop (box l r H)) :
    Harmonic l r H u := by
  refine ⟨h.continuousOn (Eventually.frequently (Eventually.of_forall
    fun n => (entire (hf n) l r H).1)), ?_⟩
  intro x hx y hy
  have hp : box l r H ∈ 𝓝 (x,y) :=
    prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Icc_mem_nhds hy.1 hy.2)
  obtain ⟨G,D,op,hg,hm,he⟩ := recover hf h hp
  exact chart op hg hm he

end DDM.Interior
