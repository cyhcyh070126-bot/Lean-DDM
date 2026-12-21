module
public import InverseForms
public import WorkRadius
public import TrialBound

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U G H : Form V} {a b c : V} {f : Load V} {q : ℝ}
variable {P Q R S : Form (Load V)}

def rate (q : ℝ) := (q-1)/(q+1)


theorem rate_scalar {s g h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h) (hg : h ≤ g)
    (hs : 0 ≤ s) (hk : (g+q*h)^2 ≤ s*(q^2*h-g)) :
    g-h ≤ rate q ^ 2 * (s+(g-h)) := by
  have hq0 : 0 < q := by linarith only [hq]
  rcases hg.eq_or_lt with he | he
  · rw [he,sub_self,add_zero]
    positivity
  have gd : 0 < g-h := sub_pos.mpr he
  have pw : 0 < (g+q*h)^2 := pow_pos (add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt hh he) (mul_nonneg hq0.le hh)) _
  have ident : (q-1)^2*(g+q*h)^2-4*q*(q^2*h-g)*(g-h) =
      (q+1)^2*(g-q*h)^2 := by ring
  have h1 := mul_le_mul_of_nonneg_right hk (show 0 ≤ 4*q*(g-h) by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (show 0 ≤ (q-1)^2*(g+q*h)^2-4*q*(q^2*h-g)*(g-h) by rw [ident]; positivity)) hs
  have h3 : 4*q*(g-h) ≤ (q-1)^2*s := by
    apply (mul_le_mul_iff_left₀ pw).mp
    linarith only [h1,h2]
  rw [rate,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h3]

theorem weighted_cauchy {A B : Form V} (ha : Pos A) (hb : Pos B) (x y : V) (q : ℝ) :
    (A x y - q*B x y)^2 ≤ (A x x+B x x)*(A y y+q^2*B y y) := by
  have e := paired_cauchy (ha.2 x) (hb.2 x) (ha.2 y) (hb.2 (q • y))
    (ha.cauchy x y) (hb.cauchy x (q • y))
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at e
  linarith only [e]

theorem inverse_cap [FiniteDimensional ℝ V] (hl : PD L) (hu : PD U)
    (el : Reciprocal L P) (eu : Reciprocal U Q)
    (hq : 1 ≤ q) (cap : ∀ v, U v v ≤ q^2*L v v) (r : Load V) :
    P r r ≤ q^2 * Q r r := by
  obtain ⟨x,hx⟩ := hl.solve r
  obtain ⟨y,hy⟩ := hu.solve r
  have p : P r r = r x := by rw [← hx,el]
  have u : Q r r = r y := by rw [← hy,eu]
  have e := hu.1.2 (x-q^2 • y)
  rw [hu.1.shift,hy] at e
  have b := cap x
  rw [hx] at b
  rw [p,u]
  apply (mul_le_mul_iff_right₀ (show 0 < q^2 from pow_pos (by linarith only [hq]) _)).mp
  linarith only [b,e]

theorem residual_shift (hr : PD R) (er : Reciprocal G R) (f : Load V) (c : V) :
    R (f-G c) (f-G c) = R f f - 2*f c + G c c := by
  simp only [map_sub,LinearMap.sub_apply,hr.1.1.eq f (G c),er c f,er c (G c)]
  ring

theorem rate_center (hq : 1 ≤ q) (a b : V) (r : Load V) :
    (1+q)*r (blend (rate q) a b) = r a + q*r b := by
  simp only [blend,rate,map_add,map_smul,smul_eq_mul]
  have h : 0 < q+1 := by linarith only [hq]
  field_simp
  ring

theorem center_residual (el : Reciprocal L P) (eu : Reciprocal U Q)
    (er : Reciprocal G R) (es : Reciprocal H S) (ha : L a = f) (hb : U b = f)
    (hq : 1 ≤ q) (hc : c = blend (rate q) a b) (same : G c = H c)
    {r : Load V} (he : r = f-G c) :
    (P-R) f r - q*(S-Q) f r = -(R r r + q*S r r) := by
  have l : P f r = r a := by rw [← ha,el]
  have u : Q f r = r b := by rw [← hb,eu]
  have m : R r r = R f r - r c := by
    conv_lhs => arg 1; rw [he]
    rw [map_sub,LinearMap.sub_apply,er]
  have n : S r r = S f r - r c := by
    conv_lhs => arg 1; rw [he,same]
    rw [map_sub,LinearMap.sub_apply,es]
  have k := rate_center hq a b r
  rw [← hc] at k
  simp only [LinearMap.sub_apply,l,u,m,n]
  linarith only [k]

end DDM.Probes
