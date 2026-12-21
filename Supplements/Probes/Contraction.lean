module
public import Rate

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U G H : Form V} {a b c : V} {f : Load V} {q : ℝ}
variable {P Q R S : Form (Load V)}


theorem center_step_dual (hr : PD R) (hs : PD S)
    (hp : Pos (P-R)) (hm : Pos (R-S)) (hn : Pos (S-Q))
    (el : Reciprocal L P) (eu : Reciprocal U Q)
    (er : Reciprocal G R) (es : Reciprocal H S) (ha : L a = f) (hb : U b = f)
    (hq : 1 ≤ q) (cap : ∀ r, P r r ≤ q^2 * Q r r)
    (hc : c = blend (rate q) a b) (same : G c = H c) :
    R f f - S f f ≤ rate q ^ 2 * (P f f - Q f f) := by
  let r := f-G c
  have width : R r r - S r r = R f f - S f f := by
    have m : R r r = R f f - 2*f c + G c c := residual_shift hr er f c
    have n : S r r = S f f - 2*f c + H c c := by
      unfold r
      rw [same,residual_shift hs es]
    rw [same] at m
    linarith only [m,n]
  let s := (P-R) f f + (S-Q) f f
  have s_nonneg : 0 ≤ s := add_nonneg (hp.2 _) (hn.2 _)
  have u := center_residual el eu er es ha hb hq hc same (r := r) rfl
  have w := weighted_cauchy hp hn f r q
  rw [u,neg_sq] at w
  have h : (P-R) r r + q^2*(S-Q) r r ≤ q^2*S r r - R r r := by
    simp only [LinearMap.sub_apply]
    linarith only [cap r]
  have e := rate_scalar hq (hs.1.2 r) (hm.bounds r) s_nonneg
    (w.trans (mul_le_mul_of_nonneg_left h s_nonneg))
  have sum : s + (R r r - S r r) = P f f - Q f f := by
    rw [width]
    simp only [s,LinearMap.sub_apply]
    ring
  rwa [sum,width] at e

variable [FiniteDimensional ℝ V]

/-- A single exact reaction at the old center contracts the width for any
compatible nested pair. The endpoints may have no common eigenbasis. -/
theorem center_step (hl : PD L) (h1 : Pos (G-L)) (hm : Pos (H-G)) (h2 : Pos (U-H))
    (ha : L a = f) (hb : U b = f) {u v : V} (hu : G u = f) (hv : H v = f)
    (hq : 1 ≤ q) (cap : ∀ w, U w w ≤ q^2*L w w)
    (same : G (blend (rate q) a b) = H (blend (rate q) a b)) :
    f (u-v) ≤ rate q ^ 2 * f (a-b) := by
  have pg := hl.increase h1
  have ph := pg.increase hm
  have pu := ph.increase h2
  obtain ⟨P,hp,el⟩ := hl.inverse
  obtain ⟨Q,hq',eu⟩ := pu.inverse
  obtain ⟨R,hr,er⟩ := pg.inverse
  obtain ⟨S,hs,es⟩ := ph.inverse
  have w := center_step_dual hr hs ((inverse_order hl pg hp hr el er).mp h1)
    ((inverse_order pg ph hr hs er es).mp hm) ((inverse_order ph pu hs hq' es eu).mp h2)
    el eu er es ha hb hq (inverse_cap hl pu el eu hq cap) rfl same
  have p := el a f
  have z := eu b f
  have r := er u f
  have s := es v f
  rw [ha] at p
  rw [hb] at z
  rw [hu] at r
  rw [hv] at s
  rwa [p,z,r,s,← map_sub,← map_sub] at w

theorem after_center (hl : PD L) (ha : L a = f) (hb : U b = f)
    (hq : 1 ≤ q) (cap : ∀ w, U w w ≤ q^2*L w w)
    (hc : c = blend (rate q) a b) {y : Load V} (legal : Legal L U c y) :
    ∃ u v, lower L c y u = f ∧ upper U c y v = f ∧
      0 ≤ f (u-v) ∧ f (u-v) ≤ rate q ^ 2 * f (a-b) := by
  have h1 := ((posterior legal).mp (endpoints legal.2.2 (.inl rfl))).1.1
  have h2 := ((posterior legal).mp (endpoints legal.2.2 (.inr rfl))).1.2
  have pg := hl.increase h1
  obtain ⟨u,hu⟩ := pg.solve f
  obtain ⟨v,hv⟩ := (pg.increase legal.2.2).solve f
  refine ⟨u,v,hu,hv,?_,center_step hl h1 legal.2.2 h2 ha hb hu hv hq cap ?_⟩
  · rw [← (compliance pg.1 legal.2.2 hu hv).1]
    exact compliance_nonneg pg.1 legal.2.2 hu hv
  rw [← hc,legal.columns.1,legal.columns.2]

end DDM.Probes
