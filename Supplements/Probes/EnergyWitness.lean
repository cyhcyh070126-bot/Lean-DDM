module
public import EnergyBalance

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A D : Form V} {a b y z : V} {t : ℝ} {f : Load V}

/-- The two roots straddle zero. Pick the side adverse to the trial trace. -/
theorem oriented_root (r s c d : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    ∃ u : ℝ, c + s*u - r*u^2 = 0 ∧ u*d ≤ 0 := by
  let Δ := s^2 + 4*r*c
  have h : s^2 ≤ Δ := le_add_of_nonneg_right (by positivity)
  have he : (Real.sqrt Δ)^2 = Δ := Real.sq_sqrt ((sq_nonneg s).trans h)
  have hv : |s| ≤ Real.sqrt Δ :=
    (Real.sqrt_sq_eq_abs s) ▸ Real.sqrt_le_sqrt h
  have pick : ∃ v : ℝ, v^2 = Δ ∧ (s+v)*d ≤ 0 := by
    rcases le_total 0 d with hd | hd
    · refine ⟨-Real.sqrt Δ, by rwa [neg_sq], mul_nonpos_of_nonpos_of_nonneg ?_ hd⟩
      linarith only [hv, le_abs_self s]
    · refine ⟨Real.sqrt Δ, he, mul_nonpos_of_nonneg_of_nonpos ?_ hd⟩
      linarith only [hv, neg_le_abs s]
  obtain ⟨v,hv',hd⟩ := pick
  refine ⟨(s+v)/(2*r),?_,?_⟩
  · field_simp
    unfold Δ at hv'
    linarith only [hv']
  rw [div_mul_eq_mul_div]
  exact div_nonpos_of_nonpos_of_nonneg hd (by positivity)

theorem oriented_null (hd : Pos D) (hab : 0 ≤ D a b)
    (ht : 0 < t) (ht' : t < 1) {K : Form V} {h : V}
    (hk : K h = 0) (hh : 0 < D h h) (w : V) :
    ∃ z, K z = 0 ∧ D z w ≤ 0 ∧ D (leftVec t a z) (rightVec t b z) = 0 := by
  obtain ⟨s,he,hs⟩ := oriented_root ((1-t)*(1+t)*D h h)
    (2*t*((1+t)*D h b + (t-1)*D h a)) (4*t^2*D a b) (D h w)
    (mul_pos (mul_pos (sub_pos.mpr ht') (by positivity)) hh) (by positivity)
  refine ⟨s • h, by rw [map_smul,hk,smul_zero], ?_, ?_⟩
  · simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using hs
  simp only [leftVec,rightVec,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,
    smul_eq_mul,hd.1.eq a h]
  linarith only [he]

/-- A single positive update interpolates zero at p and the full gap at q. -/
theorem extremizer (hd : Pos (U-L)) {p q : V} (h : (U-L) p q = 0) :
    ∃ A, Fits L U A ∧ (A-L) p = 0 ∧ (U-A) q = 0 := by
  let P := spike q ((U-L) q)
  have hp : L+P-L = P := by abel
  have hq : U-(L+P) = short (U-L) q := by unfold short P; abel
  refine ⟨L+P,?_,?_,?_⟩
  · rw [Fits,hq,hp]
    exact ⟨spike_pos (hd.2 q),hd.short_pos q⟩
  · rw [hp]
    apply LinearMap.ext
    intro v
    unfold P
    rw [spike_apply,hd.1.eq q p,h,zero_mul,zero_div,LinearMap.zero_apply]
  rw [hq,hd.short_kills]


theorem witness_loads (ha : L a = f) (hb : U b = f)
    (hp : (A-L) (leftVec t a z) = 0) (hq : (U-A) (rightVec t b z) = 0)
    (hk : slack t L U z = 0) (ht : 0 < t) :
    A (blend t b a + z) = f ∧
    ∀ w, 4*t*(A (blend t a b) w - f w) = -(1-t^2)*(U-L) z w := by
  have eqs (w : V) :
      4*t*(A (blend t b a + z) w - f w) = 0 ∧
      4*t*(A (blend t a b) w - f w) = -(1-t^2)*(U-L) z w := by
    have P := congrArg (fun g : Load V => g w) hp
    have Q := congrArg (fun g : Load V => g w) hq
    have K := congrArg (fun g : Load V => g w) hk
    simp only [slack,leftVec,rightVec,blend,map_add,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,ha,hb,LinearMap.zero_apply] at P Q K ⊢
    constructor
    · have m := congrArg (fun u : ℝ => (1+t)*u) P
      have n := congrArg (fun u : ℝ => (t-1)*u) Q
      linarith only [m,n,K]
    have m := congrArg (fun u : ℝ => (1-t)*u) P
    have n := congrArg (fun u : ℝ => (1+t)*u) Q
    linarith only [m,n]
  refine ⟨LinearMap.ext fun w => sub_eq_zero.mp ?_,fun w => (eqs w).2⟩
  exact (mul_eq_zero.mp (eqs w).1).resolve_left (by positivity)

theorem recenter_loss (hp : Pos A) (hy : A y = f) (x c : V) :
    loss A x y = loss A c y + A (x-c) (x-c) + 2 * (A c (x-c) - f (x-c)) := by
  have e : x-y = c-y+(x-c) := by abel
  unfold loss
  rw [e]
  simp only [map_add,LinearMap.add_apply,hp.1.eq (x-c) (c-y)]
  simp only [map_sub A c y,LinearMap.sub_apply,hy]
  ring

/-- A single rank-at-most-one completion defeats any proposed output. -/
theorem energy_adversary (hl : Pos L) (hd : Pos (U-L)) (ha : L a = f) (hb : U b = f)
    (ht : 0 < t) (ht' : t < 1) (hk : Pos (slack t L U))
    {h : V} (hh : slack t L U h h = 0) (hm : 0 < (U-L) h h) (x : V) :
    ∃ A y, Fits L U A ∧ A y = f ∧ loss A (blend t a b) y = t*f (a-b) ∧
      t*f (a-b) + loss L x (blend t a b) ≤ loss A x y := by
  obtain ⟨u,hu,hw,ho⟩ := oriented_null hd (compliance_nonneg hl hd ha hb)
    ht ht' (hk.zero_action hh) hm (x-blend t a b)
  obtain ⟨M,hM,hp,hq⟩ := extremizer hd ho
  obtain ⟨hy,he⟩ := witness_loads ha hb hp hq hu ht
  let c := blend t a b
  let v := blend t b a + u
  have ht4 : 0 < 4*t := by positivity
  have hit : loss M c v = t*f (a-b) := by
    have e := energy_identity hl hM ha hb t u hy
    rw [hu,hp,hq,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,
      add_zero,add_zero] at e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ht4.ne')).symm
  refine ⟨M,v,hM,hy,hit,?_⟩
  have hc : 0 ≤ M c (x-c) - f (x-c) := by
    apply nonneg_of_mul_nonneg_right _ ht4
    rw [he]
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith only [ht,ht']) hw
  rw [recenter_loss (hl.plus_gap hM.1) hy x c,hit]
  exact le_add_of_le_of_nonneg (add_le_add_right (hM.1.bounds (x-c)) _) (by positivity)

end DDM.Probes
