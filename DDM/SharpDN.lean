module

public import DDM.MatrixEnergy
public import DDM.Modes
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
/-! Sharp Dirichlet–Neumann bounds in the receiving Schur energy.
No commutation or supplied eigenpair is required to construct the endpoints. -/
open Matrix Filter Topology DDM.MatrixEnergy
noncomputable section
namespace DDM.SharpDN

variable {J : Type*} [Fintype J]
variable {N D A : Matrix J J ℝ} {a b ω r : ℝ}

def Ends (N A : Matrix J J ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ (∀ x, a*Q N x ≤ Q A x ∧ Q A x ≤ b*Q N x) ∧
  (∃ u, u ≠ 0 ∧ Q A u = a*Q N u) ∧ (∃ v, v ≠ 0 ∧ Q A v = b*Q N v)

theorem scale (A : Matrix J J ℝ) (x : J → ℝ) (t : ℝ) :
    Q A (t • x) = t^2*Q A x := by
  simp only [Q,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem positive (hn : N.PosDef) {x : J → ℝ} (hx : x ≠ 0) : 0 < Q N x := by
  simpa only [Q,star_trivial] using hn.dotProduct_mulVec_pos hx

theorem continuous_Q (A : Matrix J J ℝ) : Continuous (Q A) := by
  unfold Q
  simp only [dotProduct,mulVec]
  fun_prop

theorem extrema [Nonempty J] (hn : N.PosDef) (hd : D.PosSemidef) :
    ∃ a b, 1 ≤ a ∧ Ends N (N+D) a b := by
  let S := Metric.sphere (0 : J → ℝ) 1
  let f := fun x => Q (N+D) x / Q N x
  have normed (x : J → ℝ) (hx : x ≠ 0) : (‖x‖⁻¹:ℝ) • x ∈ S := by
    rw [show S = _ from rfl, Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨x,hx⟩ := exists_ne (0 : J → ℝ)
  have ne : S.Nonempty := ⟨_,normed x hx⟩
  have nz (u : J → ℝ) (hu : u ∈ S) : u ≠ 0 := by
    intro e
    change u ∈ Metric.sphere (0 : J → ℝ) 1 at hu
    simp [e] at hu
  have c : ContinuousOn f S := (continuous_Q _).continuousOn.div
    (continuous_Q _).continuousOn (fun u hu => (positive hn (nz u hu)).ne')
  have k : IsCompact S := isCompact_sphere _ _
  obtain ⟨u,hu,lo⟩ := k.exists_isMinOn ne c
  obtain ⟨v,hv,hi⟩ := k.exists_isMaxOn ne c
  have p : 1 ≤ f u := by
    apply (le_div_iff₀ (positive hn (nz u hu))).mpr
    rw [one_mul,Q,Q,add_mulVec,dotProduct_add]
    exact le_add_of_nonneg_right (nonneg hd _)
  refine ⟨f u,f v,p,zero_lt_one.trans_le p,lo hv,?_,
    ⟨u,nz u hu,(div_mul_cancel₀ _ (positive hn (nz u hu)).ne').symm⟩,
    ⟨v,nz v hv,(div_mul_cancel₀ _ (positive hn (nz v hv)).ne').symm⟩⟩
  intro y
  by_cases e : y = 0
  · simp [e,Q]
  have eq : f ((‖y‖⁻¹:ℝ) • y) = f y := by
    have hp := norm_pos_iff.mpr e
    unfold f
    rw [scale,scale,mul_div_mul_left _ _ (by positivity)]
  have l : f u ≤ f y := (lo (normed y e)).trans_eq eq
  have h : f y ≤ f v := eq ▸ hi (normed y e)
  exact ⟨(le_div_iff₀ (positive hn e)).mp l,(div_le_iff₀ (positive hn e)).mp h⟩

theorem upper_mode (hn : N.PosDef) (ha : A.PosDef) (h : Ends N A a b) :
    ∃ v, v ≠ 0 ∧ A *ᵥ v = b • (N *ᵥ v) := by
  obtain ⟨v,hv,he⟩ := h.2.2.2.2
  have hp : (b • N - A).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,fun x => ?_⟩
    · unfold IsHermitian
      rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hn.1.eq,ha.1.eq]
    · rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      exact sub_nonneg.mpr (h.2.2.1 x).2
  have z : star v ⬝ᵥ ((b • N - A) *ᵥ v) = 0 := by
    rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr he.symm
  have e := hp.dotProduct_mulVec_zero_iff.mp z
  rw [sub_mulVec,smul_mulVec,sub_eq_zero] at e
  exact ⟨v,hv,e.symm⟩

def FormBound (N A : Matrix J J ℝ) (ω r : ℝ) : Prop :=
  ∀ x, |Q N x-ω*Q A x| ≤ r*Q N x

theorem polarize (hn : N.PosDef) (ha : A.PosDef) (h : FormBound N A ω r)
    {x y : J → ℝ} (hy : N *ᵥ y = N *ᵥ x - ω • (A *ᵥ x)) (t : ℝ) :
    4*t*Q N y ≤ 2*r*(Q N y+t^2*Q N x) := by
  have l := (abs_le.mp (h (y-t • x))).1
  have u := (abs_le.mp (h (y-(-t) • x))).2
  rw [expand hn,expand ha,cross hn x y,cross ha x y] at l u
  have e : Q N y = y ⬝ᵥ (N *ᵥ x) - ω*(y ⬝ᵥ (A *ᵥ x)) := by
    rw [Q,hy,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rw [e] at l u ⊢
  linarith only [l,u]

theorem step_bound (hn : N.PosDef) (ha : A.PosDef) (hr : 0 ≤ r) (h : FormBound N A ω r)
    {x y : J → ℝ} (hy : N *ᵥ y = N *ᵥ x - ω • (A *ᵥ x)) : Q N y ≤ r^2*Q N x := by
  rcases hr.eq_or_lt with e|e
  · subst r
    linarith only [polarize hn ha h hy 1]
  · apply (mul_le_mul_iff_right₀ e).mp
    linarith only [polarize hn ha h hy r]

theorem endpoints (hn : N.PosDef) (h : Ends N A a b) (hw : 0 ≤ ω) :
    FormBound N A ω r ↔ max (1-ω*a) (ω*b-1) ≤ r := by
  constructor
  · intro f
    obtain ⟨u,hu,eu⟩ := h.2.2.2.1
    obtain ⟨v,hv,ev⟩ := h.2.2.2.2
    have l := (abs_le.mp (f u)).2
    have k := (abs_le.mp (f v)).1
    rw [eu] at l
    rw [ev] at k
    exact max_le ((mul_le_mul_iff_left₀ (positive hn hu)).mp (by linarith only [l]))
      ((mul_le_mul_iff_left₀ (positive hn hv)).mp (by linarith only [k]))
  · intro f x
    obtain ⟨l,k⟩ := max_le_iff.mp f
    have pos := nonneg hn.posSemidef x
    obtain ⟨hx,hy⟩ := h.2.2.1 x
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right k pos,mul_le_mul_of_nonneg_left hy hw]
    · linarith only [mul_le_mul_of_nonneg_right l pos,mul_le_mul_of_nonneg_left hx hw]

variable [DecidableEq J]

def update (N D : Matrix J J ℝ) (f g : J → ℝ) (ω : ℝ) (x : J → ℝ) :=
  Interface.step N D f g x 0 ω

def Uniform (N D : Matrix J J ℝ) (f g z : J → ℝ) (ω r : ℝ) : Prop :=
  ∀ x, Q N (update N D f g ω x-z) ≤ r^2 * Q N (x-z)

variable {f g z : J → ℝ}

theorem link (hn : N.PosDef) (hz : (N+D) *ᵥ z = f+g) (ω : ℝ) (x : J → ℝ) :
    N *ᵥ (update N D f g ω x-z) = N *ᵥ (x-z) - ω • ((N+D) *ᵥ (x-z)) := by
  have e := correction hn f g x z 0 hz
  rw [mulVec_zero,sub_zero] at e
  change N *ᵥ (x - ω • proposal N D f g x 0 - z) = _
  rw [sub_right_comm,mulVec_sub,mulVec_smul,e]

theorem uniform_iff (hn : N.PosDef) (hd : D.PosSemidef)
    (hz : (N+D) *ᵥ z = f+g) (hr : 0 ≤ r) :
    Uniform N D f g z ω r ↔ FormBound N (N+D) ω r := by
  constructor
  · intro h x
    have e := link hn hz ω (x+z)
    have b := h (x+z)
    rw [add_sub_cancel_right] at e b
    have q := relative hn hr b
    rw [e,dotProduct_sub,dotProduct_smul,smul_eq_mul] at q
    exact q
  · exact fun h x => step_bound hn (hn.add_posSemidef hd) hr h (link hn hz ω x)

theorem optimal (hn : N.PosDef) (hd : D.PosSemidef) (h : Ends N (N+D) a b)
    (hz : (N+D) *ᵥ z = f+g) :
    Uniform N D f g z (2/(a+b)) ((b-a)/(a+b)) ∧
    ∀ w R : ℝ, 0 ≤ R → Uniform N D f g z w R → (b-a)/(a+b) ≤ R := by
  have ha := h.1
  have hab := h.2.1
  have hp : 0 < a+b := by linarith
  have e := Modes.optimum hab le_rfl ha
  simp only [Modes.worst,sub_zero,add_zero,mul_zero] at e
  constructor
  · rw [uniform_iff hn hd hz (div_nonneg (sub_nonneg.mpr hab) hp.le),
      endpoints hn h (by positivity)]
    exact (e 0).1.le
  · intro w R hR hu
    have t := (uniform_iff hn hd hz hR).mp hu
    rcases le_total 0 w with hw|hw
    · exact (e w).2.trans ((endpoints hn h hw).mp t)
    · obtain ⟨u,hu',eq⟩ := h.2.2.2.1
      have l := (abs_le.mp (t u)).2
      rw [eq] at l
      have e1 : 1 ≤ R := by
        apply (mul_le_mul_iff_left₀ (positive hn hu')).mp
        linarith only [l,mul_nonpos_of_nonpos_of_nonneg hw
          (mul_nonneg ha.le (nonneg hn.posSemidef u))]
      exact le_trans ((div_le_iff₀ hp).mpr (by linarith)) e1

theorem mode_run (hn : N.PosDef) (hz : (N+D) *ᵥ z = f+g)
    {v : J → ℝ} (hv : (N+D) *ᵥ v = b • (N *ᵥ v)) (ω : ℝ) (n : ℕ) :
    (update N D f g ω)^[n] (v+z) - z = ((1-ω*b)^n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply hn.mulVec_injective
    rw [Function.iterate_succ_apply',link hn hz,ih,mulVec_smul,mulVec_smul,hv,
      mulVec_smul,smul_smul,smul_smul,← sub_smul,pow_succ']
    congr 1
    ring

theorem convergence_iff (hn : N.PosDef) (hd : D.PosSemidef)
    (h : Ends N (N+D) a b) (hz : (N+D) *ᵥ z = f+g) :
    (∀ x, Tendsto (fun n : ℕ => Q N ((update N D f g ω)^[n] x-z)) atTop (𝓝 0)) ↔
      0 < ω ∧ ω < 2/b := by
  have ha := h.1
  have hb := ha.trans_le h.2.1
  constructor
  · intro H
    obtain ⟨v,hv,e⟩ := upper_mode hn (hn.add_posSemidef hd) h
    have p := positive hn hv
    have ht := H (v+z)
    by_contra bad
    have ge : 1 ≤ (1-ω*b)^2 := by
      by_cases hw : 0 < ω
      · have hi := (div_le_iff₀ hb).mp (le_of_not_gt fun lt => bad ⟨hw,lt⟩)
        nlinarith only [hi,sq_nonneg (ω*b-2)]
      · have t := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw) hb.le
        nlinarith only [t,sq_nonneg (ω*b)]
    obtain ⟨n,lt⟩ := (ht.eventually (gt_mem_nhds p)).exists
    change Q N ((update N D f g ω)^[n] (v+z) - z) < Q N v at lt
    rw [mode_run hn hz e,scale,← pow_mul,Nat.mul_comm,pow_mul] at lt
    exact (not_lt_of_ge (le_mul_of_one_le_left p.le (one_le_pow₀ ge))) lt
  · rintro ⟨hw,hs⟩ x
    have h1 := (lt_div_iff₀ hb).mp hs
    let q := max (1-ω*a) (ω*b-1)
    have hq : 0 ≤ q := by
      unfold q
      have w := mul_le_mul_of_nonneg_left h.2.1 hw.le
      rcases le_total (ω*a) 1 with t|t
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    have hh : q < 1 := max_lt (by linarith [mul_pos hw ha]) (by linarith)
    have hf := (uniform_iff hn hd hz hq).mpr ((endpoints hn h hw.le).mpr le_rfl)
    apply Error.exact_limit (sq_nonneg q) (by nlinarith) (fun _ => nonneg hn.posSemidef _)
    intro n
    rw [Function.iterate_succ_apply']
    exact hf _

omit [DecidableEq J] in
theorem energy_topology [Nonempty J] (hn : N.PosDef) (x : ℕ → J → ℝ) (v : J → ℝ) :
    Tendsto x atTop (𝓝 v) ↔ Tendsto (fun n => Q N (x n-v)) atTop (𝓝 0) := by
  constructor
  · intro ht
    have e := (continuous_Q N).continuousAt.tendsto.comp (ht.sub_const v)
    simpa [Function.comp_def,Q] using e
  · intro he
    let S := Metric.sphere (0 : J → ℝ) 1
    have unit (y : J → ℝ) (hy : y ≠ 0) : (‖y‖⁻¹:ℝ) • y ∈ S := by
      change _ ∈ Metric.sphere (0 : J → ℝ) 1
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    obtain ⟨y,hy⟩ := exists_ne (0 : J → ℝ)
    have ks : IsCompact S := isCompact_sphere _ _
    obtain ⟨w,hw,hw'⟩ := ks.exists_isMinOn ⟨_,unit y hy⟩ (continuous_Q N).continuousOn
    have p := positive hn (show w ≠ 0 by
      intro e
      change w ∈ Metric.sphere (0 : J → ℝ) 1 at hw
      simp [e] at hw)
    have lower (u : J → ℝ) : Q N w * ‖u‖^2 ≤ Q N u := by
      by_cases e : u = 0
      · simp [e,Q]
      have h : Q N w ≤ Q N ((‖u‖⁻¹:ℝ) • u) := hw' (unit u e)
      rw [scale, inv_pow, le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr e) 2)] at h
      rwa [mul_comm]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds (mul_pos p (pow_pos hε 2)))] with n h
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((mul_lt_mul_iff_right₀ p).mp ((lower _).trans_lt h))

theorem dirichlet_neumann [Nonempty J] (hn : N.PosDef) (hd : D.PosSemidef) (f g : J → ℝ) :
    ∃ z a b, (N+D) *ᵥ z = f+g ∧
      (∀ v, (N+D) *ᵥ v = f+g → v = z) ∧ 1 ≤ a ∧ Ends N (N+D) a b ∧
      (∀ w : ℝ, (∀ x, Tendsto (fun n : ℕ => (update N D f g w)^[n] x) atTop (𝓝 z)) ↔
        0 < w ∧ w < 2/b) ∧
      Uniform N D f g z (2/(a+b)) ((b-a)/(a+b)) ∧
      ∀ w R : ℝ, 0 ≤ R → Uniform N D f g z w R → (b-a)/(a+b) ≤ R := by
  obtain ⟨a,b,ha,h⟩ := extrema hn hd
  obtain ⟨z,hz,hu⟩ := Interface.wellposed hn hd f g
  rw [Interface.balance_iff] at hz
  refine ⟨z,a,b,hz,fun v hv => hu _ ((Interface.balance_iff _ _ _ _ _).mpr hv),
    ha,h,fun w => ?_,optimal hn hd h hz⟩
  rw [← convergence_iff hn hd h hz]
  apply forall_congr'
  intro x
  exact energy_topology hn _ z

end DDM.SharpDN
