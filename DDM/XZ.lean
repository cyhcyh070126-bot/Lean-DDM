module

public import DDM.Cyclic
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
/-! Exact Xu–Zikatanov identity via a recursive splitting cost.
See docs/Blueprint/XZ.md. The order in a list is the order of correction. -/
open DDM.Projection DDM.Many DDM.Cyclic
noncomputable section
namespace DDM.XZ

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (P : I → Submodule ℝ V) [∀ i, (P i).HasOrthogonalProjection]

/-- At each visit the component is u-w and the tail sum is w. -/
def Split : List I → V → ℝ → Prop
  | [], u, d => u = 0 ∧ d = 0
  | i::l, u, d => ∃ w e, u-w ∈ P i ∧ Split l w e ∧ d = ‖(P i).starProjection w‖^2 + e

def loss : List I → V →L[ℝ] V
  | [] => 0
  | i::l => (P i).starProjection +
      (product P [i]).comp ((loss l).comp (product P [i]))

theorem nonneg (l : List I) {u : V} {d : ℝ} (h : Split P l u d) : 0 ≤ d := by
  induction l generalizing u d with
  | nil => rw [(show u = 0 ∧ d = 0 from h).2]
  | cons i l ih =>
    rw [Split] at h
    obtain ⟨w,e,_,hs,rfl⟩ := h
    exact add_nonneg (sq_nonneg _) (ih hs)

theorem bridge (i : I) (x u w : V) (h : u-w ∈ P i) :
    2*inner ℝ x u + ‖(P i).starProjection x - (P i).starProjection u‖^2 + ‖w‖^2 =
      ‖(P i).starProjection x‖^2 + 2*inner ℝ (correct (P i) x) w +
      ‖u‖^2 + ‖(P i).starProjection w‖^2 := by
  have eq := Submodule.starProjection_eq_self_iff.mpr h
  rw [map_sub] at eq
  have he : correct (P i) u = correct (P i) w := by
    unfold correct
    apply sub_eq_sub_iff_sub_eq_sub.mpr
    exact eq.symm
  have hu := energy (P i) u
  rw [he] at hu
  have ho := (P i).starProjection_inner_eq_zero x (u-w) h
  rw [inner_sub_right] at ho
  have hz := (P i).starProjection_inner_eq_zero u _ ((P i).starProjection_apply_mem x)
  rw [real_inner_comm,inner_sub_right] at hz
  rw [norm_sub_sq_real, correct, ← sub_eq_zero.mp ho, inner_sub_left]
  linarith only [hu,energy (P i) w,hz]

theorem inequality (l : List I) (x : V) {u : V} {d : ℝ} (h : Split P l u d) :
    2 * inner ℝ x u ≤ dropEnergy P l x + ‖u‖^2 + d := by
  induction l generalizing x u d with
  | nil =>
    rw [Split] at h
    simp [h.1,h.2,dropEnergy,sequential]
  | cons i l ih =>
    rw [Split] at h
    obtain ⟨w,e,hm,hs,rfl⟩ := h
    rw [split_drop]
    linarith only [bridge P i x u w hm, ih (correct (P i) x) hs,
      sq_nonneg ‖(P i).starProjection x - (P i).starProjection u‖]

theorem loss_energy (l : List I) (x : V) :
    inner ℝ (loss P l x) x = dropEnergy P l x := by
  induction l generalizing x with
  | nil => simp [loss,dropEnergy,sequential]
  | cons i l ih =>
    let y := correct (P i) x
    let w := loss P l y
    rw [loss,split_drop]
    change inner ℝ ((P i).starProjection x + correct (P i) w) x =
      ‖(P i).starProjection x‖^2 + dropEnergy P l y
    have d := ih y
    change inner ℝ w (correct (P i) x) = _ at d
    have e1 := (P i).starProjection_inner_eq_zero x _ ((P i).starProjection_apply_mem x)
    have e2 := (P i).starProjection_inner_eq_zero w _ ((P i).starProjection_apply_mem x)
    have e3 := (P i).starProjection_inner_eq_zero x _ ((P i).starProjection_apply_mem w)
    rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm] at e1
    rw [inner_sub_left] at e2
    rw [real_inner_comm,inner_sub_right] at e3
    rw [correct,inner_sub_right] at d
    rw [correct,inner_add_left,inner_sub_left]
    linarith only [d,e1,e2,e3]

theorem attain (l : List I) (x : V) :
    Split P l (loss P l x) (dropEnergy P l x - ‖loss P l x‖^2) := by
  induction l generalizing x with
  | nil => simp [Split,loss,dropEnergy,sequential]
  | cons i l ih =>
    let y := correct (P i) x
    let w := loss P l y
    let u := loss P (i::l) x
    have eu : u = (P i).starProjection x + (w-(P i).starProjection w) := by
      unfold u
      rw [loss]
      rfl
    have h : u-w ∈ P i := by
      rw [eu,← add_sub_assoc,add_sub_right_comm,add_sub_cancel_right]
      exact (P i).sub_mem ((P i).starProjection_apply_mem x) ((P i).starProjection_apply_mem w)
    have eq : (P i).starProjection x = (P i).starProjection u := by
      rw [eu,map_add,map_sub,Submodule.starProjection_eq_self_iff.mpr
        ((P i).starProjection_apply_mem x),Submodule.starProjection_eq_self_iff.mpr
        ((P i).starProjection_apply_mem w),sub_self,add_zero]
    rw [Split]
    refine ⟨w,_,h,ih y,?_⟩
    have b := bridge P i x u w h
    rw [eq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),← eq] at b
    have ueq : inner ℝ x u = dropEnergy P (i::l) x := (real_inner_comm _ _).trans
      (loss_energy P _ _)
    have weq : inner ℝ y w = dropEnergy P l y := (real_inner_comm _ _).trans
      (loss_energy P _ _)
    change dropEnergy P (i::l) x - ‖u‖^2 = ‖(P i).starProjection w‖^2 +
      (dropEnergy P l y - ‖w‖^2)
    change 2*inner ℝ x u + 0 + ‖w‖^2 =
      ‖(P i).starProjection x‖^2 + 2*inner ℝ y w + ‖u‖^2 + ‖(P i).starProjection w‖^2 at b
    have de : dropEnergy P (i::l) x = ‖(P i).starProjection x‖^2 + dropEnergy P l y :=
      split_drop P i l x
    linarith only [b,ueq,weq,de]

theorem scale (l : List I) (x : V) (a : ℝ) :
    dropEnergy P l (a • x) = a^2 * dropEnergy P l x := by
  rw [dropEnergy,dropEnergy,← product_apply,← product_apply,map_smul,
    norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow, sq_abs,mul_sub]

def Admissible (l : List I) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u : V, ∃ d, Split P l u d ∧ d ≤ c * ‖u‖^2

theorem necessary (l : List I) {c : ℝ} (hc : Admissible P l c) (x : V) :
    ‖x‖^2 ≤ (1+c)*dropEnergy P l x := by
  obtain ⟨d,hs,hd⟩ := hc.2 x
  have k : 0 < 1+c := by linarith [hc.1]
  have h := inequality P l ((1+c) • x) hs
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, scale] at h
  apply (mul_le_mul_iff_right₀ k).mp
  linarith only [h,hd]

variable [CompleteSpace V]

theorem solve (l : List I) {K : ℝ} (hk : 0 < K)
    (hb : ∀ x : V, ‖x‖^2 ≤ K*dropEnergy P l x) (u : V) :
    ∃ x : V, loss P l x = u := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp (loss P l)
  have coercive : IsCoercive B := by
    refine ⟨1/K,by positivity,fun x => ?_⟩
    change 1/K * ‖x‖ * ‖x‖ ≤ inner ℝ (loss P l x) x
    rw [loss_energy,mul_assoc,← sq,one_div, inv_mul_le_iff₀ hk]
    exact hb x
  obtain ⟨x,hx,_⟩ := Projection.weak_solution coercive u
  refine ⟨x, ?_⟩
  have h := hx (loss P l x-u)
  change inner ℝ (loss P l x) (loss P l x-u) = _ at h
  have z : ‖loss P l x-u‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,h,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))

theorem threshold (l : List I) {c : ℝ} (hc : 0 ≤ c) :
    Admissible P l c ↔ ∀ x : V, ‖x‖^2 ≤ (1+c)*dropEnergy P l x := by
  refine ⟨necessary P l, fun h => ⟨hc,fun u => ?_⟩⟩
  have hk : 0 < 1+c := by linarith
  obtain ⟨x,rfl⟩ := solve P l hk h u
  refine ⟨_,attain P l x, ?_⟩
  have hs := sq_nonneg ‖x - (1+c) • loss P l x‖
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,loss_energy,
    norm_smul,Real.norm_eq_abs,abs_of_pos hk,mul_pow] at hs
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [hs,h x]

theorem coercive (l : List I) (cover : ∀ u : V, ∃ d, Split P l u d) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : V, ‖x‖^2 ≤ K * dropEnergy P l x := by
  let F := fun z : {x : V // dropEnergy P l x ≤ 1} => innerSL ℝ z.val
  have h : ∀ u : V, ∃ C, ∀ i, ‖F i u‖ ≤ C := by
    intro u
    obtain ⟨d,hs⟩ := cover u
    refine ⟨(1+‖u‖^2+d)/2,fun ⟨x,hx⟩ => ?_⟩
    change ‖inner ℝ x u‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    have e := inequality P l ((-1:ℝ) • x) hs
    rw [real_inner_smul_left,scale] at e
    constructor <;> linarith only [e,hx,inequality P l x hs]
  obtain ⟨M,hm⟩ := banach_steinhaus (g := F) h
  refine ⟨1+M^2,by positivity,fun x => ?_⟩
  rcases (drop_nonneg P l x).eq_or_lt with h0|h0
  · obtain ⟨d,hs⟩ := cover x
    have hx : ‖x‖^2 ≤ 0 := by
      by_contra! hp
      have e := inequality P l (((‖x‖^2+d+1)/‖x‖^2) • x) hs
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,scale,← h0,mul_zero,
        div_mul_cancel₀ _ hp.ne'] at e
      linarith only [e,hp,nonneg P l hs]
    rw [← h0,mul_zero]
    exact hx
  · let r := Real.sqrt (dropEnergy P l x)
    have hr : 0 < r := Real.sqrt_pos.mpr h0
    have hs : r^2 = dropEnergy P l x := Real.sq_sqrt h0.le
    have hd : dropEnergy P l (r⁻¹ • x) ≤ 1 := by
      rw [scale,inv_pow,hs,inv_mul_cancel₀ h0.ne']
    have hb := hm ⟨_,hd⟩
    change ‖innerSL ℝ (r⁻¹ • x)‖ ≤ M at hb
    rw [innerSL_apply_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr] at hb
    have e := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow,hs] at e
    linarith only [e,h0]

/-- Algebraic sum. No closure is taken. -/
def total (W : I → Submodule ℝ V) : List I → Submodule ℝ V
  | [] => ⊥
  | i::l => W i ⊔ total W l

omit [CompleteSpace V] in
theorem feasible (l : List I) (u : V) : (∃ d, Split P l u d) ↔ u ∈ total P l := by
  induction l generalizing u with
  | nil => simp [Split,total]
  | cons i l ih =>
    rw [total,Submodule.mem_sup]
    constructor
    · rintro ⟨d,h⟩
      rw [Split] at h
      obtain ⟨w,e,hm,hs,_⟩ := h
      exact ⟨u-w,hm,w,(ih w).mp ⟨e,hs⟩,sub_add_cancel _ _⟩
    · rintro ⟨v,hv,w,hw,rfl⟩
      obtain ⟨e,hs⟩ := (ih w).mpr hw
      exact ⟨_,w,e,by rwa [add_sub_cancel_right],hs,rfl⟩

omit [CompleteSpace V] in
theorem rescale (l : List I) {u : V} {d : ℝ} (h : Split P l u d) (a : ℝ) :
    Split P l (a • u) (a^2*d) := by
  induction l generalizing u d with
  | nil =>
    rw [Split] at h
    simp [Split,h.1,h.2]
  | cons i l ih =>
    rw [Split] at h ⊢
    obtain ⟨w,e,hm,hs,rfl⟩ := h
    refine ⟨a • w,a^2*e,?_,ih hs,?_⟩
    · rw [← smul_sub]
      exact (P i).smul_mem a hm
    · rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_add]

theorem exists_bound (l : List I) (ht : total P l = ⊤) : ∃ c, Admissible P l c := by
  obtain ⟨K,hk,hb⟩ := coercive P l (fun u => (feasible P l u).mpr (by rw [ht]; trivial))
  exact ⟨K,(threshold P l hk.le).mpr fun x => by linarith only [hb x,drop_nonneg P l x]⟩

theorem minimum (l : List I) {c : ℝ} (h : Admissible P l c) (u : V) :
    IsLeast {d | Split P l u d} (sInf {d | Split P l u d}) := by
  obtain ⟨x,rfl⟩ := solve P l (show 0 < 1+c by linarith [h.1]) (necessary P l h) u
  have ha : IsLeast {d | Split P l (loss P l x) d} (dropEnergy P l x - ‖loss P l x‖^2) := by
    refine ⟨attain P l x,fun d hd => ?_⟩
    have e := inequality P l x (show Split P l (loss P l x) d from hd)
    rw [real_inner_comm,loss_energy] at e
    linarith only [e]
  rw [ha.csInf_eq]
  exact ha

omit [CompleteSpace V] in
theorem op_sq (T : V →L[ℝ] V) {q : ℝ} (hq : 0 ≤ q) :
    ‖T‖^2 ≤ q ↔ ∀ x, ‖T x‖^2 ≤ q*‖x‖^2 := by
  constructor
  · intro h x
    have hx := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
    rw [mul_pow] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · intro h
    have hb : ‖T‖ ≤ Real.sqrt q := by
      apply T.opNorm_le_bound (Real.sqrt_nonneg _)
      intro x
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hq]
      exact h x
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hq)

theorem norm_iff (l : List I) {c : ℝ} (hc : 0 ≤ c) :
    Admissible P l c ↔ ‖product P l‖^2 ≤ 1-1/(1+c) := by
  have hk : 0 < 1+c := by linarith
  have hr : 0 ≤ 1-1/(1+c) := sub_nonneg.mpr ((div_le_iff₀ hk).mpr (by linarith))
  rw [threshold P l hc,op_sq _ hr]
  apply forall_congr'
  intro x
  rw [dropEnergy,product_apply,sub_mul,one_mul,le_sub_comm,one_div,inv_mul_le_iff₀ hk]

theorem strict_iff (l : List I) :
    ‖product P l‖^2 < 1 ↔ total P l = ⊤ := by
  constructor
  · intro h
    let c := 1/(1-‖product P l‖^2)-1
    have hp : 0 < 1-‖product P l‖^2 := sub_pos.mpr h
    have hc : 0 ≤ c := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith [sq_nonneg ‖product P l‖]))
    have he : Admissible P l c := (norm_iff P l hc).mpr (by
      unfold c
      rw [add_sub_cancel,one_div,one_div,inv_inv,sub_sub_cancel])
    apply eq_top_iff.mpr
    intro u _
    obtain ⟨d,hd,_⟩ := he.2 u
    exact (feasible P l u).mp ⟨d,hd⟩
  · intro h
    obtain ⟨c,hc⟩ := exists_bound P l h
    have hp : 0 < 1/(1+c) := one_div_pos.mpr (by linarith [hc.1])
    exact ((norm_iff P l hc.1).mp hc).trans_lt (sub_lt_self _ hp)

def costs (l : List I) : Set ℝ := {r | ∃ u : V, ‖u‖ = 1 ∧ r = sInf {d | Split P l u d}}

theorem sharp [Nontrivial V] (l : List I) (ht : total P l = ⊤) :
    IsLeast {c | Admissible P l c} (sSup (costs P l)) := by
  obtain ⟨C,hC⟩ := exists_bound P l ht
  have ub (c : ℝ) (h : Admissible P l c) : c ∈ upperBounds (costs P l) := by
    rintro r ⟨u,hu,rfl⟩
    obtain ⟨d,hd,hb⟩ := h.2 u
    rw [hu,one_pow,mul_one] at hb
    exact ((minimum P l hC u).2 hd).trans hb
  have hb : BddAbove (costs P l) := ⟨C,ub C hC⟩
  have unit (v : V) (hv : ‖v‖ = 1) : sInf {d | Split P l v d} ∈ costs P l :=
    ⟨v,hv,rfl⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have e := unit ((‖x‖⁻¹:ℝ) • x) (norm_smul_inv_norm hx)
  refine ⟨⟨(nonneg P l (minimum P l hC _).1).trans (le_csSup hb e), fun u => ?_⟩,
    fun c hc => csSup_le ⟨_,e⟩ (ub c hc)⟩
  by_cases h : u = 0
  · subst u
    obtain ⟨d,hd,hb'⟩ := hC.2 0
    exact ⟨d,hd,by simpa using hb'⟩
  · let v := (‖u‖⁻¹:ℝ) • u
    have le := le_csSup hb (unit v (norm_smul_inv_norm h))
    have split := rescale P l (minimum P l hC v).1 ‖u‖
    rw [show ‖u‖ • v = u by unfold v; rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]] at split
    refine ⟨_,split,?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right le (sq_nonneg _)

theorem identity [Nontrivial V] (l : List I) (ht : total P l = ⊤) :
    ‖product P l‖^2 = 1-1/(1+sSup (costs P l)) := by
  let r := ‖product P l‖^2
  have hp : 0 < 1-r := sub_pos.mpr ((strict_iff P l).mpr ht)
  have nr : 0 ≤ r := sq_nonneg _
  have h0 : 0 ≤ 1/(1-r)-1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  have h1 : 1+(1/(1-r)-1) = 1/(1-r) := by ring
  have eq : 1-1/(1+(1/(1-r)-1)) = r := by rw [h1,one_div,one_div,inv_inv,sub_sub_cancel]
  have h := sharp P l ht
  have hs : Admissible P l (sSup (costs P l)) := h.1
  have e := h.2 (show Admissible P l (1/(1-r)-1) from
    (norm_iff P l h0).mpr (le_of_eq eq.symm))
  refine le_antisymm ((norm_iff P l hs.1).mp hs) ?_
  calc
    _ ≤ 1-1/(1+(1/(1-r)-1)) := sub_le_sub_left
      (one_div_le_one_div_of_le (by linarith [hs.1]) (add_le_add le_rfl e)) _
    _ = _ := eq

omit [CompleteSpace V] [∀ i, (P i).HasOrthogonalProjection] in
theorem total_orthogonal (l : List I) (y : V) :
    y ∈ (total P l)ᗮ ↔ ∀ i ∈ l, y ∈ (P i)ᗮ := by
  induction l with
  | nil => simp [total,Submodule.bot_orthogonal_eq_top]
  | cons i l ih =>
    rw [total,← Submodule.inf_orthogonal,Submodule.mem_inf,ih]
    simp only [List.forall_mem_cons]

open Filter Topology

theorem strong_iff (l : List I) :
    (∀ x : V, Tendsto (fun n : ℕ => (sequential P l)^[n] x) atTop (𝓝 0)) ↔
      (total P l).topologicalClosure = ⊤ := by
  have e : (total P l)ᗮ = (⨆ i : {i // i ∈ l}, P i.val)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    ext y
    rw [total_orthogonal,Submodule.mem_iInf]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i,hi⟩⟩
  rw [Cyclic.dense_iff,← Submodule.orthogonal_orthogonal_eq_closure,
    ← Submodule.orthogonal_orthogonal_eq_closure,e]

theorem dense_proper (l : List I) (hd : (total P l).topologicalClosure = ⊤)
    (hp : total P l ≠ ⊤) :
    (∀ x : V, Tendsto (fun n : ℕ => (sequential P l)^[n] x) atTop (𝓝 0)) ∧
    ‖product P l‖ = 1 := by
  refine ⟨(strong_iff P l).mpr hd,le_antisymm ?_ ?_⟩
  · apply (product P l).opNorm_le_bound zero_le_one
    simpa only [one_mul] using nonexpansive P l
  · have h := le_of_not_gt (mt (strict_iff P l).mp hp)
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by simpa only [one_pow] using h)

end DDM.XZ
