module
public import CoupledSearch

@[expose] public section
noncomputable section
open Matrix Filter Topology DDM.MatrixEnergy DDM.SchurLine DDM.LineFit DDM.MortarWork
namespace DDM.SearchSpace

variable {I : Type} [Fintype I] [Nonempty I] {N D : Matrix I I ℝ}

theorem coercive (hn : N.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : I → ℝ, c * ‖v‖^2 ≤ Q N v := by
  let S := Metric.sphere (0 : I → ℝ) 1
  have unit (y : I → ℝ) (hy : y ≠ 0) : (‖y‖⁻¹:ℝ) • y ∈ S := by
    change _ ∈ Metric.sphere (0 : I → ℝ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  obtain ⟨y,hy⟩ := exists_ne (0 : I → ℝ)
  have ks : IsCompact S := isCompact_sphere _ _
  obtain ⟨w,hw,hw'⟩ := ks.exists_isMinOn ⟨_,unit y hy⟩ (SharpDN.continuous_Q N).continuousOn
  have p := SharpDN.positive hn (show w ≠ 0 by
    intro e
    change w ∈ Metric.sphere (0 : I → ℝ) 1 at hw
    simp [e] at hw)
  refine ⟨_,p,fun v => ?_⟩
  by_cases e : v = 0
  · simp [e,Q]
  have h : Q N w ≤ Q N ((‖v‖⁻¹:ℝ) • v) := hw' (unit v e)
  rw [SharpDN.scale,inv_pow,le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr e) 2)] at h
  rwa [mul_comm]

theorem minimum_exists (hn : N.PosDef) (r : I → ℝ) (W : Submodule ℝ (I → ℝ)) :
    ∃ v ∈ W, ∀ w ∈ W, Q N (r-v) ≤ Q N (r-w) := by
  obtain ⟨c,hc,hl⟩ := coercive hn
  let S := (W : Set (I → ℝ)) ∩ {w | Q N (r-w) ≤ Q N r}
  have ne : (0 : I → ℝ) ∈ S := ⟨W.zero_mem,by simp⟩
  have hfun : Continuous (fun w => Q N (r-w)) :=
    (SharpDN.continuous_Q N).comp (continuous_const.sub continuous_id)
  have closed : IsClosed S :=
    W.isClosed_of_finiteDimensional.inter (isClosed_le hfun continuous_const)
  have hsub : S ⊆ Metric.closedBall 0 (Real.sqrt (4*Q N r/c)) := by
    intro w hw
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc,mul_comm]
    have hh : Q N (r-w) ≤ Q N r := hw.2
    exact (hl w).trans (by linarith only [hh,coarse hn r w])
  have compact := (isCompact_closedBall _ _).of_isClosed_subset closed hsub
  obtain ⟨v,hv,hmin⟩ := compact.exists_isMinOn ⟨_,ne⟩ hfun.continuousOn
  refine ⟨v,hv.1,fun w hw => ?_⟩
  rcases le_total (Q N (r-w)) (Q N r) with h|h
  · exact hmin ⟨hw,h⟩
  · exact le_trans hv.2 h

variable [DecidableEq I]

omit [Nonempty I] in
theorem subtract (N D : Matrix I I ℝ) (f x v : I → ℝ) :
    residual N D f (x-v) = residual N D f x - project N (N+D) *ᵥ v := by
  simp only [LineFit.residual,project,mulVec_sub,← mulVec_mulVec]
  abel

def Best (N D : Matrix I I ℝ) (f x : I → ℝ) (W : Submodule ℝ (I → ℝ)) (y : I → ℝ) :=
  (∃ v ∈ W, y = x-v) ∧ ∀ v ∈ W, score N D f y ≤ score N D f (x-v)

theorem attained (hn : N.PosDef) (D : Matrix I I ℝ) (f x : I → ℝ)
    (W : Submodule ℝ (I → ℝ)) : ∃ y, Best N D f x W y := by
  let T := (project N (N+D)).mulVecLin
  obtain ⟨w,hw,ht⟩ := minimum_exists hn (residual N D f x) (W.map T)
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hw
  refine ⟨x-p,⟨p,hp,rfl⟩,?_⟩
  intro v hv
  rw [score,score,subtract,subtract]
  exact ht (T v) (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)

omit [Nonempty I] in
theorem contains_line {f x p y : I → ℝ} {W : Submodule ℝ (I → ℝ)}
    (h : Best N D f x W y) (hp : p ∈ W) (a b : ℝ) :
    Dominates N D a b f x p y :=
  fun t => h.2 _ (W.smul_mem (t*(2/(a+b))) hp)

theorem enriched (hn : N.PosDef) (hd : D.PosSemidef)
    {a b d : ℝ} (h : SharpDN.Ends N (N+D) a b) (hu : 0 ≤ d) (hc : 0 < margin a b d)
    {f z : I → ℝ} (hz : (N+D) *ᵥ z = f)
    (X : ℕ → I → ℝ) (W : ℕ → Submodule ℝ (I → ℝ))
    (hw : ∀ k, ∃ p ∈ W k, Q N (residual N D f (X k)-p) ≤ d * score N D f (X k))
    (hx : ∀ k, Best N D f (X k) (W k) (X (k+1))) :
    Tendsto X atTop (𝓝 z) := by
  apply CoupledSearch.limit hn hd h hu hc hz
  intro k
  obtain ⟨p,hp,he⟩ := hw k
  exact ⟨p,he,contains_line (hx k) hp a b⟩

end DDM.SearchSpace
