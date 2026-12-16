module
public import OverlapStencil

@[expose] public section
noncomputable section
open Filter Topology DDM.OverlapStencil
namespace DDM.VanishingDefect

variable {q : ℝ}

theorem tail_zero {u e : ℕ → ℝ}
    (hq : 0 ≤ q) (hs : q < 1) (hu : ∀ n, 0 ≤ u n)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, u (n+1) ≤ q*u n + e n) :
    Tendsto u atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall
    (fun n => ha.trans_le (hu n)),?_⟩
  intro b hb
  have hc := sub_pos.mpr hs
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_order.mp he).2 (b/2*(1-q)) (by positivity))
  have bound (n : ℕ) :=
    Error.tube (e := fun i => u (i+K)) (ε := b/2*(1-q)) hq hs (by
      intro i
      rw [show i+1+K=i+K+1 by omega]
      exact (h (i+K)).trans (add_le_add_right (hK _ (by omega)).le _)) n
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hs).mul_const (u K)
  rw [zero_mul] at ht
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (b/2) (by positivity))
  refine eventually_atTop.mpr ⟨J+K,?_⟩
  intro m hm
  obtain ⟨n,hn,rfl⟩ : ∃ n ≥ J, m = n+K := ⟨m-K,by omega,by omega⟩
  have h1 := bound n
  rw [zero_add,mul_div_cancel_right₀ _ hc.ne'] at h1
  linarith only [h1,hJ n hn,mul_nonneg hb.le (pow_nonneg hq n)]

variable {E : Type} [NormedAddCommGroup E]
variable {F : E → E} {X : ℕ → E}

def defect (F : E → E) (X : ℕ → E) (n : ℕ) := X (n+1) - F (X n)

theorem at_point (hq : 0 ≤ q) (hs : q < 1)
    (h : ∀ x y, ‖F x - F y‖ ≤ q*‖x-y‖) (X : ℕ → E) (z : E) :
    Tendsto X atTop (𝓝 z) ↔ Tendsto (defect F X) atTop (𝓝 (z-F z)) := by
  constructor
  · intro ht
    have hf : LipschitzWith ⟨q,hq⟩ F := LipschitzWith.of_dist_le_mul
      (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact h x y)
    exact ((tendsto_add_atTop_iff_nat 1).mpr ht).sub (hf.continuous.continuousAt.tendsto.comp ht)
  · intro ht
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    apply tail_zero hq hs (fun _ => norm_nonneg _) ht
    intro n
    have he : X (n+1)-z = (F (X n)-F z) + (defect F X n - (z-F z)) := by
      unfold defect
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (h _ _) _)

variable [CompleteSpace E]

theorem shifted (hq : 0 ≤ q) (hs : q < 1)
    (h : ∀ x y, ‖F x - F y‖ ≤ q*‖x-y‖) (b : E) :
    ∃! z, z - F z = b := by
  let G := fun x => F x + b
  have hc (x y) : dist (G x) (G y) ≤ q * dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    simpa only [G,add_sub_add_right_eq_sub] using h x y
  have hg : LipschitzWith ⟨q,hq⟩ G := LipschitzWith.of_dist_le_mul hc
  let Y := fun n : ℕ => G^[n] 0
  have hy (n) : Y (n+1) = G (Y n) := Function.iterate_succ_apply' G n 0
  have hy' : CauchySeq Y := by
    apply cauchySeq_of_le_geometric q (dist (Y 0) (Y 1)) hs
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hy (n+1),hy n]
      apply (hc _ _).trans
      rw [← hy n,pow_succ,mul_comm q,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih hq
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hy'
  have he : G z = z := by
    have hm : Tendsto (G ∘ Y) atTop (𝓝 z) := by
      rw [show G ∘ Y = fun n => Y (n+1) from funext fun n => (hy n).symm]
      exact (tendsto_add_atTop_iff_nat 1).mpr hz
    exact tendsto_nhds_unique (hg.continuous.continuousAt.tendsto.comp hz) hm
  refine ⟨z,sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact he.symm),?_⟩
  intro w hw
  have hw' : G w = w := by
    rw [sub_eq_iff_eq_add] at hw
    exact (add_comm _ _).trans hw.symm
  have hh := hc w z
  rw [hw',he] at hh
  by_contra hne
  exact (mul_lt_of_lt_one_left (dist_pos.mpr hne) hs).not_ge hh

theorem converges_iff (hq : 0 ≤ q) (hs : q < 1)
    (h : ∀ x y, ‖F x - F y‖ ≤ q*‖x-y‖) (X : ℕ → E) :
    (∃ z, Tendsto X atTop (𝓝 z)) ↔ ∃ b, Tendsto (defect F X) atTop (𝓝 b) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,(at_point hq hs h X z).mp hz⟩
  · rintro ⟨b,hb⟩
    obtain ⟨z,hz,_⟩ := shifted hq hs h b
    exact ⟨z,(at_point hq hs h X z).mpr (hz.symm ▸ hb)⟩

theorem overlap (X : ℕ → Grid) :
    ((∃ z, Tendsto X atTop (𝓝 z)) ↔
      ∃ b, Tendsto (defect (sweep harmonic (1/2)) X) atTop (𝓝 b)) ∧
    (Tendsto X atTop (𝓝 0) ↔ Tendsto (defect (sweep harmonic (1/2)) X) atTop (𝓝 0)) := by
  have h0 : sweep harmonic (1/2) 0 = 0 := exact_zero 1
  refine ⟨converges_iff (by norm_num) (by norm_num) contraction X,?_⟩
  simpa only [h0,sub_zero] using at_point (by norm_num) (by norm_num) contraction X 0

end DDM.VanishingDefect
