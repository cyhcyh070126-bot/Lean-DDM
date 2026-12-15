module

public import DDM.Dirichlet
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
/-! Uniform convergence on interior closed balls suffices. We work in the
product metric on the plane, so these balls are axis-aligned squares. -/
open Set Filter Topology Metric DDM.Maximum
noncomputable section
namespace DDM.LocalLimit

def Laplace (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ a : ℝ, Curves (fun t => u (t,z.2)) z.1 a ∧ Curves (fun t => u (z.1,t)) z.2 (-a)

theorem shift {f : ℝ → ℝ} (c x : ℝ) {a : ℝ} (h : Curves f (c+x) a) :
    Curves (fun t => f (c+t)) x a := by
  obtain ⟨g,hg,hd⟩ := h
  refine ⟨fun t => g (c+t),?_,hd.comp_const_add c x⟩
  have ht : Tendsto (fun t : ℝ => c+t) (𝓝 x) (𝓝 (c+x)) :=
    (continuousAt_const.add continuousAt_id).tendsto
  filter_upwards [ht.eventually hg] with t h
  exact h.comp_const_add c t

def translate (c d : ℝ) (z : ℝ × ℝ) := (c+z.1,d+z.2)

theorem translate_iff (u : ℝ × ℝ → ℝ) (c d x y : ℝ) :
    Laplace (u ∘ translate c d) (x,y) ↔ Laplace u (c+x,d+y) := by
  constructor
  · rintro ⟨a,hx,hy⟩
    have h1 := shift (f := fun t => u (c+t,d+y)) (-c) (c+x)
      (a := a) (by rw [neg_add_cancel_left]; exact hx)
    have h2 := shift (f := fun t => u (c+x,d+t)) (-d) (d+y)
      (a := -a) (by rw [neg_add_cancel_left]; exact hy)
    exact ⟨a,by simpa only [add_neg_cancel_left] using h1,
      by simpa only [add_neg_cancel_left] using h2⟩
  · rintro ⟨a,hx,hy⟩
    exact ⟨a,shift (f := fun t => u (t,d+y)) c x hx,
      shift (f := fun t => u (c+x,t)) d y hy⟩

theorem local_uniform {S : Set (ℝ × ℝ)} (ho : IsOpen S)
    {U : ℕ → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (U n) S) (he : ∀ n, ∀ z ∈ S, Laplace (U n) z)
    (hl : ∀ z ∈ S, ∀ r > 0, closedBall z r ⊆ S → TendstoUniformlyOn U u atTop (closedBall z r)) :
    ContinuousOn u S ∧ ∀ z ∈ S, Laplace u z := by
  have loc (z : ℝ × ℝ) (hz : z ∈ S) :
      ∃ r > 0, closedBall z r ⊆ S ∧ TendstoUniformlyOn U u atTop (closedBall z r) := by
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
    exact ⟨r,hr,hs,hl z hz r hr hs⟩
  constructor
  · intro z hz
    obtain ⟨r,hr,hs,ht⟩ := loc z hz
    have hu := ht.continuousOn (Eventually.frequently (Eventually.of_forall fun n => (hc n).mono hs))
    exact (hu.continuousAt (closedBall_mem_nhds z hr)).continuousWithinAt
  · rintro ⟨x,y⟩ hz
    obtain ⟨r,hr,hs,ht⟩ := loc (x,y) hz
    let T := translate (x-r) (y-r)
    have hm : MapsTo T (box 0 (2*r) (2*r)) (closedBall (x,y) r) := by
      rintro ⟨s,t⟩ ⟨⟨hs₁,hs₂⟩,⟨ht₁,ht₂⟩⟩
      change dist (x-r+s,y-r+t) (x,y) ≤ r
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le]
      dsimp at *
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    have hU (n : ℕ) : Harmonic 0 (2*r) (2*r) (U n ∘ T) := by
      have ct : Continuous T := by unfold T translate; fun_prop
      refine ⟨(hc n).comp ct.continuousOn (fun _ h => hs (hm h)), ?_⟩
      intro s h₁ t h₂
      apply (translate_iff (U n) (x-r) (y-r) s t).mpr
      exact he n _ (hs (hm (show (s,t) ∈ box 0 (2*r) (2*r) from
        ⟨Ioo_subset_Icc_self h₁,Ioo_subset_Icc_self h₂⟩)))
    have ht' : TendstoUniformlyOn (fun n => U n ∘ T) (u ∘ T) atTop (box 0 (2*r) (2*r)) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn z h
      exact hn (T z) (hm h)
    have hh := DDM.Dirichlet.uniform_limit le_rfl (by linarith) (by linarith) hU ht'
    have h0 : r ∈ Ioo 0 (2*r) := ⟨hr,by linarith⟩
    simpa only [sub_add_cancel] using
      (translate_iff u (x-r) (y-r) r r).mp (hh.2 r h0 r h0)

theorem rectangle {l r H : ℝ} {U : ℕ → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hU : ∀ n, Harmonic l r H (U n))
    (hl : ∀ z ∈ Ioo l r ×ˢ Ioo 0 H, ∀ t > 0, closedBall z t ⊆ Ioo l r ×ˢ Ioo 0 H →
      TendstoUniformlyOn U u atTop (closedBall z t)) :
    ContinuousOn u (Ioo l r ×ˢ Ioo 0 H) ∧ ∀ z ∈ Ioo l r ×ˢ Ioo 0 H, Laplace u z := by
  apply local_uniform (isOpen_Ioo.prod isOpen_Ioo) _ _ hl
  · exact fun n => (hU n).1.mono fun _ hz =>
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  · exact fun n z hz => (hU n).2 _ hz.1 _ hz.2

end DDM.LocalLimit
