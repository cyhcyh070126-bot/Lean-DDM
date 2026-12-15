module

public import DDM.Strips
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
/-! Schwarz's increment argument for two strips. No global solution is assumed.
Existence of the sequence of harmonic local solves is a hypothesis. -/
open Set Filter Topology DDM.Maximum DDM.Strips
noncomputable section
namespace DDM.Alternating

def delta (U : ℕ → ℝ × ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) := U n z - U (n+1) z

def horizontal (l r H : ℝ) (U : ℕ → ℝ × ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ s ∈ Icc l r, U n (s,0) = U (n+1) (s,0) ∧ U n (s,H) = U (n+1) (s,H)

def Alternates (L a b H : ℝ) (U V : ℕ → ℝ × ℝ → ℝ) : Prop :=
  ∀ n, Harmonic 0 a H (U n) ∧ Harmonic b L H (V n) ∧
    horizontal 0 a H U n ∧ horizontal b L H V n ∧
    (∀ x ∈ Icc b a, U n (x,0) = V n (x,0) ∧ U n (x,H) = V n (x,H)) ∧
    ∀ y ∈ Icc 0 H, U n (0,y) = U (n+1) (0,y) ∧ V n (L,y) = V (n+1) (L,y) ∧
      V n (b,y) = U n (b,y) ∧ U (n+1) (a,y) = V n (a,y)

variable {l r L a b H M : ℝ} {U V : ℕ → ℝ × ℝ → ℝ}

theorem curvature_sub {u v : ℝ → ℝ} {x s t : ℝ} (hu : Curves u x s) (hv : Curves v x t) :
    Curves (fun z => u z-v z) x (s-t) := by
  obtain ⟨g,p,h⟩ := hu
  obtain ⟨j,q,k⟩ := hv
  refine ⟨fun z => g z-j z, ?_, h.sub k⟩
  filter_upwards [p,q] with z e d
  exact e.sub d

theorem narrower {u : ℝ × ℝ → ℝ} (hu : Harmonic l r H u) (hs : l ≤ b) (ht : a ≤ r) :
    Harmonic b a H u := by
  refine ⟨hu.1.mono ?_, fun s i t j => hu.2 s ⟨hs.trans_lt i.1,i.2.trans_le ht⟩ t j⟩
  intro z hz
  exact ⟨⟨hs.trans hz.1.1,hz.1.2.trans ht⟩,hz.2⟩

theorem difference {u v : ℝ × ℝ → ℝ} (hu : Harmonic l r H u) (hv : Harmonic l r H v) :
    Harmonic l r H (fun z => u z-v z) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  intro s i t j
  obtain ⟨c,p,q⟩ := hu.2 s i t j
  obtain ⟨d,g,h⟩ := hv.2 s i t j
  exact ⟨c-d, curvature_sub p g, by rw [show -(c-d) = -c - -d by ring]; exact curvature_sub q h⟩

theorem increments (h : Alternates L a b H U V) :
    Exchange L a b H (delta U) (delta V) := by
  intro n
  obtain ⟨u,v,i,j,_,k⟩ := h n
  obtain ⟨s,t,_,_,_,m⟩ := h (n+1)
  refine ⟨⟨difference u s, ?_⟩, ⟨difference v t, ?_⟩, ?_⟩
  · intro x hx
    exact ⟨sub_eq_zero.mpr (i x hx).1,sub_eq_zero.mpr (i x hx).2⟩
  · intro x hx
    exact ⟨sub_eq_zero.mpr (j x hx).1,sub_eq_zero.mpr (j x hx).2⟩
  · intro y hy
    obtain ⟨p,q,c,d⟩ := k y hy
    obtain ⟨_,_,e,f⟩ := m y hy
    exact ⟨sub_eq_zero.mpr p,sub_eq_zero.mpr q,congrArg₂ (· - ·) c e,
      congrArg₂ (· - ·) d f⟩

theorem initial (ha : 0 < a) (hh : 0 < H) (h : Alternates L a b H U V) :
    ∃ M, 0 ≤ M ∧ ∀ y ∈ Icc 0 H, |delta U 0 (a,y)| ≤ M := by
  have cont : ContinuousOn (fun z => |delta U 0 z|) (box 0 a H) :=
    ((increments h 0).1.1.1).abs
  have compact : IsCompact (box 0 a H) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,_,hi⟩ := compact.exists_isMaxOn
    ⟨(a,0),right_mem_Icc.mpr ha.le,left_mem_Icc.mpr hh.le⟩ cont
  exact ⟨_,abs_nonneg (delta U 0 z),fun y hy =>
    hi (show (a,y) ∈ box 0 a H from ⟨right_mem_Icc.mpr ha.le,hy⟩)⟩

theorem series {S : Set (ℝ × ℝ)} {q : ℝ} (hp : 0 ≤ q) (hq : q < 1)
    (h : ∀ n, ∀ z ∈ S, |delta U n z| ≤ M*q^n) :
    ∃ u, TendstoUniformlyOn U u atTop S ∧
      ∀ n, ∀ z ∈ S, |U n z - u z| ≤ M*q^n/(1-q) := by
  have dist_bound (z : ℝ × ℝ) (hz : z ∈ S) (n : ℕ) :
      dist (U n z) (U (n+1) z) ≤ M*q^n := by
    rw [Real.dist_eq]
    exact h n z hz
  let u (z : ℝ × ℝ) := limUnder atTop (fun n => U n z)
  have bound (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ S) :
      |U n z-u z| ≤ M*q^n/(1-q) := by
    have cs := cauchySeq_of_le_geometric (f := fun n => U n z) q M hq (dist_bound z hz)
    have ht : Tendsto (fun n => U n z) atTop (𝓝 (u z)) :=
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete cs)
    rw [← Real.dist_eq]
    exact dist_le_of_le_geometric_of_tendsto q M hq (dist_bound z hz) ht n
  refine ⟨u,Metric.tendstoUniformlyOn_iff.mpr ?_,bound⟩
  intro ε he
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).const_mul M).div_const (1-q)
  rw [mul_zero, zero_div] at lim
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn z hz
  rw [dist_comm,Real.dist_eq]
  exact (bound n z hz).trans_lt hn

theorem overlap_bound (hb : 0 < b) (ha : a < L) (h : Alternates L a b H U V)
    (n : ℕ) (hm : 0 ≤ M) (d : ∀ y ∈ Icc 0 H, |delta U n (a,y)| ≤ M)
    (z : ℝ × ℝ) (hz : z ∈ box b a H) : |U n z - V n z| ≤ M := by
  obtain ⟨u,v,_,_,bd,k⟩ := h n
  have harmonic := difference (narrower u hb.le le_rfl) (narrower v le_rfl ha.le)
  have edge : ∀ x ∈ Icc b a, ∀ y ∈ Icc 0 H, x=b ∨ x=a ∨ y=0 ∨ y=H →
      |U n (x,y)-V n (x,y)| ≤ 0*x+M := by
    intro x hx y hy side
    obtain ⟨_,_,m,j⟩ := k y hy
    rw [zero_mul,zero_add]
    rcases side with e|e|e|e
    · rw [e,m,sub_self,abs_zero]; exact hm
    · rw [e,← j]; exact d y hy
    · rw [e,(bd x hx).1,sub_self,abs_zero]; exact hm
    · rw [e,(bd x hx).2,sub_self,abs_zero]; exact hm
  have res := compare_abs hb.le harmonic 0 M edge hz.1 hz.2
  simpa only [zero_mul,zero_add] using res

theorem glue (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (h : Alternates L a b H U V) :
    ∃ u v, TendstoUniformlyOn U u atTop (box 0 a H) ∧
      TendstoUniformlyOn V v atTop (box b L H) ∧ ContinuousOn u (box 0 a H) ∧
      ContinuousOn v (box b L H) ∧ EqOn u v (box b a H) := by
  obtain ⟨M,hm,start⟩ := initial (hb.trans hba) hh h
  obtain ⟨p,q⟩ := DDM.Schwarz.ratio hb hba ha
  have bounds := both hb hba ha (increments h) hm start
  obtain ⟨u,hu,_⟩ := series (U := U) p.le q (fun n => (bounds n).1)
  obtain ⟨v,hv,_⟩ := series (U := V) p.le q (fun n => (bounds n).2)
  refine ⟨u,v,hu,hv,hu.continuousOn (Eventually.frequently (Eventually.of_forall
    (fun n => (h n).1.1))),hv.continuousOn (Eventually.frequently
      (Eventually.of_forall (fun n => (h n).2.1.1))), ?_⟩
  intro z hz
  have i : z ∈ box 0 a H := ⟨⟨hb.le.trans hz.1.1, hz.1.2⟩,hz.2⟩
  have j : z ∈ box b L H := ⟨⟨hz.1.1, hz.1.2.trans ha.le⟩,hz.2⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one p.le q).const_mul M
  rw [mul_zero] at lim
  have bound := le_of_tendsto_of_tendsto
    (((hu.tendsto_at i).sub (hv.tendsto_at j)).abs) lim
    (Eventually.of_forall (fun n => overlap_bound hb ha h n (mul_nonneg hm (pow_nonneg p.le n))
      (trace_decay hb hba ha (increments h) hm start n) z hz))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp bound)

end DDM.Alternating
