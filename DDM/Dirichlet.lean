module

public import DDM.Boundary

@[expose] public section
/-! Continuous Dirichlet data on the four edges of a rectangle.
Uniqueness is stated on the closed rectangle. -/
open Set Filter Metric Topology DDM.Maximum DDM.Interior DDM.Boundary
noncomputable section
namespace DDM.Dirichlet

def Solves (l r H : ℝ) (p q f g : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Harmonic l r H u ∧
  (∀ y ∈ Icc 0 H, u (l,y) = p y ∧ u (r,y) = q y) ∧
  ∀ x ∈ Icc l r, u (x,0) = f x ∧ u (x,H) = g x

variable {l r H : ℝ} {p q f g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}

theorem stability (hl : 0 ≤ l) {M : ℝ} (hu : Harmonic l r H u) (hv : Harmonic l r H v)
    (hy : ∀ y ∈ Icc 0 H, |u (l,y)-v (l,y)| ≤ M ∧ |u (r,y)-v (r,y)| ≤ M)
    (hx : ∀ x ∈ Icc l r, |u (x,0)-v (x,0)| ≤ M ∧ |u (x,H)-v (x,H)| ≤ M)
    (z : ℝ × ℝ) (hz : z ∈ box l r H) : |u z-v z| ≤ M := by
  have e (s : ℝ) (hs : s ∈ Icc l r) (t : ℝ) (ht : t ∈ Icc 0 H)
      (h : s=l ∨ s=r ∨ t=0 ∨ t=H) : |u (s,t)-v (s,t)| ≤ 0*s+M := by
    rw [zero_mul,zero_add]
    rcases h with rfl|rfl|rfl|rfl
    · exact (hy t ht).1
    · exact (hy t ht).2
    · exact (hx s hs).1
    · exact (hx s hs).2
  simpa only [zero_mul,zero_add] using compare_abs hl (DDM.Alternating.difference hu hv)
    0 M e hz.1 hz.2

theorem unique (hl : 0 ≤ l) (hu : Solves l r H p q f g u) (hv : Solves l r H p q f g v) :
    EqOn u v (box l r H) := by
  intro z hz
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine stability hl hu.1 hv.1 ?_ ?_ z hz
  · intro y hy
    simp only [(hu.2.1 y hy).1,(hu.2.1 y hy).2,(hv.2.1 y hy).1,(hv.2.1 y hy).2,
      sub_self,abs_zero,le_refl,and_self]
  · intro x hx
    simp only [(hu.2.2 x hx).1,(hu.2.2 x hx).2,(hv.2.2 x hx).1,(hv.2.2 x hx).2,
      sub_self,abs_zero,le_refl,and_self]

theorem exists_solution (hl : 0 ≤ l) (hr : l < r) (hh : 0 < H)
    (d : Data l r H p q f g) : ∃ u, Solves l r H p q f g u := by
  let δ (n : ℕ) := (1:ℝ)/(n+1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have work (n : ℕ) : ∃ F, Near l r H p q f g (δ n) F :=
    prepare hr hh (by unfold δ; positivity) d
  choose F hF using work
  have c : UniformCauchySeqOn (fun n => val (F n)) atTop (box l r H) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨N, ?_⟩
    intro m hm n hn z hz
    have pair {x y t : ℝ} (a : |x-t| < δ m) (b : |y-t| < δ n) :
        |x-y| ≤ δ m + δ n := by
      exact (abs_sub_le x t y).trans (add_le_add a.le (by rw [abs_sub_comm t]; exact b.le))
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))
    refine stability hl (entire (hF m).1 l r H) (entire (hF n).1 l r H) ?_ ?_ z hz
    · intro y hy
      exact ⟨pair ((hF m).2.1 y hy).1 ((hF n).2.1 y hy).1,
        pair ((hF m).2.1 y hy).2 ((hF n).2.1 y hy).2⟩
    · intro x hx
      exact ⟨pair ((hF m).2.2 x hx).1 ((hF n).2.2 x hx).1,
        pair ((hF m).2.2 x hx).2 ((hF n).2.2 x hx).2⟩
  obtain ⟨u,hu⟩ := complete_on c
  have boundary (z : ℝ × ℝ) (hz : z ∈ box l r H) (t : ℝ)
      (he : ∀ n, |val (F n) z-t| < δ n) : u z = t := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact le_of_tendsto_of_tendsto ((hu.tendsto_at hz).sub_const t).abs ht
      (Eventually.of_forall fun n => (he n).le)
  refine ⟨u,Interior.limit (fun n => (hF n).1) hu,fun y hy => ?_,fun x hx => ?_⟩
  · exact ⟨boundary (l,y) ⟨⟨le_rfl,hr.le⟩,hy⟩ (p y) fun n => ((hF n).2.1 y hy).1,
      boundary (r,y) ⟨⟨hr.le,le_rfl⟩,hy⟩ (q y) fun n => ((hF n).2.1 y hy).2⟩
  · exact ⟨boundary (x,0) ⟨hx,⟨le_rfl,hh.le⟩⟩ (f x) fun n => ((hF n).2.2 x hx).1,
      boundary (x,H) ⟨hx,⟨hh.le,le_rfl⟩⟩ (g x) fun n => ((hF n).2.2 x hx).2⟩

theorem well_posed (hl : 0 ≤ l) (hr : l < r) (hh : 0 < H) (d : Data l r H p q f g) :
    ∃ u, Solves l r H p q f g u ∧ ∀ v, Solves l r H p q f g v → EqOn v u (box l r H) := by
  obtain ⟨u,hu⟩ := exists_solution hl hr hh d
  exact ⟨u,hu,fun _ hv => unique hl hv hu⟩


theorem trace (hu : ContinuousOn u (box l r H)) {x : ℝ} (hx : x ∈ Icc l r) :
    ContinuousOn (fun y => u (x,y)) (Icc 0 H) :=
  hu.comp (show ContinuousOn (fun y => (x,y)) _ by fun_prop) (fun _ hy => ⟨hx,hy⟩)

theorem data_of_continuous (hr : l ≤ r) (hh : 0 ≤ H) (hu : ContinuousOn u (box l r H)) :
    Data l r H (fun y => u (l,y)) (fun y => u (r,y)) (fun x => u (x,0)) (fun x => u (x,H)) := by
  have row {y} (hy : y ∈ Icc 0 H) : ContinuousOn (fun x => u (x,y)) (Icc l r) :=
    hu.comp (show ContinuousOn (fun x => (x,y)) _ by fun_prop) (fun _ hx => ⟨hx,hy⟩)
  exact ⟨trace hu (left_mem_Icc.mpr hr), trace hu (right_mem_Icc.mpr hr),
    row (left_mem_Icc.mpr hh), row (right_mem_Icc.mpr hh), rfl,rfl,rfl,rfl⟩

theorem uniform_limit (hl : 0 ≤ l) (hr : l < r) (hh : 0 < H)
    {U : ℕ → ℝ × ℝ → ℝ} (hU : ∀ n, Harmonic l r H (U n))
    (h : TendstoUniformlyOn U u atTop (box l r H)) : Harmonic l r H u := by
  have cu := h.continuousOn (Eventually.frequently (Eventually.of_forall fun n => (hU n).1))
  obtain ⟨v,hv⟩ := exists_solution hl hr hh (data_of_continuous hr.le hh.le cu)
  have t : TendstoUniformlyOn U v atTop (box l r H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2) (half_pos he)] with n hn z hz
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ (half_lt_self he)
    refine stability hl hv.1 (hU n) ?_ ?_ z hz
    · intro y hy
      rw [(hv.2.1 y hy).1,(hv.2.1 y hy).2,← Real.dist_eq,← Real.dist_eq]
      exact ⟨(hn (l,y) ⟨left_mem_Icc.mpr hr.le,hy⟩).le,(hn (r,y) ⟨right_mem_Icc.mpr hr.le,hy⟩).le⟩
    · intro x hx
      rw [(hv.2.2 x hx).1,(hv.2.2 x hx).2,← Real.dist_eq,← Real.dist_eq]
      exact ⟨(hn (x,0) ⟨hx,left_mem_Icc.mpr hh.le⟩).le,(hn (x,H) ⟨hx,right_mem_Icc.mpr hh.le⟩).le⟩
  have e : EqOn u v (box l r H) :=
    fun _ hz => tendsto_nhds_unique (h.tendsto_at hz) (t.tendsto_at hz)
  refine ⟨cu,fun x hx y hy => ?_⟩
  have rx := Icc_mem_nhds hx.1 hx.2
  have ry := Icc_mem_nhds hy.1 hy.2
  obtain ⟨a,⟨d,hd,pd⟩,⟨j,hj,pj⟩⟩ := hv.1.2 x hx y hy
  refine ⟨a,⟨d,?_,pd⟩,⟨j,?_,pj⟩⟩
  · have he : ∀ᶠ s in 𝓝 x, u (s,y) = v (s,y) := by
      filter_upwards [rx] with s hs
      exact e (show (s,y) ∈ box l r H from ⟨hs,mem_of_mem_nhds ry⟩)
    filter_upwards [hd,eventually_eventually_nhds.mpr he] with s hs hse
    exact hs.congr_of_eventuallyEq hse
  · have he : ∀ᶠ s in 𝓝 y, u (x,s) = v (x,s) := by
      filter_upwards [ry] with s hs
      exact e (show (x,s) ∈ box l r H from ⟨mem_of_mem_nhds rx,hs⟩)
    filter_upwards [hj,eventually_eventually_nhds.mpr he] with s hs hse
    exact hs.congr_of_eventuallyEq hse

end DDM.Dirichlet
