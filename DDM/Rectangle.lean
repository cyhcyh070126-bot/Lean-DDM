module

public import DDM.Dirichlet

@[expose] public section
/-! Alternating Schwarz with arbitrary continuous compatible outer data.
Input t is an initial Dirichlet trace, not an orbit or a reference solution. -/
open Set Filter Topology DDM.Maximum DDM.Boundary DDM.Dirichlet DDM.Strips
noncomputable section
namespace DDM.Rectangle

def Valid (H x : ℝ) (f g t : ℝ → ℝ) : Prop :=
  ContinuousOn t (Icc 0 H) ∧ t 0 = f x ∧ t H = g x

def Run (L a b H : ℝ) (p q f g t : ℝ → ℝ) (U V : ℕ → ℝ × ℝ → ℝ) : Prop :=
  Solves 0 a H p t f g (U 0) ∧ ∀ n : ℕ,
    Solves b L H (fun y => U n (b,y)) q f g (V n) ∧
    Solves 0 a H p (fun y => V n (a,y)) f g (U (n+1))

variable {a b L H l r x : ℝ} {p q f g t : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
variable {U V : ℕ → ℝ × ℝ → ℝ}

theorem valid_trace (s : Solves l r H p q f g u) (hx : x ∈ Icc l r) :
    Valid H x f g (fun y => u (x,y)) :=
  ⟨Dirichlet.trace s.1.1 hx,s.2.2 x hx⟩

theorem generate (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (d : Data 0 L H p q f g) (ht : Valid H a f g t) :
    ∃ U V, Run L a b H p q f g t U V := by
  let T := {z : ℝ → ℝ // Valid H a f g z}
  obtain ⟨cp,cq,cf,cg,p0,pH,q0,qH⟩ := d
  have left : Icc 0 a ⊆ Icc 0 L := Icc_subset_Icc_right ha.le
  have right : Icc b L ⊆ Icc 0 L := Icc_subset_Icc_left hb.le
  have one (s : T) : ∃ w, Solves 0 a H p s.val f g w :=
    exists_solution le_rfl (hb.trans hba) hh
      ⟨cp,s.property.1,cf.mono left,cg.mono left,p0,pH,s.property.2⟩
  choose A hA using one
  have two (s : T) : ∃ w, Solves b L H (fun y => A s (b,y)) q f g w := by
    have v := valid_trace (hA s) (show b ∈ Icc 0 a from ⟨hb.le,hba.le⟩)
    exact exists_solution hb.le (hba.trans ha) hh
      ⟨v.1,cq,cf.mono right,cg.mono right,v.2.1,v.2.2,q0,qH⟩
  choose B hB using two
  let next (s : T) : T := ⟨fun y => B s (a,y),valid_trace (hB s) ⟨hba.le,ha.le⟩⟩
  let S (n : ℕ) := next^[n] (⟨t,ht⟩ : T)
  refine ⟨fun n => A (S n),fun n => B (S n),hA (S 0),fun n => ⟨hB (S n),?_⟩⟩
  have e : S (n+1) = next (S n) := Function.iterate_succ_apply' _ _ _
  dsimp only
  rw [e]
  exact hA (next (S n))

theorem left_data (h : Run L a b H p q f g t U V) (n : ℕ) :
    Harmonic 0 a H (U n) ∧ (∀ y ∈ Icc 0 H, U n (0,y) = p y) ∧
    ∀ s ∈ Icc 0 a, U n (s,0) = f s ∧ U n (s,H) = g s := by
  have aux {w t} (d : Solves 0 a H p t f g w) :
      Harmonic 0 a H w ∧ (∀ y ∈ Icc 0 H, w (0,y) = p y) ∧
      ∀ s ∈ Icc 0 a, w (s,0) = f s ∧ w (s,H) = g s :=
    ⟨d.1, fun y hy => (d.2.1 y hy).1, d.2.2⟩
  cases n with
  | zero => exact aux h.1
  | succ n => exact aux (h.2 n).2

theorem exchange (hb : 0 < b) (ha : a < L)
    (h : Run L a b H p q f g t U V) (hu : Solves 0 L H p q f g u) :
    Exchange L a b H (fun n z => U n z-u z) (fun n z => V n z-u z) := by
  intro n
  obtain ⟨A,P,E⟩ := left_data h n
  obtain ⟨⟨B,Q,F⟩,R⟩ := h.2 n
  have s := DDM.Alternating.narrower hu.1 le_rfl ha.le
  have v := DDM.Alternating.narrower hu.1 hb.le le_rfl
  refine ⟨⟨DDM.Alternating.difference A s,?_⟩,⟨DDM.Alternating.difference B v,?_⟩,?_⟩
  · intro x hx
    have w := hu.2.2 x ⟨hx.1,hx.2.trans ha.le⟩
    dsimp only
    rw [(E x hx).1,(E x hx).2,w.1,w.2,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  · intro x hx
    have w := hu.2.2 x ⟨hb.le.trans hx.1,hx.2⟩
    dsimp only
    rw [(F x hx).1,(F x hx).2,w.1,w.2,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  · intro y hy
    dsimp only
    rw [P y hy,(Q y hy).2,(hu.2.1 y hy).1,(hu.2.1 y hy).2,(Q y hy).1,
      (R.2.1 y hy).2,sub_self,sub_self]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem to_uniform {W : ℕ → ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (h : TendstoUniformlyOn (fun n z => W n z - u z) (fun _ => 0) atTop D) :
    TendstoUniformlyOn W u atTop D := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he] with n hn z hz
  rw [dist_comm]
  simpa only [Real.dist_eq, zero_sub, abs_neg] using hn z hz

theorem end_to_end (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (d : Data 0 L H p q f g) (ht : Valid H a f g t) :
    (∃ U V, Run L a b H p q f g t U V) ∧
    ∃ u, Solves 0 L H p q f g u ∧
      (∀ v, Solves 0 L H p q f g v → EqOn v u (box 0 L H)) ∧
      ∃ y ∈ Icc 0 H, (∀ s ∈ Icc 0 H, |t s-u (a,s)| ≤ |t y-u (a,y)|) ∧
      ∀ U V, Run L a b H p q f g t U V →
        TendstoUniformlyOn U u atTop (box 0 a H) ∧
        TendstoUniformlyOn V u atTop (box b L H) ∧
        ∀ n : ℕ,
          (∀ z ∈ box 0 a H, |U n z-u z| ≤ |t y-u (a,y)| * FEMNO.overlapFactor L a b ^ n) ∧
          (∀ z ∈ box b L H, |V n z-u z| ≤ |t y-u (a,y)| * FEMNO.overlapFactor L a b ^ n) := by
  refine ⟨generate hb hba ha hh d ht,?_⟩
  obtain ⟨u,hu,huniq⟩ := well_posed le_rfl ((hb.trans hba).trans ha) hh d
  have ct := Dirichlet.trace hu.1.1 (show a ∈ Icc 0 L from ⟨(hb.trans hba).le,ha.le⟩)
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hh.le)
    (ht.1.sub ct).abs
  refine ⟨u,hu,huniq,y,hy,fun _ hs => hmax hs,fun U V run => ?_⟩
  have h := exchange hb ha run hu
  have start (s : ℝ) (hs : s ∈ Icc 0 H) :
      |U 0 (a,s) - u (a,s)| ≤ |t y-u (a,y)| := by
    rw [(run.1.2.1 s hs).2]
    exact hmax hs
  have k := uniform_zero hb hba ha h (abs_nonneg _) start
  exact ⟨to_uniform k.1,to_uniform k.2,both hb hba ha h (abs_nonneg _) start⟩

/-- Strengthen the original gluing conclusion without assuming any differentiability
of the limits or interchanging differentiation and uniform convergence. -/
theorem harmonic_glue (hb : 0 < b) (hba : b < a) (ha : a < L) (hh : 0 < H)
    (h : DDM.Alternating.Alternates L a b H U V) :
    ∃ u v, TendstoUniformlyOn U u atTop (box 0 a H) ∧
      TendstoUniformlyOn V v atTop (box b L H) ∧ Harmonic 0 a H u ∧
      Harmonic b L H v ∧ EqOn u v (box b a H) := by
  obtain ⟨u,v,hU,hV,_,_,eq⟩ := DDM.Alternating.glue hb hba ha hh h
  exact ⟨u,v,hU,hV,uniform_limit le_rfl (hb.trans hba) hh (fun n => (h n).1) hU,
    uniform_limit hb.le (hba.trans ha) hh (fun n => (h n).2.1) hV,eq⟩

end DDM.Rectangle
