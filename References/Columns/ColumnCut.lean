import Lean
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/- Componentwise finite-horizon minimax reconstruction.
   See ColumnCut.md for the discretization and the source comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace ColumnCut
open Finset
open scoped Classical

variable {I : Type} {a b m n : ℕ}
abbrev Field (I : Type) := I → ℝ
def legal (a b m : ℕ) : Prop := b ≤ m ∧ m < a

def join (c : I → ℕ) (m : ℕ) (L R : Field I) : Field I :=
  fun i => if c i ≤ m then L i else R i

variable [Fintype I]

def marked (c : I → ℕ) (a : ℕ) (L R : Field I) :=
  univ.filter fun i => c i < a ∧ ∀ j, c j ≤ c i → L j < R i

def choose (c : I → ℕ) (a b : ℕ) (L R : Field I) :=
  max b ((marked c a L R).sup c)

variable (c : I → ℕ) (L R : Field I)

theorem admissible (h : b < a) : legal a b (choose c a b L R) := by
  refine ⟨le_max_left _ _, ?_⟩
  have ha : (marked c a L R).sup c ≤ a - 1 := by
    exact Finset.sup_le fun i hi => Nat.le_sub_one_of_lt (mem_filter.mp hi).2.1
  unfold choose
  omega

theorem transfer {v : ℝ} (hm : legal a b m) (hv : ∀ i, join c m L R i ≤ v) :
    ∀ i, join c (choose c a b L R) L R i ≤ v := by
  intro i
  unfold join at *
  split
  next hi =>
    by_contra! hbad
    have hmi : m < c i := by
      by_contra! hc
      exact hbad.not_ge (by simpa [hc] using hv i)
    have hs : (marked c a L R).sup c ≤ c i - 1 := by
      apply Finset.sup_le
      intro j hj
      apply Nat.le_sub_one_of_lt
      by_contra! hij
      have hnj := hmi.trans_le hij
      have hr : R j ≤ v := by simpa [hnj.not_ge] using hv j
      exact hbad.not_ge (((mem_filter.mp hj).2.2 i hij).le.trans hr)
    unfold choose at hi
    have := hm.1
    omega
  next hi =>
    by_contra! hbad
    have him : c i ≤ m := by
      by_contra hc
      exact hbad.not_ge (by simpa [hc] using hv i)
    have flag : i ∈ marked c a L R := by
      refine mem_filter.mpr ⟨mem_univ _, him.trans_lt hm.2, ?_⟩
      intro j hj
      have h := hj.trans him
      exact lt_of_le_of_lt (by simpa [h] using hv j) hbad
    exact hi ((Finset.le_sup (f := c) flag).trans (le_max_right _ _))

variable [Nonempty I]

def peak (u : Field I) : ℝ := univ.sup' univ_nonempty u

theorem peak_le (u : Field I) (v : ℝ) : peak u ≤ v ↔ ∀ i, u i ≤ v := by
  simp [peak, Finset.sup'_le_iff]

def cost (c : I → ℕ) (L R : Field I) (m : ℕ) := peak (join c m L R)

theorem minimizes (h : b < a) :
    IsLeast {v : ℝ | ∃ m, legal a b m ∧ cost c L R m = v}
      (cost c L R (choose c a b L R)) := by
  refine ⟨⟨_,admissible c L R h,rfl⟩, ?_⟩
  rintro v ⟨m,hm,rfl⟩
  exact (peak_le _ _).mpr (transfer c L R hm ((peak_le _ _).mp le_rfl))

theorem all_cuts (hm : legal a b m) :
    let v := cost c L R (choose c a b L R)
    cost c L R m = v ↔
      (∀ i, v < R i → c i ≤ m) ∧ (∀ i, v < L i → m < c i) := by
  intro v
  have hlow : v ≤ cost c L R m := (minimizes c L R (hm.1.trans_lt hm.2)).2 ⟨m,hm,rfl⟩
  rw [le_antisymm_iff, and_iff_left hlow]
  unfold cost
  rw [peak_le]
  unfold join
  constructor
  · intro ht
    constructor
    · intro i hi
      by_contra hc
      exact hi.not_ge (by simpa [hc] using ht i)
    · intro i hi
      by_contra! hc
      exact hi.not_ge (by simpa [hc] using ht i)
  · rintro ⟨hr,hl⟩ i
    split
    next hc => exact le_of_not_gt fun h => (hl i h).not_ge hc
    next hc => exact le_of_not_gt fun h => hc (hr i h)

abbrev MapOn (I : Type) := Field I → Field I

def uses (c : I → ℕ) (a : ℕ) (P : MapOn I) :=
  ∀ u v : Field I, (∀ i, c i = a → u i = v i) → P u = P v

def sweep (c : I → ℕ) (m : ℕ) (P Q : MapOn I) (u : Field I) :=
  join c m (P u) (Q u)

variable {c} {P Q : MapOn I} {lo hi : Field I} (z : Field I)

omit [Fintype I] [Nonempty I] in
theorem two_sweeps (hm : legal a b m) (hp : uses c a P) (hq : uses c b Q)
    (u : Field I) :
    sweep c m P Q (sweep c m P Q u) = join c m (P (Q u)) (Q (P u)) := by
  have h1 : P (sweep c m P Q u) = P (Q u) := by
    apply hp
    intro i h
    simp [sweep, join, h, hm.2.not_ge]
  have h2 : Q (sweep c m P Q u) = Q (P u) := by
    apply hq
    intro i h
    simp [sweep, join, h, hm.1]
  exact congrArg₂ (join c m) h1 h2

def corners (z lo hi : Field I) (F : MapOn I) : Field I :=
  fun i => max (z i - F lo i) (F hi i - z i)

def errors (z lo hi : Field I) (c : I → ℕ) (P Q : MapOn I) (m : ℕ) : Set ℝ :=
  {r | ∃ u : Field I, lo ≤ u ∧ u ≤ hi ∧ ∃ i,
    |sweep c m P Q (sweep c m P Q u) i - z i| = r}

theorem box_bound (hl : lo ≤ hi) (hm : legal a b m) (hp : uses c a P)
    (hq : uses c b Q) (mp : Monotone P) (mq : Monotone Q) (v : ℝ) :
    v ∈ upperBounds (errors z lo hi c P Q m) ↔
    cost c (corners z lo hi (P ∘ Q)) (corners z lo hi (Q ∘ P)) m ≤ v := by
  let F : MapOn I := fun u => join c m (P (Q u)) (Q (P u))
  have mf : Monotone F := by
    intro u w h i
    unfold F join
    split
    · exact mp (mq h) i
    · exact mq (mp h) i
  have hj : join c m (corners z lo hi (P ∘ Q)) (corners z lo hi (Q ∘ P))
      = corners z lo hi F := by
    funext i
    by_cases h : c i ≤ m <;> simp [corners, F, join, h]
  rw [cost, hj, peak_le]
  constructor
  · intro hub i
    have h : ∀ u, lo ≤ u → u ≤ hi → |F u i - z i| ≤ v := by
      intro u hu hw
      apply hub
      exact ⟨u,hu,hw,i,by rw [two_sweeps hm hp hq]⟩
    exact max_le (by linarith only [(abs_le.mp (h lo le_rfl hl)).1])
      (by linarith only [(abs_le.mp (h hi hl le_rfl)).2])
  · rintro h r ⟨u,hu,hw,i,rfl⟩
    rw [two_sweeps hm hp hq]
    change |F u i - z i| ≤ v
    obtain ⟨h1,h2⟩ := max_le_iff.mp (h i)
    exact abs_le.mpr ⟨by linarith only [h1,mf hu i],by linarith only [h2,mf hw i]⟩


theorem attained (hl : lo ≤ hi) (hm : legal a b m) (hp : uses c a P)
    (hq : uses c b Q) (mp : Monotone P) (mq : Monotone Q) :
    IsGreatest (errors z lo hi c P Q m)
      (cost c (corners z lo hi (P ∘ Q)) (corners z lo hi (Q ∘ P)) m) := by
  let F := fun u => sweep c m P Q (sweep c m P Q u)
  let C := cost c (corners z lo hi (P ∘ Q)) (corners z lo hi (Q ∘ P)) m
  have he : C = peak (corners z lo hi F) := by
    unfold C cost
    congr 1
    funext i
    by_cases h : c i ≤ m <;> simp [corners,F,two_sweeps hm hp hq,join,h]
  have hu : C ∈ upperBounds (errors z lo hi c P Q m) :=
    (box_bound z hl hm hp hq mp mq _).mpr le_rfl
  refine ⟨?_,hu⟩
  obtain ⟨i,_,hi'⟩ := univ.exists_mem_eq_sup' univ_nonempty (corners z lo hi F)
  have hc : C = max (z i - F lo i) (F hi i - z i) := he.trans hi'
  rcases le_total (z i - F lo i) (F hi i - z i) with h|h
  · have mem : |F hi i - z i| ∈ errors z lo hi c P Q m := ⟨hi,hl,le_rfl,i,rfl⟩
    have eq : |F hi i - z i| = C :=
      le_antisymm (hu mem) ((hc.trans (max_eq_right h)).le.trans (le_abs_self _))
    rw [eq] at mem
    exact mem
  · have mem : |F lo i - z i| ∈ errors z lo hi c P Q m := ⟨lo,le_rfl,hl,i,rfl⟩
    have eq : |F lo i - z i| = C := by
      apply le_antisymm (hu mem)
      rw [hc,max_eq_left h,abs_sub_comm]
      exact le_abs_self _
    rw [eq] at mem
    exact mem

theorem optimal_box (hl : lo ≤ hi) (hab : b < a) (hp : uses c a P)
    (hq : uses c b Q) (mp : Monotone P) (mq : Monotone Q) :
    let U := corners z lo hi (P ∘ Q)
    let V := corners z lo hi (Q ∘ P)
    let k := choose c a b U V
    legal a b k ∧ IsLeast {v | ∃ m, legal a b m ∧ v ∈ upperBounds (errors z lo hi c P Q m)}
      (cost c U V k) ∧ IsLUB (errors z lo hi c P Q k) (cost c U V k) := by
  intro U V k
  have hk : legal a b k := admissible c U V hab
  have e := box_bound z hl hk hp hq mp mq
  have hu : cost c U V k ∈ upperBounds (errors z lo hi c P Q k) := (e _).mpr le_rfl
  refine ⟨hk, ⟨⟨k,hk,hu⟩, ?_⟩, hu, fun v hv => (e v).mp hv⟩
  rintro v ⟨m,hm,hv⟩
  exact le_trans ((minimizes c U V hab).2 ⟨m,hm,rfl⟩)
    ((box_bound z hl hm hp hq mp mq v).mp hv)

/- A comparison principle for a grounded weighted graph.
   The rank witnesses a path to a positive diagonal leak from every node. -/
structure Network (I : Type) where
  w : I → I → ℝ
  pin : Field I
  react : I → ℝ → ℝ
  rank : I → ℕ
  nonneg : ∀ i j, 0 ≤ w i j
  ground : ∀ i, 0 ≤ pin i
  sense : ∀ i, Monotone (react i)
  path : ∀ i, 0 < pin i ∨ ∃ j, 0 < w i j ∧ rank j < rank i

def residual (G : Network I) (u : Field I) (i : I) : ℝ :=
  G.pin i * u i + G.react i (u i) + ∑ j, G.w i j * (u i - u j)

theorem compare (G : Network I) {u v : Field I}
    (h : residual G u ≤ residual G v) : u ≤ v := by
  intro p
  by_contra! hp
  let d : I → ℝ := fun i => u i - v i
  obtain ⟨k,_,hk⟩ := univ.exists_max_image d univ_nonempty
  let S := univ.filter fun i => d i = d k
  have hsk : k ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨i,hi,hr⟩ := S.exists_min_image G.rank ⟨k,hsk⟩
  have eq : d i = d k := (mem_filter.mp hi).2
  have greatest (j : I) : d j ≤ d i := (hk j (mem_univ j)).trans eq.ge
  have hpos : v i < u i := sub_pos.mp ((sub_pos.mpr hp).trans_le (greatest p))
  have hh : G.react i (v i) ≤ G.react i (u i) := G.sense i hpos.le
  have he (j : I) (_ : j ∈ (univ : Finset I)) :
      G.w i j * (v i - v j) ≤ G.w i j * (u i - u j) :=
    mul_le_mul_of_nonneg_left (by have := greatest j; unfold d at this; linarith only [this])
      (G.nonneg i j)
  apply (h i).not_gt
  unfold residual
  rcases G.path i with hpin | ⟨j,hw,hj⟩
  · exact add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hpos hpin) hh) (sum_le_sum he)
  · have hstrict : d j < d i := by
      refine lt_of_le_of_ne (greatest j) ?_
      intro heq
      exact hj.not_ge (hr j (mem_filter.mpr ⟨mem_univ j,heq.trans eq⟩))
    apply add_lt_add_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hpos.le (G.ground i)) hh)
    refine sum_lt_sum he ⟨j,mem_univ _,mul_lt_mul_of_pos_left ?_ hw⟩
    unfold d at hstrict
    linarith only [hstrict]

theorem unique (G : Network I) {u v : Field I} (h : residual G u = residual G v) :
    u = v := le_antisymm (compare G h.le) (compare G h.ge)

def exactSolve (G : Network I) (load solve : MapOn I) :=
  ∀ u, residual G (solve u) = load u

theorem solve_mono {G : Network I} {load : MapOn I}
    (he : exactSolve G load P) (hm : Monotone load) : Monotone P := by
  intro u v huv
  apply compare G
  rw [he,he]
  exact hm huv

theorem solve_uses {G : Network I} {load : MapOn I}
    (he : exactSolve G load P) (ht : uses c a load) : uses c a P := by
  intro u v huv
  apply unique G
  rw [he,he]
  exact ht u v huv


theorem cubic_mono {γ : ℝ} (hg : 0 ≤ γ) :
    Monotone fun t : ℝ => γ * t ^ 3 := by
  intro u v h
  apply mul_le_mul_of_nonneg_left _ hg
  have hq : 0 ≤ u^2 + u*v + v^2 := by
    linarith [sq_nonneg u,sq_nonneg v,sq_nonneg (u+v)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hq]

def loadAt (f : Field I) (W : I → I → ℝ) (u : Field I) : Field I :=
  fun i => f i + ∑ j, W i j * u j

omit [Nonempty I] in
theorem load_properties (f : Field I) (W : I → I → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (ht : ∀ i j, W i j ≠ 0 → c j = a) :
    Monotone (loadAt f W) ∧ uses c a (loadAt f W) := by
  constructor
  · intro u v h i
    exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw i j))
  · intro u v h
    funext i
    unfold loadAt
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases e : W i j = 0
    · simp [e]
    · rw [h j (ht i j e)]


omit [Nonempty I] in
theorem off_site (G : Network I) {u v : Field I} (h : u ≤ v)
    (i : I) (e : u i = v i) : residual G v i ≤ residual G u i := by
  unfold residual
  rw [e]
  exact add_le_add le_rfl (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left (h j) _) (G.nonneg i j))

omit [Nonempty I] in
theorem regular (G : Network I) (hc : ∀ i, Continuous (G.react i)) (i : I) :
    Continuous fun u => residual G u i := by
  unfold residual
  exact ((continuous_const.mul (continuous_apply i)).add
    ((hc i).comp (continuous_apply i))).add (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))

theorem between (G : Network I) (hc : ∀ i, Continuous (G.react i)) (f l u : Field I)
    (low : residual G l ≤ f) (high : f ≤ residual G u) :
    ∃! v, residual G v = f := by
  classical
  let S := Set.Icc l u ∩ {v : Field I | residual G v ≤ f}
  have compact : IsCompact S := by
    apply isCompact_Icc.inter_right
    exact isClosed_le (continuous_pi (regular G hc)) continuous_const
  have mem : l ∈ S := ⟨⟨le_rfl,compare G (low.trans high)⟩,low⟩
  have ct : Continuous fun v : Field I => ∑ i, v i :=
    continuous_finsetSum univ fun i _ => continuous_apply i
  obtain ⟨v,hv,hmax⟩ := compact.exists_isMaxOn ⟨l,mem⟩ ct.continuousOn
  have eq : residual G v = f := by
    funext i
    have hl : residual G v ≤ f := hv.2
    apply le_antisymm (hl i)
    by_contra! hlt
    have hvi : v i < u i := by
      refine lt_of_le_of_ne (hv.1.2 i) ?_
      intro e
      exact hlt.not_ge ((high i).trans (off_site G hv.1.2 i e))
    let w : ℝ → Field I := fun t => Function.update v i t
    have hw : Continuous w := continuous_const.update i continuous_id
    have he : ∀ᶠ t in nhdsWithin (v i) (Set.Ioi (v i)), residual G (w t) i < f i :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (((regular G hc i).comp hw).continuousAt.eventually_lt continuousAt_const
          (by simpa [w] using hlt))
    have he' : ∀ᶠ t in nhdsWithin (v i) (Set.Ioi (v i)), t < u i :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (continuousAt_id.eventually_lt continuousAt_const hvi)
    have hi' : ∀ᶠ t in nhdsWithin (v i) (Set.Ioi (v i)), v i < t := self_mem_nhdsWithin
    obtain ⟨t,ht,htu,htv⟩ := (he.and (he'.and hi')).exists
    have hwt : v ≤ w t := by
      intro j
      by_cases e : j = i
      · subst j; simpa [w] using htv.le
      · simp [w,e]
    have hn : w t ∈ S := by
      refine ⟨⟨hv.1.1.trans hwt,?_⟩,?_⟩
      · intro j
        by_cases e : j = i
        · subst j; simpa [w] using htu.le
        · simpa [w,e] using hv.1.2 j
      · intro j
        by_cases e : j = i
        · subst j; exact ht.le
        · exact (off_site G hwt j (by simp [w,e])).trans (hl j)
    exact (hmax hn).not_gt (sum_lt_sum (fun j _ => hwt j)
      ⟨i,mem_univ i,by simpa [w] using htv⟩)
  exact ⟨v,eq,fun v' hv' => unique G (hv'.trans eq.symm)⟩

theorem homogeneous (G : Network I) (hc : ∀ i, Continuous (G.react i))
    (hz : ∀ i, G.react i 0 = 0) (W : I → I → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (fit : ∀ i, ∑ j, W i j ≤ G.pin i) :
    ∃ P, exactSolve G (loadAt 0 W) P := by
  have exists_one (u : Field I) : ∃ v, residual G v = loadAt 0 W u := by
    let t := peak (fun i => |u i|)
    have he : ∀ i, |u i| ≤ t := (peak_le _ _).mp le_rfl
    obtain ⟨k⟩ := ‹Nonempty I›
    have ht := (abs_nonneg _).trans (he k)
    apply (between G hc _ (fun _ => -t) (fun _ => t) ?_ ?_).exists
    · intro i
      have h := G.sense i (neg_nonpos.mpr ht)
      rw [hz] at h
      have h1 := mul_le_mul_of_nonpos_right (fit i) (neg_nonpos.mpr ht)
      rw [Finset.sum_mul] at h1
      have h2 := Finset.sum_le_sum (s := univ) fun j _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (he j)).1 (hw i j)
      simp only [residual, loadAt, sub_self, mul_zero, sum_const_zero, Pi.zero_apply, zero_add]
      linarith only [h,h1,h2]
    · intro i
      have h := G.sense i ht
      rw [hz] at h
      have h1 := mul_le_mul_of_nonneg_right (fit i) ht
      rw [Finset.sum_mul] at h1
      have h2 := Finset.sum_le_sum (s := univ) fun j _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (he j)).2 (hw i j)
      simp only [residual, loadAt, sub_self, mul_zero, sum_const_zero, Pi.zero_apply, zero_add]
      linarith only [h,h1,h2]
  exact ⟨fun u => (exists_one u).choose,fun u => (exists_one u).choose_spec⟩

/- Rectangular grids. Rows and columns can carry different coefficients.
   A local system can be extended by pinned dummy rows off its patch. -/
abbrev Grid (x y : ℕ) := Fin x × Fin y
def column {x y : ℕ} (i : Grid x y) : ℕ := i.1.val

theorem rectangle {x y : ℕ} [NeZero x] [NeZero y]
    (A B : Network (Grid x y)) {p q f g : MapOn (Grid x y)}
    (ep : exactSolve A f p) (eq : exactSolve B g q)
    (mf : Monotone f) (mg : Monotone g) (tf : uses column a f) (tg : uses column b g)
    (ref l u : Field (Grid x y)) (hl : l ≤ u) (hab : b < a) :
    let U := corners ref l u (p ∘ q)
    let V := corners ref l u (q ∘ p)
    let k := choose column a b U V
    legal a b k ∧ IsLeast {v | ∃ m, legal a b m ∧ v ∈ upperBounds (errors ref l u column p q m)}
      (cost column U V k) ∧ IsLUB (errors ref l u column p q k) (cost column U V k) :=
  optimal_box ref hl hab (solve_uses ep tf) (solve_uses eq tg) (solve_mono ep mf) (solve_mono eq mg)


/- Existence of the subdomain solution maps and optimality in the same theorem. -/
structure DirichletData {I : Type} [Fintype I] (G : Network I)
    (c : I → ℕ) (a : ℕ) (W : I → I → ℝ) : Prop where
  cont : ∀ i, Continuous (G.react i)
  zero : ∀ i, G.react i 0 = 0
  weights : ∀ i j, 0 ≤ W i j
  support : ∀ i j, W i j ≠ 0 → c j = a
  mass : ∀ i, ∑ j, W i j ≤ G.pin i

theorem grounded_cut {x y : ℕ} [NeZero x] [NeZero y]
    {A B : Network (Grid x y)} {W V : Grid x y → Grid x y → ℝ}
    (left : DirichletData A column a W) (right : DirichletData B column b V)
    (ref l u : Field (Grid x y)) (hl : l ≤ u) (hab : b < a) :
    ∃ p q, exactSolve A (loadAt 0 W) p ∧ exactSolve B (loadAt 0 V) q ∧
      let U := corners ref l u (p ∘ q)
      let R := corners ref l u (q ∘ p)
      let k := choose column a b U R
      legal a b k ∧ IsLeast {v | ∃ m, legal a b m ∧ v ∈ upperBounds (errors ref l u column p q m)}
        (cost column U R k) ∧
      ∀ m, legal a b m → IsGreatest (errors ref l u column p q m) (cost column U R m) := by
  obtain ⟨p,pe⟩ := homogeneous A left.cont left.zero W left.weights left.mass
  obtain ⟨q,qe⟩ := homogeneous B right.cont right.zero V right.weights right.mass
  obtain ⟨pm,pt⟩ := load_properties 0 W left.weights left.support
  obtain ⟨qm,qt⟩ := load_properties 0 V right.weights right.support
  obtain ⟨leg,least,_⟩ := rectangle A B pe qe pm qm pt qt ref l u hl hab
  exact ⟨p,q,pe,qe,leg,least, fun _ hm =>
    attained ref hl hm (solve_uses pe pt) (solve_uses qe qt) (solve_mono pe pm) (solve_mono qe qm)⟩

theorem enclose {G : Network I} {load : MapOn I} (he : exactSolve G load P)
    (hm : Monotone load) {d e u l r : Field I} (hd : d ≤ u) (hu : u ≤ e)
    (hl : residual G l ≤ load d) (hr : load e ≤ residual G r) :
    l ≤ P u ∧ P u ≤ r := by
  constructor
  · apply compare G
    rw [he]
    exact hl.trans (hm hd)
  · apply compare G
    rw [he]
    exact (hm hu).trans hr

/- Corner propagation fails for signed couplings. -/
theorem signed_failure :
    let F := fun x y : ℝ => x - y
    F (-1) (-1) = 0 ∧ F 1 1 = 0 ∧ F 1 (-1) = 2 := by
  norm_num


/- With no monotonicity, exact sitewise suprema replace the two corners. -/
def samples (z lo hi : Field I) (F : MapOn I) (i : I) : Set ℝ :=
  {v | ∃ u, lo ≤ u ∧ u ≤ hi ∧ |F u i - z i| = v}

def radii (z lo hi : Field I) (F : MapOn I) : Field I :=
  fun i => sSup (samples z lo hi F i)

omit [Fintype I] [Nonempty I] in
theorem site_bound (hl : lo ≤ hi) {F : MapOn I} {i : I}
    (hb : BddAbove (samples z lo hi F i)) (v : ℝ) :
    radii z lo hi F i ≤ v ↔ ∀ u, lo ≤ u → u ≤ hi → |F u i - z i| ≤ v := by
  constructor
  · exact fun h u h1 h2 => (le_csSup hb (show |F u i - z i| ∈ samples z lo hi F i from
      ⟨u,h1,h2,rfl⟩)).trans h
  · intro h
    apply csSup_le (show (samples z lo hi F i).Nonempty from ⟨_,lo,le_rfl,hl,rfl⟩)
    rintro v' ⟨u,h1,h2,rfl⟩
    exact h u h1 h2

theorem arbitrary_bound (hl : lo ≤ hi) (hm : legal a b m) (hp : uses c a P)
    (hq : uses c b Q) (bp : ∀ i, BddAbove (samples z lo hi (P ∘ Q) i))
    (bq : ∀ i, BddAbove (samples z lo hi (Q ∘ P) i)) (v : ℝ) :
    v ∈ upperBounds (errors z lo hi c P Q m) ↔
    cost c (radii z lo hi (P ∘ Q)) (radii z lo hi (Q ∘ P)) m ≤ v := by
  rw [cost,peak_le]
  constructor
  · intro h i
    unfold join
    split
    next e =>
      apply (site_bound z hl (bp i) v).mpr
      intro u h1 h2
      apply h
      exact ⟨u,h1,h2,i,by simp [two_sweeps hm hp hq,join,e]⟩
    next e =>
      apply (site_bound z hl (bq i) v).mpr
      intro u h1 h2
      apply h
      exact ⟨u,h1,h2,i,by simp [two_sweeps hm hp hq,join,e]⟩
  · rintro h t ⟨u,h1,h2,i,rfl⟩
    rw [two_sweeps hm hp hq]
    have hh := h i
    unfold join at *
    split
    next e =>
      rw [ite_eq_left e] at hh
      exact (site_bound z hl (bp i) v).mp hh u h1 h2
    next e =>
      rw [ite_eq_right e] at hh
      exact (site_bound z hl (bq i) v).mp hh u h1 h2

theorem arbitrary_cut (hl : lo ≤ hi) (hab : b < a) (hp : uses c a P)
    (hq : uses c b Q) (bp : ∀ i, BddAbove (samples z lo hi (P ∘ Q) i))
    (bq : ∀ i, BddAbove (samples z lo hi (Q ∘ P) i)) :
    let U := radii z lo hi (P ∘ Q)
    let V := radii z lo hi (Q ∘ P)
    let k := choose c a b U V
    legal a b k ∧ IsLeast {v | ∃ m, legal a b m ∧ v ∈ upperBounds (errors z lo hi c P Q m)}
      (cost c U V k) ∧ IsLUB (errors z lo hi c P Q k) (cost c U V k) := by
  intro U V k
  have hk : legal a b k := admissible c U V hab
  have e := arbitrary_bound z hl hk hp hq bp bq
  have hu : cost c U V k ∈ upperBounds (errors z lo hi c P Q k) := (e _).mpr le_rfl
  refine ⟨hk, ⟨⟨k,hk,hu⟩, ?_⟩, hu, fun v hv => (e v).mp hv⟩
  rintro v ⟨m,hm,hv⟩
  exact le_trans ((minimizes c U V hab).2 ⟨m,hm,rfl⟩)
    ((arbitrary_bound z hl hm hp hq bp bq v).mp hv)

def lineCut {x y : ℕ} (a b : ℕ) (U V : Field (Grid x y)) (j : Fin y) :=
  choose Fin.val a b (fun i => U (i,j)) (fun i => V (i,j))

def lineJoin {x y : ℕ} (t : Fin y → ℕ) (U V : Field (Grid x y)) (p : Grid x y) :=
  if p.1.val ≤ t p.2 then U p else V p

theorem staircase {x y : ℕ} [NeZero x] [NeZero y] (hab : b < a)
    (U V : Field (Grid x y)) :
    let k := lineCut a b U V
    (∀ j, legal a b (k j)) ∧
      ∀ t : Fin y → ℕ, (∀ j, legal a b (t j)) →
        peak (lineJoin k U V) ≤ peak (lineJoin t U V) := by
  intro k
  refine ⟨fun j => admissible Fin.val (fun i => U (i,j)) (fun i => V (i,j)) hab, ?_⟩
  intro t ht
  apply (peak_le _ _).mpr
  rintro ⟨i,j⟩
  have h := (peak_le (lineJoin t U V) _).mp le_rfl
  exact transfer Fin.val (fun s => U (s,j)) (fun s => V (s,j)) (ht j) (fun s => h (s,j)) i

namespace Chain

/- X j is cumulative resistance from the left endpoint.
   The index interval is finite. Outside it no monotonicity is required. -/
variable (X : ℕ → ℝ) {N i j : ℕ}

def rising (X : ℕ → ℝ) (N : ℕ) :=
  ∀ i j, i < j → j ≤ N → X i < X j

theorem sorted (h : rising X N) (hij : i ≤ j) (hj : j ≤ N) : X i ≤ X j := by
  rcases lt_or_eq_of_le hij with hlt|rfl
  · exact (h i j hlt hj).le
  · exact le_rfl

def flux (X u : ℕ → ℝ) (j : ℕ) := (u (j+1) - u j) / (X (j+1) - X j)

theorem affine (hx : rising X N) (u : ℕ → ℝ) (s : ℝ)
    (hu : ∀ j, j < N → flux X u j = s) (hi : i ≤ N) :
    u i = u 0 + s * (X i - X 0) := by
  induction i with
  | zero => ring
  | succ i ih =>
    have hh := (div_eq_iff (sub_pos.mpr (hx i (i+1) (Nat.lt_succ_self _) hi)).ne').mp (hu i hi)
    linarith [ih (by omega)]

theorem realizes (hx : rising X N) (t s : ℝ) (hi : i < N) :
    flux X (fun j => t + s * (X j - X 0)) i = s := by
  unfold flux
  apply (div_eq_iff (sub_pos.mpr (hx i (i+1) (Nat.lt_succ_self _) hi)).ne').mpr
  ring


theorem extension (hx : rising X N) (u : ℕ → ℝ) (s : ℝ)
    (hu : ∀ j, b ≤ j → j < a → flux X u j = s)
    (hba : b < a) (ha : a ≤ N) (hi : b ≤ i) (hj : i ≤ a) :
    u i = u b + (X i - X b) / (X a - X b) * (u a - u b) := by
  have line (k : ℕ) (hk : b ≤ k) (hka : k ≤ a) :
      u k = u b + s * (X k - X b) := by
    induction k, hk using Nat.le_induction with
    | base => ring
    | succ k hk ih =>
      have hh := (div_eq_iff (sub_pos.mpr (hx k (k+1) (Nat.lt_succ_self _) (by omega))).ne').mp
        (hu k hk hka)
      linarith [ih (by omega)]
  have hp := sub_pos.mpr (hx b a hba ha)
  rw [line i hi hj, line a hba.le le_rfl]
  field_simp
  ring

def first (X : ℕ → ℝ) (N a b m : ℕ) (u : ℕ → ℝ) (i : ℕ) :=
  if i ≤ m then X i / X a * u a else (X N - X i) / (X N - X b) * u b

def A (X : ℕ → ℝ) (N a i : ℕ) := X i * (X N - X a)
def B (X : ℕ → ℝ) (N b i : ℕ) := (X N - X i) * X b
def den (X : ℕ → ℝ) (N a b : ℕ) := X a * (X N - X b)
def amp (X : ℕ → ℝ) (N a b m : ℕ) :=
  max (A X N a m) (B X N b (m+1)) / den X N a b
def target (X : ℕ → ℝ) (N a b : ℕ) :=
  X b * X N / (X N - X a + X b)

theorem twice (hm : legal a b m) (u : ℕ → ℝ) :
    first X N a b m (first X N a b m u) i =
    if i ≤ m then A X N a i / den X N a b * u b
      else B X N b i / den X N a b * u a := by
  unfold first A B den
  rw [ite_eq_right hm.2.not_ge,ite_eq_left hm.1]
  split <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem constants (hx : rising X N) (hz : X 0 = 0) (hb : 0 < b)
    (hab : b < a) (ha : a < N) :
    0 < X b ∧ X b < X a ∧ X a < X N ∧ 0 < den X N a b := by
  have h1 := hx 0 b hb (by omega)
  rw [hz] at h1
  have h2 := hx b a hab ha.le
  have h3 := hx a N ha le_rfl
  exact ⟨h1,h2,h3,mul_pos (h1.trans h2) (sub_pos.mpr (h2.trans h3))⟩

def values (X : ℕ → ℝ) (N a b m : ℕ) : Set ℝ :=
  {v | ∃ u : ℕ → ℝ, (∀ j, j ≤ N → |u j| ≤ 1) ∧
    ∃ i, i ≤ N ∧ |first X N a b m (first X N a b m u) i| = v}

theorem sharp (hx : rising X N) (hz : X 0 = 0) (hb : 0 < b)
    (ha : a < N) (hm : legal a b m) :
    IsGreatest (values X N a b m) (amp X N a b m) := by
  have hab := hm.1.trans_lt hm.2
  obtain ⟨h1,_,h3,hd⟩ := constants X hx hz hb hab ha
  have na (j : ℕ) (hj : j ≤ N) : 0 ≤ A X N a j :=
    mul_nonneg (hz ▸ sorted X hx (Nat.zero_le j) hj : 0 ≤ X j) (sub_pos.mpr h3).le
  have nb (j : ℕ) (hj : j ≤ N) : 0 ≤ B X N b j :=
    mul_nonneg (sub_nonneg.mpr (sorted X hx hj le_rfl)) h1.le
  have hm' := hm.2.trans ha
  constructor
  · refine ⟨fun _ => 1,fun _ _ => by simp,?_⟩
    rcases le_total (A X N a m) (B X N b (m+1)) with h|h
    · refine ⟨m+1,hm',?_⟩
      rw [twice X hm,ite_eq_right (Nat.not_succ_le_self m),mul_one,
        abs_of_nonneg (div_nonneg (nb _ hm') hd.le),amp,max_eq_right h]
    · refine ⟨m,hm'.le,?_⟩
      rw [twice X hm,ite_eq_left le_rfl,mul_one,
        abs_of_nonneg (div_nonneg (na _ hm'.le) hd.le),amp,max_eq_left h]
  · rintro v ⟨u,hu,i,hi,rfl⟩
    rw [twice X hm]
    unfold amp
    split
    next h =>
      rw [abs_mul,abs_of_nonneg (div_nonneg (na _ hi) hd.le)]
      apply le_trans (mul_le_of_le_one_right (div_nonneg (na _ hi) hd.le)
        (hu b (hab.trans ha).le))
      exact div_le_div_of_nonneg_right
        (le_max_of_le_left (mul_le_mul_of_nonneg_right
          (sorted X hx h hm'.le) (sub_pos.mpr h3).le)) hd.le
    next h =>
      rw [abs_mul,abs_of_nonneg (div_nonneg (nb _ hi) hd.le)]
      apply le_trans (mul_le_of_le_one_right (div_nonneg (nb _ hi) hd.le) (hu a ha.le))
      exact div_le_div_of_nonneg_right (le_max_of_le_right
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (sorted X hx (Nat.lt_of_not_ge h) hi) _) h1.le)) hd.le

theorem location (hx : rising X N) (hz : X 0 = 0) (hb : 0 < b)
    (hab : b < a) (ha : a < N) :
    X b < target X N a b ∧ target X N a b < X a := by
  obtain ⟨h1,h2,h3,_⟩ := constants X hx hz hb hab ha
  have hd := add_pos (sub_pos.mpr h3) h1
  unfold target
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · linarith only [mul_pos h1 (sub_pos.mpr h2)]
  · linarith only [mul_pos (sub_pos.mpr h3) (sub_pos.mpr h2)]

theorem bracket (hx : rising X N) (hz : X 0 = 0) (hb : 0 < b)
    (hab : b < a) (ha : a < N) :
    ∃ k, legal a b k ∧ X k ≤ target X N a b ∧ target X N a b ≤ X (k+1) := by
  obtain ⟨hl,hr⟩ := location X hx hz hb hab ha
  let S := (range a).filter fun j => X j ≤ target X N a b
  have h : b ∈ S := mem_filter.mpr ⟨mem_range.mpr hab,hl.le⟩
  let k := S.max' ⟨b,h⟩
  obtain ⟨hk,hk'⟩ := mem_filter.mp (S.max'_mem ⟨b,h⟩)
  have hka : k < a := mem_range.mp hk
  refine ⟨k,⟨le_max' _ _ h,hka⟩,hk',?_⟩
  by_contra! hm
  have hlk : k+1 < a := by
    by_contra! hbad
    exact hm.not_ge (hr.le.trans (sorted X hx hbad (by omega)))
  have hmem : k+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hlk,hm.le⟩
  exact (Nat.not_succ_le_self k) (le_max' S _ hmem)

theorem crossing_iff (hx : rising X N) (hz : X 0 = 0) (hb : 0 < b)
    (ha : a < N) (hm : legal a b m) :
    (∀ n, legal a b n → amp X N a b m ≤ amp X N a b n) ↔
    X m ≤ target X N a b ∧ target X N a b ≤ X (m+1) := by
  obtain ⟨hp,_,hr,hd⟩ := constants X hx hz hb (hm.1.trans_lt hm.2) ha
  have hy := add_pos (sub_pos.mpr hr) hp
  have stepA {i j : ℕ} (h : i < j) (hj : j ≤ N) : A X N a i < A X N a j :=
    mul_lt_mul_of_pos_right (hx i j h hj) (sub_pos.mpr hr)
  have stepB {i j : ℕ} (h : i < j) (hj : j ≤ N) : B X N b j < B X N b i :=
    mul_lt_mul_of_pos_right (sub_lt_sub_left (hx i j h hj) _) hp
  have lt (i : ℕ) : X i ≤ target X N a b ↔ A X N a i ≤ B X N b i := by
    unfold target A B
    rw [le_div_iff₀ hy]
    constructor <;> intro e <;> linarith only [e]
  have gt (i : ℕ) : target X N a b ≤ X i ↔ B X N b i ≤ A X N a i := by
    unfold target A B
    rw [div_le_iff₀ hy]
    constructor <;> intro e <;> linarith only [e]
  have hm1 := hm.1
  have hm2 := hm.2
  rw [lt,gt]
  constructor
  · intro h
    obtain ⟨hleft,hright⟩ := location X hx hz hb (hm.1.trans_lt hm.2) ha
    constructor
    · by_contra! large
      have hbm : b < m := by
        rcases hm1.eq_or_lt with e|e
        · have hs : X m ≤ target X N a b := (congrArg X e.symm).le.trans hleft.le
          exact False.elim (large.not_ge ((lt m).mp hs))
        · exact e
      have e := h (m-1) ⟨by omega,by omega⟩
      unfold amp at e
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at e
      exact (not_lt_of_ge e) (div_lt_div_of_pos_right
        ((max_lt (stepA (by omega : m-1 < m) (by omega)) large).trans_le
          (le_max_left _ _)) hd)
    · by_contra! small
      have hma : m+1 < a := by
        rcases (show m+1 ≤ a from hm2).eq_or_lt with e|e
        · rw [e] at small
          exact False.elim (small.not_ge ((gt a).mp hright.le))
        · exact e
      have e := h (m+1) ⟨by omega,hma⟩
      exact (not_lt_of_ge e) (div_lt_div_of_pos_right
        ((max_lt small (stepB (Nat.lt_succ_self (m+1)) (by omega))).trans_le
          (le_max_right _ _)) hd)
  · rintro ⟨l,r⟩ n hn
    have hn2 := hn.2
    unfold amp
    apply div_le_div_of_nonneg_right _ hd.le
    rcases lt_trichotomy m n with h|e|h
    · have h1 : A X N a (m+1) ≤ A X N a n :=
        mul_le_mul_of_nonneg_right (sorted X hx h (by omega)) (sub_pos.mpr hr).le
      exact (max_le (stepA h (by omega)).le (r.trans h1)).trans (le_max_left _ _)
    · rw [e]
    · have h1 : B X N b m ≤ B X N b (n+1) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left (sorted X hx h (by omega)) _) hp.le
      exact (max_le (l.trans h1) (stepB (Nat.succ_lt_succ h) (by omega)).le).trans
        (le_max_right _ _)

theorem optimal (hx : rising X N) (hz : X 0 = 0) (hb : 0 < b)
    (hab : b < a) (ha : a < N) :
    ∃ k, legal a b k ∧ X k ≤ target X N a b ∧ target X N a b ≤ X (k+1) ∧
      IsGreatest (values X N a b k) (amp X N a b k) ∧
      IsLeast {v | ∃ m, legal a b m ∧ v ∈ upperBounds (values X N a b m)} (amp X N a b k) := by
  obtain ⟨k,hk,hl,hr⟩ := bracket X hx hz hb hab ha
  have h := sharp X hx hz hb ha hk
  refine ⟨k,hk,hl,hr,h,⟨k,hk,h.2⟩,?_⟩
  rintro v ⟨m,hm,hv⟩
  exact ((crossing_iff X hx hz hb ha hk).mpr ⟨hl,hr⟩ m hm).trans
    (hv (sharp X hx hz hb ha hm).1)

end Chain

/- Directed row constraints. A forced left site imposes lower bounds on all rows.
   These are constraints on the last reconstruction, not on the local solves. -/
section Corridors
variable {J : Type} (c) (row : I → J) (d : J → J → ℕ)

def fits (a b : ℕ) (d : J → J → ℕ) (t : J → ℕ) : Prop :=
  (∀ p, legal a b (t p)) ∧ ∀ p q, t p ≤ t q + d p q

def retain (c : I → ℕ) (row : I → J) (t : J → ℕ) (U V : Field I) : Field I :=
  fun i => if c i ≤ t (row i) then U i else V i

def envelope (c : I → ℕ) (row : I → J) (d : J → J → ℕ)
    (b : ℕ) (R : Field I) (v : ℝ) (q : J) : ℕ :=
  max b ((univ.filter fun i => v < R i).sup fun i => c i - d (row i) q)

omit [Nonempty I] in
theorem envelope_le (q : J) (k : ℕ) (v : ℝ) :
    envelope c row d b R v q ≤ k ↔
    b ≤ k ∧ ∀ i, v < R i → c i ≤ k + d (row i) q := by
  simp [envelope, max_le_iff, Finset.sup_le_iff]

omit [Nonempty I] in
theorem forced_reach (q : J) {v : ℝ} {i : I} (hi : v < R i) :
    c i ≤ envelope c row d b R v q + d (row i) q :=
  ((envelope_le c R row d q _ v).mp le_rfl).2 i hi

omit [Nonempty I] in
theorem envelope_triangle (tri : ∀ p q s, d p s ≤ d p q + d q s) (v : ℝ) (p q : J) :
    envelope c row d b R v p ≤ envelope c row d b R v q + d p q := by
  apply (envelope_le c R row d p _ v).mpr
  refine ⟨(le_max_left _ _).trans (Nat.le_add_right _ _), ?_⟩
  intro i hi
  have hh := forced_reach c R row d (b := b) q hi
  have ht := tri (row i) p q
  omega

variable {t : J → ℕ} {v : ℝ}

theorem least_envelope (ht : fits a b d t) (hv : peak (retain c row t L R) ≤ v) :
    ∀ q, envelope c row d b R v q ≤ t q := by
  intro q
  apply (envelope_le c R row d q _ v).mpr
  refine ⟨(ht.1 q).1, ?_⟩
  intro i hi
  have hc : c i ≤ t (row i) := by
    by_contra hn
    exact hi.not_ge (by simpa [retain, hn] using (peak_le _ _).mp hv i)
  exact hc.trans (ht.2 _ _)

/-- Each term is a compulsory endpoint cost or the cheaper of two
    incompatible selections. Diagonal terms keep both maxima nonempty. -/
def obstruction (c : I → ℕ) (row : I → J) (d : J → J → ℕ)
    (a b : ℕ) (L R : Field I) : ℝ :=
  peak fun i => peak fun j =>
    if a ≤ c i then R i
    else if c j ≤ b then L j
    else if c j + d (row i) (row j) ≤ c i then min (R i) (L j)
    else min (R i) (L i)

theorem obstruction_lower (ht : fits a b d t) :
    obstruction c row d a b L R ≤ peak (retain c row t L R) := by
  let z := peak (retain c row t L R)
  have h : ∀ i, retain c row t L R i ≤ z := (peak_le _ _).mp le_rfl
  apply (peak_le _ _).mpr
  intro i
  apply (peak_le _ _).mpr
  intro j
  have hi := h i
  have hj := h j
  unfold retain at hi hj
  by_cases hc : c i ≤ t (row i)
  · rw [ite_eq_left hc] at hi
    rw [ite_eq_right (hc.trans_lt (ht.1 (row i)).2).not_ge]
    by_cases hb : c j ≤ b
    · rw [ite_eq_left hb]
      rwa [ite_eq_left (hb.trans (ht.1 _).1)] at hj
    rw [ite_eq_right hb]
    split
    next hp =>
      have hk := ht.2 (row i) (row j)
      rw [ite_eq_left (show c j ≤ t (row j) by omega)] at hj
      exact (min_le_right _ _).trans hj
    · exact (min_le_right _ _).trans hi
  · rw [ite_eq_right hc] at hi
    split
    · exact hi
    split
    next hb =>
      rwa [ite_eq_left (hb.trans (ht.1 _).1)] at hj
    split <;> exact (min_le_left _ _).trans hi

theorem obstruction_test (hab : b < a) (diag : ∀ p, d p p = 0)
    (tri : ∀ p q s, d p s ≤ d p q + d q s)
    (hv : obstruction c row d a b L R ≤ v) :
    let k := envelope c row d b R v
    fits a b d k ∧ peak (retain c row k L R) ≤ v := by
  intro k
  have rule := fun i j => (peak_le _ _).mp ((peak_le _ _).mp hv i) j
  have below : ∀ i, v < R i → c i < a := by
    intro i hi
    by_contra! ha
    exact hi.not_ge (by simpa [ha] using rule i i)
  refine ⟨⟨?_, envelope_triangle c R row d tri v⟩, (peak_le _ _).mpr ?_⟩
  · intro p
    refine ⟨le_max_left _ _, ?_⟩
    have ht : k p ≤ a - 1 := by
      apply (envelope_le c R row d p _ v).mpr
      exact ⟨by omega, fun i h => (Nat.le_sub_one_of_lt (below i h)).trans (Nat.le_add_right _ _)⟩
    omega
  · intro j
    unfold retain
    split
    next hj =>
      by_contra! hL
      have hbj : b < c j := by
        by_contra! hb
        have ha := (hb.trans_lt hab).not_ge
        exact hL.not_ge (by simpa [ha, hb] using rule j j)
      have hs : k (row j) ≤ c j - 1 := by
        apply (envelope_le c R row d _ _ v).mpr
        refine ⟨by omega, ?_⟩
        intro i hi
        by_contra! he
        have hp : c j + d (row i) (row j) ≤ c i := by omega
        have hmin : min (R i) (L j) ≤ v := by
          simpa [(below i hi).not_ge, hbj.not_ge, hp] using rule i j
        exact (lt_min hi hL).not_ge hmin
      omega
    next hj =>
      by_contra! hR
      exact hj (by simpa [diag, k] using forced_reach c R row d (b := b) (row j) hR)

theorem corridor_optimal (hab : b < a) (diag : ∀ p, d p p = 0)
    (tri : ∀ p q s, d p s ≤ d p q + d q s) :
    let w := obstruction c row d a b L R
    let k := envelope c row d b R w
    fits a b d k ∧ peak (retain c row k L R) = w ∧
      ∀ s, fits a b d s → w ≤ peak (retain c row s L R) ∧
        (peak (retain c row s L R) ≤ w → ∀ p, k p ≤ s p) := by
  intro w k
  obtain ⟨hk,hw⟩ := obstruction_test c L R row d hab diag tri (v := w) le_rfl
  exact ⟨hk,le_antisymm hw (obstruction_lower c L R row d hk),
    fun s hs => ⟨obstruction_lower c L R row d hs, least_envelope c L R row d hs⟩⟩

end Corridors


section Horizons
variable {J : Type} (c) (row : I → J) (d : J → J → ℕ)

/-- A graded row coordinate allows zero budgets and repeated coordinates. -/
def drift (x : J → ℕ) (s : ℕ) (p q : J) := s * ((x p - x q) + (x q - x p))

theorem drift_diagonal (x : J → ℕ) (s : ℕ) (p : J) : drift x s p p = 0 := by
  simp [drift]

theorem drift_triangle (x : J → ℕ) (s : ℕ) (p q w : J) :
    drift x s p w ≤ drift x s p q + drift x s q w := by
  unfold drift
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The two candidate outputs before choosing which sites to retain. -/
def responses (P Q : MapOn I) : ℕ → MapOn I × MapOn I
  | 0 => (id, id)
  | n+1 => (P ∘ (responses P Q n).2, Q ∘ (responses P Q n).1)

def iterateCuts (c : I → ℕ) (row : I → J) (P Q : MapOn I) (t : ℕ → J → ℕ)
    (u : Field I) : ℕ → Field I
  | 0 => u
  | n+1 => let w := iterateCuts c row P Q t u n
           retain c row (t n) (P w) (Q w)

variable {c} {t : ℕ → J → ℕ}

omit [Fintype I] [Nonempty I] in
theorem alternating_fields (hp : uses c a P) (hq : uses c b Q)
    (ht : ∀ k p, legal a b (t k p)) (u : Field I) (k : ℕ) :
    iterateCuts c row P Q t u (k+1) =
      retain c row (t k) ((responses P Q (k+1)).1 u) ((responses P Q (k+1)).2 u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hP : P (iterateCuts c row P Q t u (k+1)) = P ((responses P Q (k+1)).2 u) := by
      apply hp
      intro i e
      rw [ih]
      simp only [retain, e, ite_eq_right (ht k (row i)).2.not_ge]
    have hQ : Q (iterateCuts c row P Q t u (k+1)) = Q ((responses P Q (k+1)).1 u) := by
      apply hq
      intro i e
      rw [ih]
      simp only [retain, e, ite_eq_left (ht k (row i)).1]
    rw [iterateCuts, hP, hQ]
    rfl

omit [Fintype I] [Nonempty I] in
theorem response_order (mp : Monotone P) (mq : Monotone Q) (k : ℕ) :
    Monotone (responses P Q k).1 ∧ Monotone (responses P Q k).2 := by
  induction k with
  | zero => exact ⟨monotone_id, monotone_id⟩
  | succ k ih => exact ⟨mp.comp ih.2, mq.comp ih.1⟩

omit [Fintype I] [Nonempty I] in
theorem corner_greatest (hl : lo ≤ hi) {F : MapOn I} (mf : Monotone F) (i : I) :
    IsGreatest (samples z lo hi F i) (corners z lo hi F i) := by
  have h : corners z lo hi F i ∈ upperBounds (samples z lo hi F i) := by
    rintro _ ⟨u,h1,h2,rfl⟩
    unfold corners
    have ha := mf h1 i
    have hb := mf h2 i
    exact abs_le.mpr ⟨by linarith [le_max_left (z i - F lo i) (F hi i - z i)],
      by linarith [le_max_right (z i - F lo i) (F hi i - z i)]⟩
  refine ⟨?_, h⟩
  rcases le_total (z i - F lo i) (F hi i - z i) with hle|hle
  · refine ⟨hi,hl,le_rfl,le_antisymm (h ⟨hi,hl,le_rfl,rfl⟩) ?_⟩
    rw [corners, max_eq_right hle]
    exact le_abs_self _
  · refine ⟨lo,le_rfl,hl,le_antisymm (h ⟨lo,le_rfl,hl,rfl⟩) ?_⟩
    rw [corners, max_eq_left hle, abs_sub_comm]
    exact le_abs_self _

def terminalErrors (z lo hi : Field I) (c : I → ℕ) (row : I → J) (P Q : MapOn I)
    (t : ℕ → J → ℕ) (k : ℕ) : Set ℝ :=
  {v | ∃ u, lo ≤ u ∧ u ≤ hi ∧ ∃ i, |iterateCuts c row P Q t u (k+1) i - z i| = v}

theorem terminal_iff (hl : lo ≤ hi) (hp : uses c a P) (hq : uses c b Q)
    (ht : ∀ n p, legal a b (t n p)) (k : ℕ)
    (bp : ∀ i, BddAbove (samples z lo hi (responses P Q (k+1)).1 i))
    (bq : ∀ i, BddAbove (samples z lo hi (responses P Q (k+1)).2 i)) (v : ℝ) :
    v ∈ upperBounds (terminalErrors z lo hi c row P Q t k) ↔
    peak (retain c row (t k) (radii z lo hi (responses P Q (k+1)).1)
      (radii z lo hi (responses P Q (k+1)).2)) ≤ v := by
  rw [peak_le]
  constructor
  · intro h i
    unfold retain
    split
    next e =>
      apply (site_bound z hl (bp i) v).mpr
      intro u h1 h2
      exact h ⟨u,h1,h2,i,by rw [alternating_fields row hp hq ht,retain,ite_eq_left e]⟩
    next e =>
      apply (site_bound z hl (bq i) v).mpr
      intro u h1 h2
      exact h ⟨u,h1,h2,i,by rw [alternating_fields row hp hq ht,retain,ite_eq_right e]⟩
  · rintro h _ ⟨u,h1,h2,i,rfl⟩
    rw [alternating_fields row hp hq ht]
    have hh := h i
    unfold retain at *
    split
    next e =>
      rw [ite_eq_left e] at hh
      exact (site_bound z hl (bp i) v).mp hh u h1 h2
    next e =>
      rw [ite_eq_right e] at hh
      exact (site_bound z hl (bq i) v).mp hh u h1 h2

theorem optimal_schedule (hab : b < a) (diag : ∀ p, d p p = 0)
    (tri : ∀ p q s, d p s ≤ d p q + d q s)
    (hl : lo ≤ hi) (hp : uses c a P) (hq : uses c b Q) (k : ℕ)
    (bp : ∀ i, BddAbove (samples z lo hi (responses P Q (k+1)).1 i))
    (bq : ∀ i, BddAbove (samples z lo hi (responses P Q (k+1)).2 i)) :
    let U := radii z lo hi (responses P Q (k+1)).1
    let V := radii z lo hi (responses P Q (k+1)).2
    let w := obstruction c row d a b U V
    let cut := envelope c row d b V w
    fits a b d cut ∧
      IsLUB (terminalErrors z lo hi c row P Q (fun _ => cut) k) w ∧
      IsLeast {v | ∃ s, (∀ n, fits a b d (s n)) ∧
        v ∈ upperBounds (terminalErrors z lo hi c row P Q s k)} w := by
  intro U V w cut
  obtain ⟨hc,he,hlow⟩ := corridor_optimal c U V row d hab diag tri
  have eq := terminal_iff z row hl hp hq (t := fun _ => cut) (fun _ => hc.1) k bp bq
  have hu := (eq w).mpr he.le
  refine ⟨hc,⟨hu,fun v hv => he.ge.trans ((eq v).mp hv)⟩,
    ⟨fun _ => cut,fun _ => hc,hu⟩,?_⟩
  rintro v ⟨s,hs,hv⟩
  exact (hlow (s k) (hs k)).1.trans
    ((terminal_iff z row hl hp hq (t := s) (fun n => (hs n).1) k bp bq v).mp hv)

end Horizons


section Stability
variable {J : Type} (c) (row : I → J) (d : J → J → ℕ)

theorem adjacent_drift {s : ℕ} {t : ℕ → ℕ}
    (step : ∀ i, t i ≤ t (i+1) + s ∧ t (i+1) ≤ t i + s) (p q : ℕ) :
    t p ≤ t q + drift id s p q := by
  have aux : ∀ i j : ℕ, i ≤ j →
      t i ≤ t j + s*(j-i) ∧ t j ≤ t i + s*(j-i) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have stepj := step j
      rw [show j+1-i = (j-i)+1 by omega, Nat.mul_succ]
      omega
  rcases le_total p q with e|e
  · simpa [drift, Nat.sub_eq_zero_of_le e] using (aux p q e).1
  · simpa [drift, Nat.sub_eq_zero_of_le e] using (aux q p e).2

omit [Fintype I] [Nonempty I] in
theorem radius_at_corner (hl : lo ≤ hi) {F : MapOn I} (mf : Monotone F) :
    radii z lo hi F = corners z lo hi F := by
  funext i
  exact (corner_greatest z hl mf i).csSup_eq

variable {c} in
theorem attained_schedule (hab : b < a) (diag : ∀ p, d p p = 0)
    (tri : ∀ p q s, d p s ≤ d p q + d q s)
    (hl : lo ≤ hi) (hp : uses c a P) (hq : uses c b Q)
    (mp : Monotone P) (mq : Monotone Q) (k : ℕ) :
    let U := corners z lo hi (responses P Q (k+1)).1
    let V := corners z lo hi (responses P Q (k+1)).2
    let w := obstruction c row d a b U V
    let cut := envelope c row d b V w
    fits a b d cut ∧
      IsGreatest (terminalErrors z lo hi c row P Q (fun _ => cut) k) w ∧
      IsLeast {v | ∃ s, (∀ n, fits a b d (s n)) ∧
        v ∈ upperBounds (terminalErrors z lo hi c row P Q s k)} w := by
  intro U V w cut
  obtain ⟨hP,hQ⟩ := response_order mp mq (k+1)
  have u := corner_greatest z hl hP
  have v := corner_greatest z hl hQ
  have opt := optimal_schedule z row d hab diag tri hl hp hq k
    (fun i => ⟨_, (u i).2⟩) (fun i => ⟨_, (v i).2⟩)
  rw [radius_at_corner z hl hP, radius_at_corner z hl hQ] at opt
  obtain ⟨hc,hb,hm⟩ := opt
  refine ⟨hc,⟨?_,hb.1⟩,hm⟩
  have ee : peak (retain c row cut U V) = w := (corridor_optimal c U V row d hab diag tri).2.1
  obtain ⟨i,_,he⟩ := univ.exists_mem_eq_sup' univ_nonempty (retain c row cut U V)
  have h : w = retain c row cut U V i := ee.symm.trans he
  unfold retain at h
  split at h
  next e =>
    obtain ⟨f,h1,h2,h3⟩ := (u i).1
    refine ⟨f,h1,h2,i,?_⟩
    rw [alternating_fields row hp hq (fun _ => hc.1), retain, ite_eq_left e]
    exact h3.trans h.symm
  next e =>
    obtain ⟨f,h1,h2,h3⟩ := (v i).1
    refine ⟨f,h1,h2,i,?_⟩
    rw [alternating_fields row hp hq (fun _ => hc.1), retain, ite_eq_right e]
    exact h3.trans h.symm

theorem retained_perturbation {U V : Field I} {e : ℝ}
    (hL : ∀ i, L i ≤ U i + e) (hR : ∀ i, R i ≤ V i + e) (t : J → ℕ) :
    peak (retain c row t L R) ≤ peak (retain c row t U V) + e := by
  apply (peak_le _ _).mpr
  intro i
  have h := (peak_le (retain c row t U V) _).mp le_rfl i
  apply le_trans _ (add_le_add_left h e)
  unfold retain
  split
  · exact hL i
  · exact hR i

theorem inexact_cut (hab : b < a) (diag : ∀ p, d p p = 0)
    (tri : ∀ p q s, d p s ≤ d p q + d q s)
    (U V : Field I) {u v : ℝ}
    (hL : ∀ i, L i ≤ U i + v) (hR : ∀ i, R i ≤ V i + v)
    (hU : ∀ i, U i ≤ L i + u) (hV : ∀ i, V i ≤ R i + u) :
    let t := envelope c row d b V (obstruction c row d a b U V)
    fits a b d t ∧ peak (retain c row t L R) ≤ obstruction c row d a b L R + u + v := by
  intro t
  obtain ⟨ht,eq,_⟩ := corridor_optimal c U V row d hab diag tri
  obtain ⟨hk,he,_⟩ := corridor_optimal c L R row d hab diag tri
  refine ⟨ht, (retained_perturbation c L R row hL hR t).trans ?_⟩
  have hu := (obstruction_lower c U V row d hk).trans
    (retained_perturbation c U V row hU hV _)
  rw [he] at hu
  exact add_le_add_left (eq.le.trans hu) v

end Stability


section Limits
variable {J : Type} (c) (row : I → J) (d : J → J → ℕ)

theorem feasible_iff (hab : b < a) (diag : ∀ p, d p p = 0)
    (tri : ∀ p q s, d p s ≤ d p q + d q s) (v : ℝ) :
    (∃ t, fits a b d t ∧ peak (retain c row t L R) ≤ v) ↔
    obstruction c row d a b L R ≤ v := by
  constructor
  · rintro ⟨t,ht,hv⟩
    exact (obstruction_lower c L R row d ht).trans hv
  · exact fun hv => ⟨_, obstruction_test c L R row d hab diag tri hv⟩

theorem relax_budget (hab : b < a) (diag : ∀ p, d p p = 0)
    (tri : ∀ p q s, d p s ≤ d p q + d q s)
    (D : J → J → ℕ) (h : ∀ p q, d p q ≤ D p q) :
    obstruction c row D a b L R ≤ obstruction c row d a b L R := by
  obtain ⟨hk,he,_⟩ := corridor_optimal c L R row d hab diag tri
  rw [← he]
  apply obstruction_lower c L R row D
  exact ⟨hk.1,fun p q => (hk.2 p q).trans (Nat.add_le_add_left (h p q) _)⟩

/-- The least estimated minimizer can lose two units when each score is off by one. -/
theorem two_unit_loss :
    let col : Unit → ℕ := fun _ => 1
    let D : Unit → Unit → ℕ := fun _ _ => 0
    let estimate : Field Unit := fun _ => 1
    let w := obstruction col id D 2 0 estimate estimate
    let cut := envelope col id D 0 estimate w
    fits 2 0 D cut ∧ peak (retain col id cut (fun _ => 0) (fun _ => 2)) =
      obstruction col id D 2 0 (fun _ => 0) (fun _ => 2) + 2 := by
  simp [fits, legal, retain, envelope, obstruction, peak, Finset.univ_unique]

end Limits

section Grounding

/-- A directed walk of exactly n edges to a strictly grounded equation. -/
def toPin (w : I → I → ℝ) (p : Field I) : ℕ → I → Prop
  | 0, i => 0 < p i
  | n+1, i => ∃ j, 0 < w i j ∧ toPin w p n j

def accessible (w : I → I → ℝ) (p : Field I) : Prop :=
  ∀ i, ∃ n, toPin w p n i

def descends (w : I → I → ℝ) (p : Field I) (r : I → ℕ) : Prop :=
  ∀ i, 0 < p i ∨ ∃ j, 0 < w i j ∧ r j < r i

variable {w : I → I → ℝ} {p : Field I}

def depth (h : accessible w p) (i : I) : ℕ := Nat.find (h i)

omit [Fintype I] [Nonempty I] in
theorem depth_step (h : accessible w p) : descends w p (depth h) := by
  intro i
  have ht : toPin w p (depth h i) i := Nat.find_spec (h i)
  cases he : depth h i with
  | zero => exact Or.inl (by simpa [he,toPin] using ht)
  | succ n =>
    rw [he,toPin] at ht
    obtain ⟨j,hj,hpath⟩ := ht
    exact Or.inr ⟨j,hj,Nat.lt_succ_of_le (Nat.find_min' (h j) hpath)⟩

omit [Fintype I] [Nonempty I] in
theorem depth_bound {r : I → ℕ} (h : descends w p r) (i : I) :
    ∃ n, n ≤ r i ∧ toPin w p n i := by
  suffices ∀ k, ∀ j, r j ≤ k → ∃ n, n ≤ r j ∧ toPin w p n j from this (r i) i le_rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    rcases h j with hp | ⟨l,_,hl⟩
    · exact ⟨0,Nat.zero_le _,hp⟩
    · omega
  | succ k ih =>
    intro j hj
    rcases h j with hp | ⟨l,hw,hl⟩
    · exact ⟨0,Nat.zero_le _,hp⟩
    · obtain ⟨n,hn,hp⟩ := ih l (by omega)
      exact ⟨n+1,by omega,⟨l,hw,hp⟩⟩

omit [Fintype I] [Nonempty I] in
theorem rank_iff : accessible w p ↔ ∃ r, descends w p r := by
  refine ⟨fun h => ⟨_,depth_step h⟩, ?_⟩
  rintro ⟨r,h⟩ i
  obtain ⟨n,_,hn⟩ := depth_bound h i
  exact ⟨n,hn⟩

omit [Fintype I] [Nonempty I] in
theorem least_rank (h : accessible w p) {r : I → ℕ} (hr : descends w p r) :
    depth h ≤ r := by
  intro i
  obtain ⟨n,hn,hpath⟩ := depth_bound hr i
  exact (Nat.find_min' (h i) hpath).trans hn

def groundedNetwork (hw : ∀ i j, 0 ≤ w i j) (hp : ∀ i, 0 ≤ p i)
    (h : accessible w p) (f : I → ℝ → ℝ) (hf : ∀ i, Monotone (f i)) : Network I :=
  ⟨w,p,f,depth h,hw,hp,hf,depth_step h⟩

def laplace (w : I → I → ℝ) (p : Field I) : Field I →ₗ[ℝ] Field I where
  toFun x i := p i * x i + ∑ j, w i j * (x i - x j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, add_sub_add_comm, mul_add, sum_add_distrib]
    ring
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_sub, mul_add, mul_sum]
    simp only [mul_left_comm a]

variable (hw : ∀ i j, 0 ≤ w i j) (hp : ∀ i, 0 ≤ p i)

include hw hp in
theorem linear_compare (ha : accessible w p) {x y : Field I}
    (h : laplace w p x ≤ laplace w p y) : x ≤ y := by
  apply compare (groundedNetwork hw hp ha (fun _ _ => 0) (fun _ => monotone_const))
  intro i
  simpa [residual,groundedNetwork,laplace] using h i

include hw hp in
theorem pinned_injective (ha : accessible w p) : Function.Injective (laplace w p) := by
  intro x y h
  exact le_antisymm (linear_compare hw hp ha h.le) (linear_compare hw hp ha h.ge)

omit [Nonempty I] in
include hw hp in
theorem positive_rhs_reaches {x : Field I} (hx : ∀ i, 0 < laplace w p x i) :
    accessible w p := by
  let S := univ.filter fun i => ¬ ∃ n, toPin w p n i
  intro k
  by_contra hk
  obtain ⟨i,hi,hm⟩ := S.exists_min_image x ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hbad := (mem_filter.mp hi).2
  have hz : p i = 0 := le_antisymm (not_lt.mp fun h => hbad ⟨0,h⟩) (hp i)
  apply (hx i).not_ge
  change p i * x i + ∑ j, w i j * (x i - x j) ≤ 0
  rw [hz,zero_mul,zero_add]
  apply sum_nonpos
  intro j _
  rcases (hw i j).eq_or_lt with h | h
  · rw [← h,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos h.le
  apply sub_nonpos.mpr
  apply hm j
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨n,hn⟩
  exact hbad ⟨n+1,⟨j,h,hn⟩⟩

include hw hp in
theorem pinned_iff : accessible w p ↔ Function.Bijective (laplace w p) := by
  constructor
  · intro h
    have hi := pinned_injective hw hp h
    exact ⟨hi,(LinearMap.injective_iff_surjective).mp hi⟩
  · intro h
    obtain ⟨x,hx⟩ := h.2 (fun _ => 1)
    exact positive_rhs_reaches hw hp (x := x) fun i => by rw [hx]; exact zero_lt_one

include hw hp in
theorem comparison_iff : accessible w p ↔
    ∀ x y, laplace w p x ≤ laplace w p y → x ≤ y := by
  refine ⟨fun h _ _ => linear_compare hw hp h, fun h => ?_⟩
  have hi : Function.Injective (laplace w p) :=
    fun x y e => le_antisymm (h x y e.le) (h y x e.ge)
  exact (pinned_iff hw hp).mpr ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end Grounding

section Patch

/-- Unassembled stencil data. The proof of grounding is given by paths,
    without a prescribed ordering of the unknowns. -/
structure Patch (I : Type) [Fintype I] (c : I → ℕ) (a : ℕ) where
  w : I → I → ℝ
  pin : Field I
  load : I → I → ℝ
  react : I → ℝ → ℝ
  weights : ∀ i j, 0 ≤ w i j
  ground : ∀ i, 0 ≤ pin i
  access : accessible w pin
  sense : ∀ i, Monotone (react i)
  cont : ∀ i, Continuous (react i)
  zero : ∀ i, react i 0 = 0
  coupling : ∀ i j, 0 ≤ load i j
  support : ∀ i j, load i j ≠ 0 → c j = a
  mass : ∀ i, ∑ j, load i j ≤ pin i

def asNetwork (A : Patch I c a) :=
  groundedNetwork A.weights A.ground A.access A.react A.sense

theorem patch_response (A : Patch I c a) :
    ∃ P, exactSolve (asNetwork A) (loadAt 0 A.load) P ∧ uses c a P ∧ Monotone P := by
  obtain ⟨P,hP⟩ := homogeneous (asNetwork A) A.cont A.zero A.load A.coupling A.mass
  obtain ⟨hm,ht⟩ := load_properties 0 A.load A.coupling A.support
  exact ⟨P,hP,solve_uses hP ht,solve_mono hP hm⟩

variable {J : Type} (row : I → J) (d : J → J → ℕ)

theorem patch_schedule (A : Patch I c a) (B : Patch I c b) (hab : b < a)
    (diag : ∀ p, d p p = 0) (tri : ∀ p q s, d p s ≤ d p q + d q s)
    (hl : lo ≤ hi) :
    ∃ P Q, exactSolve (asNetwork A) (loadAt 0 A.load) P ∧
      exactSolve (asNetwork B) (loadAt 0 B.load) Q ∧ ∀ k : ℕ,
      let U := corners z lo hi (responses P Q (k+1)).1
      let V := corners z lo hi (responses P Q (k+1)).2
      let opt := obstruction c row d a b U V
      let cut := envelope c row d b V opt
      fits a b d cut ∧
        IsGreatest (terminalErrors z lo hi c row P Q (fun _ => cut) k) opt ∧
        IsLeast {v | ∃ s, (∀ n, fits a b d (s n)) ∧
          v ∈ upperBounds (terminalErrors z lo hi c row P Q s k)} opt := by
  obtain ⟨P,hP,pt,pm⟩ := patch_response A
  obtain ⟨Q,hQ,qt,qm⟩ := patch_response B
  exact ⟨P,Q,hP,hQ,fun k => attained_schedule z row d hab diag tri hl pt qt pm qm k⟩

end Patch

end ColumnCut

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `ColumnCut)
  unless names.contains `ColumnCut.grounded_cut && names.contains `ColumnCut.Chain.optimal &&
      names.contains `ColumnCut.attained_schedule && names.contains `ColumnCut.inexact_cut do
    throwError "Missing companion declarations"
  let sorted := fun (xs : Array Name) => (xs.map Name.toString).qsort (· < ·)
  for n in names do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    let body := match ci with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | _ => ∅
    let record := Json.mkObj [
      ("id", toJson n.toString), ("axioms", toJson (sorted axs)),
      ("typeRefs", toJson (sorted ci.type.getUsedConstants)),
      ("bodyRefs", toJson (sorted body))]
    IO.println ("CUT " ++ record.compress)

#print axioms ColumnCut.Chain.optimal
#print axioms ColumnCut.Chain.extension
#print axioms ColumnCut.grounded_cut
#print axioms ColumnCut.all_cuts
#print axioms ColumnCut.arbitrary_cut
#print axioms ColumnCut.staircase
#print axioms ColumnCut.between
#print axioms ColumnCut.enclose
#print axioms ColumnCut.corridor_optimal
#print axioms ColumnCut.alternating_fields
#print axioms ColumnCut.optimal_schedule
#print axioms ColumnCut.attained_schedule
#print axioms ColumnCut.adjacent_drift
#print axioms ColumnCut.inexact_cut
#print axioms ColumnCut.feasible_iff
#print axioms ColumnCut.relax_budget
#print axioms ColumnCut.two_unit_loss

#print axioms ColumnCut.pinned_iff
#print axioms ColumnCut.comparison_iff
#print axioms ColumnCut.patch_schedule
