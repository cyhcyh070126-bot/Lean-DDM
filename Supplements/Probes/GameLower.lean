module
public import GameSlack

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {B : Form V} {d w : V} {q l u m h : ℝ}

theorem slice_gap (hb : PD B) (hd : B d d = 1) (hq : 1 < q) (ord : l < u) :
    Pos (slice B d (q^2) u - slice B d 1 l) := by
  refine ⟨(slice_symm hb d _ _).sub (slice_symm hb d _ _),fun x => ?_⟩
  apply sub_nonneg.mpr
  rw [slice_apply,slice_apply]
  have e := hb.1.cauchy d x
  rw [hd,one_mul] at e
  have g := mul_nonneg (show 0 ≤ q^2-1 by nlinarith only [hq]) (sub_nonneg.mpr e)
  linarith only [g,mul_nonneg (sub_nonneg.mpr ord.le) (sq_nonneg (B d x))]

variable {n : ℕ}

/-- Exact separation of two inverse works under a common transcript. -/
def PairAt (q : ℝ) (L U : Form V) (f : Load V) (P : Plan V n) (γ : ℝ) : Prop :=
  ∃ G H x y, Fits L U G ∧ Fits L U H ∧ Same G H P ∧ G x = f ∧ H y = f ∧ f (x-y) = γ ∧
    Pos (H-G) ∧ (2*n+2 ≤ Module.finrank ℝ V → Unused q f G H)

theorem idle [FiniteDimensional ℝ V] (hb : PD B) (hd : B d d = 1) (hq : 1 < q) (hl : 0 < l) (ord : l < u) :
    PairAt q (slice B d 1 l) (slice B d (q^2) u) (B d) .done (spread l u) := by
  have gap := slice_gap hb hd hq ord
  refine ⟨_,_,_,_,endpoints gap (.inl rfl),endpoints gap (.inr rfl),trivial,
    slice_solve hd 1 hl,slice_solve hd _ (hl.trans ord),?_,gap,at_idle hb d q l u⟩
  simp only [map_sub,map_smul,smul_eq_mul,hd,mul_one,spread]

theorem Split.hidePair {J : W →ₗ[ℝ] V} {R : V →ₗ[ℝ] W} (s : Split B d w J R)
    (hb : PD B) (hq : 1 < q) (step : Step q l u m h) (e : W)
    (next : Load V → Plan V n) {γ : ℝ}
    (room : 2*(n+1)+2 ≤ Module.finrank ℝ V → 2*n+2 ≤ Module.finrank ℝ W)
    (child : PairAt q (slice (pull J B) e 1 (lo q)) (slice (pull J B) e (q^2) (hi q))
      (pull J B e) (simulate (known B d J R e m h) R (next (known B d J R e m h w))) γ) :
    PairAt q (slice B d 1 l) (slice B d (q^2) u) (B d) (.ask w next) (h^2 * γ) := by
  obtain ⟨G,H,x,y,g,k,same,hx,hy,diff,order,spare⟩ := child
  have invisible (A : Form W) : (known B d J R e m h + pull R A) w = known B d J R e m h w := by
    ext v
    simp only [LinearMap.add_apply,pull_eval,s.query,map_zero,LinearMap.zero_apply,add_zero]
  refine ⟨_,_,_,_,s.extend hb hq step g,s.extend hb hq step k,?_,
    s.lift step.1 h hx,s.lift step.1 h hy,?_,lifted_order _ _ order,
    fun big => s.unused (spare (room big)) m h⟩
  · rw [Same,invisible G,invisible H]
    exact ⟨rfl,simulated _ _ same⟩
  rw [map_sub,s.value,s.value,← diff,map_sub]
  ring

theorem unit_exists [FiniteDimensional ℝ V] (hb : PD B)
    (dim : 1 ≤ Module.finrank ℝ V) : ∃ e, B e e = 1 := by
  have hn : Nontrivial V := Module.finrank_pos_iff.mp dim
  obtain ⟨a,ne⟩ := exists_ne (0 : V)
  obtain ⟨_,e,_,he⟩ := One.unit_factor hb ne
  exact ⟨e,he⟩

/-- Every sequential policy admits a pair of exactly indistinguishable systems. -/
theorem adverse [FiniteDimensional ℝ V] (hq : 1 < q) (hb : PD B) (hd : B d d = 1)
    (hl : 0 < l) (ord : l < u) (step : Step q l u m h)
    (dim : 2*n+1 ≤ Module.finrank ℝ V) (P : Plan V n) :
    PairAt q (slice B d 1 l) (slice B d (q^2) u) (B d) P
      ((rate q^2)^n * spread l u) := by
  induction n generalizing V l u m h with
  | zero =>
    cases P
    rw [pow_zero,one_mul]
    exact idle hb hd hq hl ord
  | succ n ih =>
    cases P with
    | ask w next =>
      obtain ⟨R,s⟩ := hide hb hd w
      have small := enough (B := B) (d := d) (w := w) dim
      obtain ⟨e,he⟩ := unit_exists s.definite (by omega)
      have hp : 0 < lo q := by unfold lo; linarith
      have hu : lo q < hi q := by unfold hi; nlinarith
      have move := later_step hq
      have rec' := ih s.definite he hp hu move small
      have calc' : (rate q^2)^(n+1)*spread l u = h^2*((rate q^2)^n*spread (lo q) (hi q)) := by
        rw [pow_succ (rate q^2) n,mul_assoc,← step.2.2.2.2.2]
        ring
      rw [calc']
      exact s.hidePair hb hq step e next (extra (B := B) (d := d) (w := w)) (rec' _)

end DDM.Probes.Game
