module

public import DDM.Poisson
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
/-! A comparison principle on a rectangle. Only separate second derivatives
in the open rectangle and continuity up to the boundary are used. -/
open Set Filter Topology
noncomputable section
namespace DDM.Maximum

def Curves (u : ℝ → ℝ) (x a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 x, HasDerivAt u (g t) t) ∧ HasDerivAt g a x

def box (l r H : ℝ) := Icc l r ×ˢ Icc 0 H

def Harmonic (l r H : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u (box l r H) ∧
  ∀ x ∈ Ioo l r, ∀ y ∈ Ioo 0 H, ∃ a : ℝ,
    Curves (fun t => u (t,y)) x a ∧ Curves (fun t => u (x,t)) y (-a)

variable {v : ℝ → ℝ} {x y a l r H : ℝ} {u : ℝ × ℝ → ℝ}

theorem at_peak (hv : Curves v x a) (hm : IsLocalMax v x) : a ≤ 0 := by
  obtain ⟨g,hd,hg⟩ := hv
  have hx := hm.hasDerivAt_eq_zero hd.self_of_nhds
  by_contra! hp
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2.eventually (lt_mem_nhds hp)
  have step : ∀ᶠ t in 𝓝[>] x, HasDerivAt v (g t) t ∧ 0 < g t ∧ v t ≤ v x := by
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds, hs, self_mem_nhdsWithin,
      (show ∀ᶠ t in 𝓝 x, v t ≤ v x from hm).filter_mono nhdsWithin_le_nhds]
      with t ht pos xt hm'
    rw [slope_def_field, hx, sub_zero] at pos
    exact ⟨ht, (div_pos_iff_of_pos_right (sub_pos.mpr xt)).mp pos, hm'⟩
  obtain ⟨z, hz, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp step
  have entire (t : ℝ) (ht : t ∈ Icc x z) : HasDerivAt v (g t) t := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]; exact hd.self_of_nhds
    · exact (sub (show t ∈ Ioc x z from ⟨h,ht.2⟩)).1
  have xz : x < z := hz
  obtain ⟨w, hw, e⟩ := exists_hasDerivAt_eq_slope v g xz
    (fun t ht => (entire t ht).continuousAt.continuousWithinAt)
    (fun t ht => entire t ⟨ht.1.le, ht.2.le⟩)
  have pw := (sub (show w ∈ Ioc x z from ⟨hw.1,hw.2.le⟩)).2.1
  have pz := (sub (show z ∈ Ioc x z from ⟨xz,le_rfl⟩)).2.2
  rw [e] at pw
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr pz)
    (sub_nonneg.mpr xz.le))) pw

theorem negative (hv : Curves v x a) : Curves (fun t => -v t) x (-a) := by
  obtain ⟨g,hg,h⟩ := hv
  refine ⟨fun t => -g t, ?_, h.neg⟩
  filter_upwards [hg] with t ht
  exact ht.neg

theorem opposite (hu : Harmonic l r H u) : Harmonic l r H (fun z => -u z) := by
  refine ⟨hu.1.neg, ?_⟩
  intro s hs t ht
  obtain ⟨b, p, q⟩ := hu.2 s hs t ht
  exact ⟨-b, negative p, negative q⟩

theorem perturb (hv : Curves v x a) (m k ε : ℝ) :
    Curves (fun t => v t - (m*t+k) + ε*(t*t)) x (a+2*ε) := by
  obtain ⟨g,hg,h⟩ := hv
  refine ⟨fun t => g t - m + ε*(t+t), ?_, ?_⟩
  · filter_upwards [hg] with t ht
    have d := hasDerivAt_id' t
    have e := (ht.sub ((d.const_mul m).add_const k)).add ((d.mul d).const_mul ε)
    simp only [one_mul, mul_one] at e
    exact e
  · have d := hasDerivAt_id' x
    have e := (h.sub_const m).add ((d.add d).const_mul ε)
    rw [show ε*(1+1) = 2*ε by ring] at e
    exact e

theorem compare_line (hl : 0 ≤ l) (hu : Harmonic l r H u) (m k : ℝ)
    (bd : ∀ s ∈ Icc l r, ∀ t ∈ Icc 0 H, s=l ∨ s=r ∨ t=0 ∨ t=H → u (s,t) ≤ m*s+k)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc 0 H) : u (x,y) ≤ m*x+k := by
  by_contra! violation
  let ε := (u (x,y)-(m*x+k))/(r*r+1)
  have pos : 0 < r*r+1 := by nlinarith [sq_nonneg r]
  have ep : 0 < ε := div_pos (sub_pos.mpr violation) pos
  let F (z : ℝ × ℝ) := u z - (m*z.1+k) + ε*(z.1*z.1)
  have hi : ε*(r*r) < F (x,y) := by
    have e : ε*(r*r+1) = u (x,y)-(m*x+k) := div_mul_cancel₀ _ pos.ne'
    dsimp only [F]
    linarith only [e, ep, mul_nonneg ep.le (mul_self_nonneg x)]
  have cont : ContinuousOn F (box l r H) := by
    unfold F
    exact (hu.1.sub ((continuous_const.mul continuous_fst).add continuous_const).continuousOn).add
      (continuous_const.mul (continuous_fst.mul continuous_fst)).continuousOn
  have compact : IsCompact (box l r H) := isCompact_Icc.prod isCompact_Icc
  have here : (x,y) ∈ box l r H := ⟨hx,hy⟩
  obtain ⟨⟨s,t⟩,hs,hm⟩ := compact.exists_isMaxOn ⟨_,here⟩ cont
  have hsx : s ∈ Icc l r := hs.1
  have hty : t ∈ Icc 0 H := hs.2
  have inside : ¬(s=l ∨ s=r ∨ t=0 ∨ t=H) := by
    intro edge
    have q := bd s hsx t hty edge
    have sq := mul_self_le_mul_self (hl.trans hsx.1) hsx.2
    have top : F (s,t) ≤ ε*(r*r) :=
      (add_le_of_nonpos_left (sub_nonpos.mpr q)).trans (mul_le_mul_of_nonneg_left sq ep.le)
    exact hi.not_ge ((hm here).trans top)
  push Not at inside
  have isx : s ∈ Ioo l r := ⟨lt_of_le_of_ne hsx.1 (Ne.symm inside.1),
    lt_of_le_of_ne hsx.2 inside.2.1⟩
  have ity : t ∈ Ioo 0 H := ⟨lt_of_le_of_ne hty.1 (Ne.symm inside.2.2.1),
    lt_of_le_of_ne hty.2 inside.2.2.2⟩
  obtain ⟨b,one,two⟩ := hu.2 s isx t ity
  have mx : IsLocalMax (fun z => F (z,t)) s := by
    filter_upwards [Ioo_mem_nhds isx.1 isx.2] with z hz
    exact hm (show (z,t) ∈ box l r H from ⟨⟨hz.1.le,hz.2.le⟩,hty⟩)
  have my : IsLocalMax (fun z => u (s,z)) t := by
    filter_upwards [Ioo_mem_nhds ity.1 ity.2] with z hz
    have v := hm (show (s,z) ∈ box l r H from ⟨hsx,⟨hz.1.le,hz.2.le⟩⟩)
    exact (sub_le_sub_iff_right _).mp ((add_le_add_iff_right _).mp v)
  linarith only [at_peak (perturb one m k ε) mx, at_peak two my, ep]

theorem compare_abs (hl : 0 ≤ l) (hu : Harmonic l r H u) (m k : ℝ)
    (bd : ∀ s ∈ Icc l r, ∀ t ∈ Icc 0 H, s=l ∨ s=r ∨ t=0 ∨ t=H → |u (s,t)| ≤ m*s+k)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc 0 H) : |u (x,y)| ≤ m*x+k := by
  apply abs_le'.mpr
  exact ⟨compare_line hl hu m k (fun s i t j e => (le_abs_self _).trans (bd s i t j e)) hx hy,
    compare_line hl (opposite hu) m k
      (fun s i t j e => (neg_le_abs _).trans (bd s i t j e)) hx hy⟩

end DDM.Maximum
