module
public import GameLift
public import GameTree

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {B : Form V} {d w : V} {q l u m h : ℝ}

/-- One unused direction allows an attained energy lower bound. -/
def Unused (q : ℝ) (f : Load V) (G H : Form V) : Prop :=
  ∃ z, f z = 0 ∧ G z z = 1 ∧ H z z = q^2

theorem at_idle [FiniteDimensional ℝ V] (hb : PD B) (d : V) (q l u : ℝ)
    (dim : 2 ≤ Module.finrank ℝ V) :
    Unused q (B d) (slice B d 1 l) (slice B d (q^2) u) := by
  have ne : ∃ x : V, x ≠ 0 ∧ B d x = 0 := by
    by_contra! hn
    have inj : Function.Injective (B d) := by
      intro a b e
      by_contra h
      exact hn (a-b) (sub_ne_zero.mpr h) (by rw [map_sub,e,sub_self])
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_self] at le
    omega
  obtain ⟨x,hx,hz⟩ := ne
  obtain ⟨r,z,h,hu⟩ := One.unit_factor hb hx
  have hr : r ≠ 0 := fun h0 => hx (by rw [h,h0,zero_smul])
  rw [h,map_smul,smul_eq_mul] at hz
  have eq := (mul_eq_zero.mp hz).resolve_left hr
  refine ⟨z,eq,?_,?_⟩ <;> rw [slice_apply,eq,hu] <;> ring

variable {J : W →ₗ[ℝ] V} {R : V →ₗ[ℝ] W} {e : W} {G H : Form W}

theorem Split.unused (s : Split B d w J R) (a : Unused q (pull J B e) G H) (m h : ℝ) :
    Unused q (B d) (known B d J R e m h + pull R G) (known B d J R e m h + pull R H) := by
  obtain ⟨z,h0,hg,hh⟩ := a
  refine ⟨J z,s.orth _,?_,?_⟩
  · rw [known_value,s.vanish,LinearMap.zero_apply,s.orth,s.back,h0,hg]
    ring
  · rw [known_value,s.vanish,LinearMap.zero_apply,s.orth,s.back,h0,hh]
    ring

theorem lifted_order (K : Form V) (R : V →ₗ[ℝ] W) (hg : Pos (H-G)) :
    Pos (K+pull R H - (K+pull R G)) := by
  have p := hg.pullback R
  rw [pull_sub] at p
  convert p using 1
  abel

theorem extra [FiniteDimensional ℝ V] {n : ℕ} (dim : 2*(n+1)+2 ≤ Module.finrank ℝ V) :
    2*n+2 ≤ Module.finrank ℝ ↥(hiddenSpace B d w) := by
  let T := (B d).prod (B w)
  have hr := T.finrank_range_add_finrank_ker
  have le := T.range.finrank_le
  have eq : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  change 2*n+2 ≤ Module.finrank ℝ ↥T.ker
  omega

end DDM.Probes.Game
