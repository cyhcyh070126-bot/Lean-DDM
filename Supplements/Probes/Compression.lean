module
public import EnergyBalance
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]

variable {D N M : Form X} {B F : Form V}

def pull (E : V →ₗ[ℝ] X) (D : Form X) : Form V := LinearMap.BilinForm.comp D E E

theorem pull_eval (E : V →ₗ[ℝ] X) (D : Form X) (v w : V) :
    pull E D v w = D (E v) (E w) := rfl

theorem pull_sub (E : V →ₗ[ℝ] X) (N M : Form X) :
    pull E (N-M) = pull E N - pull E M := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

theorem Pos.pullback (hd : Pos D) (E : V →ₗ[ℝ] X) : Pos (pull E D) :=
  ⟨⟨fun v w => hd.1.eq (E v) (E w)⟩, fun _ => hd.2 _⟩

/-- A D-orthogonal projection through E, with no rank condition on either map. -/
theorem project [FiniteDimensional ℝ V] (hd : Pos D) (E : V →ₗ[ℝ] X) :
    ∃ R : X →ₗ[ℝ] V, ∀ z v, D (E (R z)) (E v) = D z (E v) := by
  let C := pull E D
  let T := E.dualMap.comp D
  have hc : Pos C := hd.pullback E
  have mem (z : X) : T z ∈ (LinearMap.flip C).range := by
    rw [← LinearMap.dualAnnihilator_ker_eq_range_flip,Submodule.mem_dualAnnihilator]
    intro v hv
    have hv' : C v = 0 := hv
    have e : D (E v) (E v) = 0 := by change C v v = 0; rw [hv',LinearMap.zero_apply]
    change D z (E v) = 0
    rw [hd.1.eq z,hd.zero_action e,LinearMap.zero_apply]
  let pr := Module.Projective.of_basis (Module.Basis.ofVectorSpace ℝ ↥(LinearMap.flip C).range)
  obtain ⟨s,hs⟩ := (LinearMap.flip C).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  let p := T.codRestrict (LinearMap.flip C).range mem
  refine ⟨s.comp p,fun z v => ?_⟩
  have e : (LinearMap.flip C) (s (p z)) = T z :=
    congrArg Subtype.val (LinearMap.congr_fun hs (p z))
  change C (s (p z)) v = T z v
  rw [hc.1.eq]
  exact LinearMap.congr_fun e v

theorem projection_bound (hd : Pos D) {E : V →ₗ[ℝ] X} {R : X →ₗ[ℝ] V}
    (proj : ∀ z v, D (E (R z)) (E v) = D z (E v)) (z : X) :
    D (E (R z)) (E (R z)) ≤ D z z := by
  have h := hd.2 (z-E (R z))
  simp only [map_sub,LinearMap.sub_apply,hd.1.eq (E (R z)) z] at h
  linarith only [h,proj z (R z)]

theorem fixed_action {E : V →ₗ[ℝ] X} {R : X →ₗ[ℝ] V}
    (proj : ∀ z v, D (E (R z)) (E v) = D z (E v))
    (hf : Pos F) (hg : Pos (pull E D-F)) (v : V) :
    F (R (E v)) = F v := by
  let w := R (E v) - v
  have e : pull E D w w = 0 := by
    change D (E (R (E v) - v)) (E w) = 0
    have e := proj (E v) w
    rw [map_sub E (R (E v)) v,map_sub D,LinearMap.sub_apply]
    rw [map_sub E (R (E v)) v] at e
    exact sub_eq_zero.mpr e
  have he : F w w = 0 := le_antisymm ((hg.bounds w).trans_eq e) (hf.2 _)
  have eq := hf.zero_action he
  exact sub_eq_zero.mp ((map_sub F (R (E v)) v).symm.trans eq)

/-- Every positive form below a compression has a dominated lift. -/
theorem lift_below [FiniteDimensional ℝ V] (hd : Pos D) (E : V →ₗ[ℝ] X)
    (hf : Pos F) (hg : Pos (pull E D-F)) :
    ∃ G, Pos G ∧ Pos (D-G) ∧ pull E G = F := by
  obtain ⟨R,hR⟩ := project hd E
  have hp := hf.pullback R
  refine ⟨pull R F,hp,⟨?_,?_⟩,?_⟩
  · constructor
    intro x y
    simp only [LinearMap.sub_apply,hd.1.eq x y,hp.1.eq x y]
  · intro z
    exact sub_nonneg.mpr ((hg.bounds (R z)).trans (projection_bound hd hR z))
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [pull_eval,pull_eval,fixed_action hR hf hg,hf.1.eq x,
    fixed_action hR hf hg,hf.1.eq y x]

theorem compress_interval [FiniteDimensional ℝ V] (hd : Pos (M-N)) (E : V →ₗ[ℝ] X) :
    Fits (pull E N) (pull E M) F ↔ ∃ G, Fits N M G ∧ pull E G = F := by
  constructor
  · intro h
    have hg : Pos (pull E (M-N) - (F-pull E N)) := by
      rw [pull_sub]
      convert h.2 using 1
      abel
    obtain ⟨G,hp,hq,he⟩ := lift_below hd E h.1 hg
    refine ⟨N+G,⟨?_,?_⟩,?_⟩
    · convert hp using 1
      abel
    · convert hq using 1
      abel
    have e : pull E (N+G) = pull E N + pull E G := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      rfl
    rw [e,he]
    abel
  rintro ⟨G,h,rfl⟩
  exact ⟨by rw [← pull_sub]; exact h.1.pullback E,
    by rw [← pull_sub]; exact h.2.pullback E⟩

end DDM.Probes
