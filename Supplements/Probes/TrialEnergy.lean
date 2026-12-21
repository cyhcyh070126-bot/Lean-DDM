module
public import EnergyMinimax
public import WorkRadius

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A D : Form V} {x y z : V} {t : ℝ} {f : Load V}

/-- The difference of twice the potential at x and v. -/
def increment (A : Form V) (f : Load V) (x v : V) := A (x+v) (x-v) - 2*f (x-v)

def envelope (L U : Form V) (f : Load V) (x v : V) :=
  center L U (x+v) (x-v) + radius (U-L) (x+v) (x-v) - 2*f (x-v)

theorem potential_gap (hp : Pos A) (hy : A y = f) (x v : V) :
    increment A f x v = loss A x y - loss A v y := by
  simp only [increment,loss,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    hp.1.eq x v,hp.1.eq x y,hp.1.eq v y,hy]
  ring

theorem envelope_upper (hl : Pos L) (h : Fits L U A) (hy : A y = f) (x v : V) :
    loss A x y - loss A v y ≤ envelope L U f x v := by
  rw [← potential_gap (hl.plus_gap h.1) hy]
  unfold increment envelope
  exact by linarith only [(abs_le.mp (h.work (x+v) (x-v))).2]

theorem envelope_exact (hl : Pos L) (hd : Pos (U-L))
    (solve : ∀ A, Fits L U A → ∃ y, A y = f) (x v : V) :
    ∃ M y, Fits L U M ∧ M y = f ∧
      loss M x y - loss M v y = envelope L U f x v := by
  obtain ⟨M,hm,he⟩ := (work_extremes hd (x+v) (x-v)).1
  obtain ⟨u,hu⟩ := solve M hm
  refine ⟨M,u,hm,hu,?_⟩
  rw [← potential_gap (hl.plus_gap hm.1) hu,increment,he]
  rfl

/-- For each test the adverse operator can differ. No exchange of a
minimum and a maximum, discretization of tests or training law is used. -/
theorem trial_iff (hl : Pos L) (hd : Pos (U-L))
    (solve : ∀ A, Fits L U A → ∃ y, A y = f) (x : V) (B : ℝ) :
    (∀ A y, Fits L U A → A y = f → loss A x y ≤ B) ↔
    ∀ v, envelope L U f x v ≤ B := by
  constructor
  · intro ok v
    obtain ⟨M,u,hm,hu,he⟩ := envelope_exact hl hd solve x v
    rw [← he]
    exact (sub_le_self _ ((hl.plus_gap hm.1).2 (v-u))).trans (ok _ _ hm hu)
  intro tests M u hm hu
  have hh := envelope_upper hl hm hu x u
  simpa only [loss,sub_self,map_zero,LinearMap.zero_apply,sub_zero] using hh.trans (tests u)

end DDM.Probes
