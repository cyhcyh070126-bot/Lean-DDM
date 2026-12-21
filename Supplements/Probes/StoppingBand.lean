module
public import EnergyMinimax

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A D : Form V} {a b y z : V} {t : ℝ} {f : Load V}

theorem potential (hp : Pos A) (hy : A y = f) (x : V) :
    loss A x y = A x x - 2*f x + f y := by
  simp only [loss,map_sub,LinearMap.sub_apply,hp.1.eq x y,hy]
  ring

theorem compliance_order (hl : Pos L) (hd : Pos (U-L)) (ha : L a = f) (hb : U b = f) :
    f b ≤ f a := by
  have h := compliance_nonneg hl hd ha hb
  rw [(compliance hl hd ha hb).1,map_sub] at h
  exact sub_nonneg.mp h

/-- The uncertainty in the loss of a measured trial is exactly the
remaining compliance width. The endpoints are feasible operators. -/
theorem stopped_band (hl : Pos L) (hd : Pos (U-L)) (ha : L a = f) (hb : U b = f)
    {x : V} (hx : U x = L x) :
    (∀ A y, Fits L U A → A y = f → loss U x b ≤ loss A x y ∧ loss A x y ≤ loss L x a) ∧
    loss L x a - loss U x b = f (a-b) := by
  rw [potential hl ha,potential (hl.plus_gap hd) hb,hx,map_sub]
  refine ⟨?_,by ring⟩
  intro M u h hu
  have hm := hl.plus_gap h.1
  rw [potential hm hu,h.fixed hx]
  exact ⟨add_le_add_right (compliance_order hm h.2 hu hb) _,
    add_le_add_right (compliance_order hl h.1 ha hu) _⟩

/-- A complete reaction at the candidate makes the worst-case pass/fail
decision attainable by solving just the updated lower system. -/
theorem stop_iff {x : V} {z : Load V} (hl : Pos L) (hz : Legal L U x z)
    (ha : lower L x z a = f) (B : ℝ) :
    (∀ A y, Fits L U A → A x = z → A y = f → loss A x y ≤ B) ↔
      loss (lower L x z) x a ≤ B := by
  have ha0 := (posterior hz).mp (endpoints hz.2.2 (.inl rfl))
  constructor
  · exact fun ok => ok _ _ ha0.1 ha0.2 ha
  intro hlow M u h hu eq
  have hm := (posterior hz).mpr ⟨h,hu⟩
  have hp := hl.plus_gap ha0.1.1
  rw [potential (hl.plus_gap h.1) eq,hu]
  rw [potential hp ha,hz.columns.1] at hlow
  exact (add_le_add_right (compliance_order hp hm.1 ha eq) _).trans hlow

end DDM.Probes
