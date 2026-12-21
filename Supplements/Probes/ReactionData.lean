module
public import ReactionForms

@[expose] public section
/-! Exact posterior bounds from work-conjugate reaction measurements. -/
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A B : Form V} {v : V} {y : Load V}

/-- Raw zero observations are allowed. A zero pivot with a nonzero column is not. -/
def Pivot (v : V) (f : Load V) : Prop := 0 ≤ f v ∧ (f v = 0 → f = 0)

def lower (L : Form V) (v : V) (y : Load V) := L + spike v (y - L v)
def upper (U : Form V) (v : V) (y : Load V) := U - spike v (U v - y)

def Legal (L U : Form V) (v : V) (y : Load V) : Prop :=
  Pivot v (y - L v) ∧ Pivot v (U v - y) ∧
    Pos (upper U v y - lower L v y)

theorem endpoints {D : Form V} (h : Pos (U-L)) (hl : D = L ∨ D = U) : Fits L U D := by
  rcases hl with e|e
  · subst D
    exact ⟨by convert (pos_zero (V := V)) using 1; abel, h⟩
  · subst D
    exact ⟨h, by convert (pos_zero (V := V)) using 1; abel⟩

theorem Pos.pivot (h : Pos A) (v : V) : Pivot v (A v) := ⟨h.2 v, h.zero_action⟩

theorem lower_short (A L : Form V) (v : V) :
    A - lower L v (A v) = short (A-L) v := by
  unfold lower short
  rw [LinearMap.sub_apply]
  abel

theorem upper_short (A U : Form V) (v : V) :
    upper U v (A v) - A = short (U-A) v := by
  unfold upper short
  rw [LinearMap.sub_apply]
  abel

theorem Fits.update (h : Fits L U A) (v : V) :
    Fits (lower L v (A v)) (upper U v (A v)) A := by
  unfold Fits
  rw [lower_short, upper_short]
  exact ⟨h.1.short_pos v,h.2.short_pos v⟩

theorem Fits.legal (h : Fits L U A) (v : V) : Legal L U v (A v) :=
  ⟨h.1.pivot v,h.2.pivot v,(h.update v).gap⟩

theorem Legal.columns (h : Legal L U v y) :
    lower L v y v = y ∧ upper U v y v = y := by
  constructor
  · rw [lower, LinearMap.add_apply, spike_action v _ h.1.2]
    abel
  · rw [upper, LinearMap.sub_apply, spike_action v _ h.2.1.2]
    abel

theorem Fits.fixed (h : Fits L U A) (e : U v = L v) : A v = L v := by
  have he := h.2.bounds v
  rw [e] at he
  have hz : (A-L) v v = 0 := sub_eq_zero.mpr (le_antisymm he (h.1.bounds v))
  exact sub_eq_zero.mp (h.1.zero_action hz)

theorem posterior (h : Legal L U v y) :
    Fits (lower L v y) (upper U v y) A ↔ Fits L U A ∧ A v = y := by
  constructor
  · intro he
    obtain ⟨l,u⟩ := h.columns
    refine ⟨⟨?_,?_⟩,(he.fixed (u.trans l.symm)).trans l⟩
    · convert he.1.sum (spike_pos h.1.1) using 1
      unfold lower
      abel
    · convert he.2.sum (spike_pos h.2.1.1) using 1
      unfold upper
      abel
  rintro ⟨ha,rfl⟩
  exact ha.update v

/-- Feasibility of a new column is decided from the old endpoints and data alone. -/
theorem legal_iff :
    Legal L U v y ↔ ∃ A, Fits L U A ∧ A v = y := by
  constructor
  · intro h
    exact ⟨_, (posterior h).mp (endpoints h.2.2 (Or.inl rfl))⟩
  rintro ⟨A,ha,rfl⟩
  exact ha.legal v

abbrev Samples (V : Type*) [AddCommGroup V] [Module ℝ V] := List (V × Load V)

/-- Reject at the first infeasible observation, including the empty prior check. -/
def condition (L U : Form V) (data : Samples V) : Option (Form V × Form V) := by
  classical
  exact match data with
  | [] => if Pos (U-L) then some (L,U) else none
  | (v,y) :: xs =>
    if Legal L U v y then condition (lower L v y) (upper U v y) xs else none

def Agrees (A : Form V) (xs : Samples V) : Prop := ∀ p ∈ xs, A p.1 = p.2

theorem condition_exact {xs : Samples V} {P Q : Form V}
    (hc : condition L U xs = some (P,Q)) :
    Pos (Q-P) ∧ ∀ A, Fits P Q A ↔ Fits L U A ∧ Agrees A xs := by
  induction xs generalizing L U with
  | nil =>
    rw [condition] at hc
    split at hc
    · cases hc
      exact ⟨by assumption, fun A => by simp [Agrees]⟩
    contradiction
  | cons p xs ih =>
    obtain ⟨v,y⟩ := p
    rw [condition] at hc
    split at hc
    · rename_i h
      obtain ⟨hp,hs⟩ := ih hc
      refine ⟨hp,fun A => ?_⟩
      rw [hs,posterior h]
      simp only [Agrees,List.forall_mem_cons,and_assoc]
    contradiction

theorem condition_reject {xs : Samples V} :
    condition L U xs = none ↔ ¬ ∃ A, Fits L U A ∧ Agrees A xs := by
  constructor
  · intro hc
    rintro ⟨A,hA,ha⟩
    induction xs generalizing L U with
    | nil =>
      rw [condition, ite_eq_left hA.gap] at hc
      contradiction
    | cons p xs ih =>
      obtain ⟨v,y⟩ := p
      have hy : A v = y := ha (v,y) (List.mem_cons_self)
      subst y
      rw [condition, ite_eq_left (hA.legal v)] at hc
      exact ih hc (hA.update v) (fun p hp => ha p (List.mem_cons_of_mem _ hp))
  intro h
  cases hc : condition L U xs with
  | none => rfl
  | some p =>
    obtain ⟨P,Q⟩ := p
    obtain ⟨hp,hs⟩ := condition_exact hc
    exact False.elim (h ⟨P,(hs P).mp (endpoints hp (Or.inl rfl))⟩)

end DDM.Probes
