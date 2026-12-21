module
public import ProbeGain

@[expose] public section
/-! Exact information budgets for any family of mixed virtual works.
A fixed policy fixes its probes, not its final prediction. -/
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
variable {L U D E : Form V}

def worst (D : Form V) : List V → Form V
  | [] => D
  | v :: vs => worst (short D v) vs

theorem worst_pos (h : Pos D) (vs : List V) : Pos (worst D vs) := by
  induction vs generalizing D with
  | nil => exact h
  | cons v vs ih => exact ih (h.short_pos v)

theorem worst_mono (hd : Pos D) (he : Pos (E-D)) (vs : List V) :
    Pos (worst E vs - worst D vs) := by
  induction vs generalizing D E with
  | nil => exact he
  | cons v vs ih => exact ih (hd.short_pos v) (short_mono hd he v)

variable (x g : ι → V) (ε : ι → ℝ)

/-- All forecasts must work for the same unknown operator. -/
def Predict (L U : Form V) : Prop :=
  ∃ p : ι → ℝ, ∀ A, Fits L U A → ∀ i, |A (x i) (g i) - p i| ≤ ε i

def Covered (D : Form V) : Prop :=
  ∀ i, radius D (x i) (g i) ≤ ε i

theorem predict_iff (h : Pos (U-L)) :
    Predict x g ε L U ↔ Covered x g ε (U-L) := by
  constructor
  · rintro ⟨p,hp⟩ i
    have he := (guarantee_iff h (x i) (g i) (p i) (ε i)).mp
      (fun A ha => hp A ha i)
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans he
  intro hc
  exact ⟨fun i => center L U (x i) (g i), fun _ ha i =>
    (ha.work (x i) (g i)).trans (hc i)⟩

theorem covered_mono (hd : Pos D) (he : Pos (E-D)) (hc : Covered x g ε E) :
    Covered x g ε D :=
  fun i => (radius_mono hd he _ _).trans (hc i)

/-- Each adversarial answer is an entire feasible column, revealed before the next choice. -/
def Fixed : List V → Form V → Form V → Prop
  | [], L, U => Predict x g ε L U
  | v :: vs, L, U =>
    ∀ y, Legal L U v y → Fixed vs (lower L v y) (upper U v y)

def Adaptive (allow : V → Prop) : ℕ → Form V → Form V → Prop
  | 0, L, U => Predict x g ε L U
  | n+1, L, U => ∃ v, allow v ∧ ∀ y, Legal L U v y →
    Adaptive allow n (lower L v y) (upper U v y)

/-- Equality, not just a sufficient design test. The lower bound follows the midpoint. -/
theorem fixed_iff (h : Pos (U-L)) (vs : List V) :
    Fixed x g ε vs L U ↔ Covered x g ε (worst (U-L) vs) := by
  induction vs generalizing L U with
  | nil => exact predict_iff x g ε h
  | cons v vs ih =>
    rw [Fixed,worst]
    constructor
    · intro f
      have hmid := (midpoint_fits h).legal v
      have b := (ih hmid.2.2).mp (f _ hmid)
      rw [← midpoint_gap]
      exact b
    intro hbound y hy
    apply (ih hy.2.2).mpr
    obtain ⟨A,ha,rfl⟩ := legal_iff.mp hy
    exact covered_mono x g ε (worst_pos hy.2.2 vs)
      (worst_mono hy.2.2 (ha.after_le v) vs) hbound

variable (allow : V → Prop)

/-- Read a schedule off the midpoint branch of a successful policy. -/
theorem midpoint_schedule (h : Pos (U-L)) {n : ℕ}
    (f : Adaptive x g ε allow n L U) :
    ∃ vs : List V, vs.length = n ∧ (∀ v ∈ vs, allow v) ∧
      Covered x g ε (worst (U-L) vs) := by
  induction n generalizing L U with
  | zero => exact ⟨[],rfl,by simp,(predict_iff x g ε h).mp f⟩
  | succ n ih =>
    rw [Adaptive] at f
    obtain ⟨v,hv,policy⟩ := f
    have hy := (midpoint_fits h).legal v
    obtain ⟨vs,len,mem,success⟩ := ih hy.2.2 (policy _ hy)
    refine ⟨v :: vs,by simp [len],?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro hv mem
    rw [worst,← midpoint_gap]
    exact success

theorem use_schedule {vs : List V} (mem : ∀ v ∈ vs, allow v)
    (f : Fixed x g ε vs L U) : Adaptive x g ε allow vs.length L U := by
  induction vs generalizing L U with
  | nil => exact f
  | cons v vs ih =>
    rw [List.length_cons,Adaptive]
    rw [Fixed] at f
    rw [List.forall_mem_cons] at mem
    exact ⟨v,mem.1,fun y hy => ih mem.2 (f y hy)⟩

/-- Adaptive choice cannot improve this deterministic worst-case budget, even for
a restricted dictionary of complete-column probes and simultaneous tolerances. -/
theorem adaptive_iff (h : Pos (U-L)) (n : ℕ) :
    Adaptive x g ε allow n L U ↔
      ∃ vs : List V, vs.length = n ∧ (∀ v ∈ vs, allow v) ∧
        Covered x g ε (worst (U-L) vs) := by
  refine ⟨midpoint_schedule x g ε allow h,?_⟩
  rintro ⟨vs,rfl,mem,bound⟩
  exact use_schedule x g ε allow mem ((fixed_iff x g ε h vs).mpr bound)

theorem no_adaptive_gain (h : Pos (U-L)) (n : ℕ) :
    Adaptive x g ε allow n L U ↔
      ∃ vs : List V, vs.length = n ∧ (∀ v ∈ vs, allow v) ∧ Fixed x g ε vs L U := by
  simp only [adaptive_iff x g ε allow h n, fixed_iff x g ε h]

end DDM.Probes
