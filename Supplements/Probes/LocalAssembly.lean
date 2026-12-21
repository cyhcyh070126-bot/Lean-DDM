module
public import TrialEnergy

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]


theorem solve_load [FiniteDimensional ℝ V] {M : Form V}
    (h : ∀ v, v ≠ 0 → 0 < M v v) (f : Load V) : ∃ y, M y = f := by
  have nd : M.Nondegenerate := by
    constructor <;> intro v hv <;> by_contra hn <;> exact (h v hn).ne' (hv v)
  exact (M.toDual nd).surjective f

theorem finite_trial [FiniteDimensional ℝ V] {L U : Form V}
    (hl : Pos L) (hd : Pos (U-L)) (hp : ∀ v, v ≠ 0 → 0 < L v v)
    (f : Load V) (x : V) (B : ℝ) :
    (∀ A y, Fits L U A → A y = f → loss A x y ≤ B) ↔
    ∀ v, envelope L U f x v ≤ B :=
  trial_iff hl hd (fun _ h => solve_load (fun v hn => (hp v hn).trans_le (h.1.bounds v)) f) x B

variable {ι : Type*} [Fintype ι] {W : ι → Type*}
variable [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
variable (R : ∀ i, V →ₗ[ℝ] W i) (L U : ∀ i, Form (W i))

/-- Trace transfer on the trial and test sides uses the same map. -/
def assemble (A : ∀ i, Form (W i)) : Form V :=
  ∑ i, LinearMap.BilinForm.comp (A i) (R i) (R i)

theorem assemble_apply (A : ∀ i, Form (W i)) (x g : V) :
    assemble R A x g = ∑ i, A i (R i x) (R i g) := by
  rw [assemble,LinearMap.BilinForm.sum_apply]
  rfl

theorem assemble_pos {A : ∀ i, Form (W i)} (h : ∀ i, Pos (A i)) :
    Pos (assemble R A) := by
  constructor
  · constructor
    intro x y
    rw [assemble_apply,assemble_apply]
    exact Finset.sum_congr rfl (fun i _ => (h i).1.eq _ _)
  intro v
  rw [assemble_apply]
  exact Finset.sum_nonneg (fun i _ => (h i).2 _)

def support (x g : V) : ℝ :=
  ∑ i, (center (L i) (U i) (R i x) (R i g) +
    radius (U i - L i) (R i x) (R i g))

theorem simultaneous {A : ∀ i, Form (W i)} (h : ∀ i, Fits (L i) (U i) (A i)) (x g : V) :
    assemble R A x g ≤ support R L U x g := by
  rw [assemble_apply,support]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(abs_le.mp ((h i).work (R i x) (R i g))).2]

theorem realize_support (hd : ∀ i, Pos (U i-L i)) (x g : V) :
    ∃ A, (∀ i, Fits (L i) (U i) (A i)) ∧ assemble R A x g = support R L U x g := by
  have e := fun i => (work_extremes (hd i) (R i x) (R i g)).1
  let A := fun i => Classical.choose (e i)
  have h := fun i => Classical.choose_spec (e i)
  refine ⟨A,fun i => (h i).1,?_⟩
  rw [assemble_apply,support]
  exact Finset.sum_congr rfl (fun i _ => (h i).2)

/-- The exact test uses one common global v, with independent local
responses. Only the assembled lower form has to be positive definite. -/
theorem network_trial [FiniteDimensional ℝ V] (hl : ∀ i, Pos (L i)) (hd : ∀ i, Pos (U i-L i))
    (hp : ∀ v, v ≠ 0 → 0 < assemble R L v v) (f : Load V) (x : V) (B : ℝ) :
    (∀ A y, (∀ i, Fits (L i) (U i) (A i)) → assemble R A y = f →
      loss (assemble R A) x y ≤ B) ↔
    ∀ v, support R L U (x+v) (x-v) - 2*f (x-v) ≤ B := by
  constructor
  · intro ok v
    obtain ⟨A,ha,he⟩ := realize_support R L U hd (x+v) (x-v)
    have pos : ∀ w, w ≠ 0 → 0 < assemble R A w w := by
      intro w hn
      apply (hp w hn).trans_le
      rw [assemble_apply,assemble_apply]
      exact Finset.sum_le_sum (fun i _ => (ha i).1.bounds _)
    obtain ⟨y,hy⟩ := solve_load pos f
    have h := assemble_pos R (fun i => (hl i).plus_gap (ha i).1)
    rw [← he]
    change increment (assemble R A) f x v ≤ B
    rw [potential_gap h hy]
    exact (sub_le_self _ (h.2 (v-y))).trans (ok A y ha hy)
  intro cond A y ha hy
  have h := assemble_pos R (fun i => (hl i).plus_gap (ha i).1)
  have e := potential_gap h hy x y
  rw [show loss (assemble R A) y y = 0 by simp [loss],sub_zero] at e
  rw [← e,increment]
  linarith only [cond y,simultaneous R L U ha (x+y) (x-y)]

end DDM.Probes
