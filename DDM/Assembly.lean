module

public import DDM.MatrixEnergy

@[expose] public section
/-! Common trace coordinates. Contributions may be positive semidefinite.
One anchor N must act positively on every nonzero trace. -/
open Matrix Filter Topology
noncomputable section
namespace DDM.Assembly
open DDM.Interface DDM.MatrixEnergy

variable {J I : Type*} [Fintype J]

theorem reactions (s : Finset I) (D : I → Matrix J J ℝ) (c : I → J → ℝ) (x : J → ℝ) :
    (∑ i ∈ s, reaction (D i) (c i) x) =
    reaction (∑ i ∈ s, D i) (∑ i ∈ s, c i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reaction]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih]
    simp only [reaction,add_mulVec]
    abel

variable [DecidableEq J] {N : Matrix J J ℝ} {Λ η ω : ℝ}

theorem assembled_limit (s : Finset I) (D : I → Matrix J J ℝ)
    (hn : N.PosDef) (hd : ∀ i ∈ s, (D i).PosSemidef) (hΛ : 1 ≤ Λ)
    (upper : ∀ u, Q (N + ∑ i ∈ s, D i) u ≤ Λ * Q N u)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b : J → ℝ) (c : I → J → ℝ) (learn : ℕ → (J → ℝ) → J → ℝ) (init : J → ℝ) :
    ∃! z, reaction N b z + (∑ i ∈ s, reaction (D i) (c i) z) = 0 ∧
      Tendsto (fun n => Q (N + ∑ i ∈ s, D i)
        (loop N (∑ i ∈ s, D i) b (∑ i ∈ s, c i) η ω learn init n - z)) atTop (𝓝 0) := by
  simp only [reactions]
  exact closed_loop hn (posSemidef_sum s hd) hΛ upper hη hw hs b _ learn init

end DDM.Assembly
