import Lean
import SchwarzPatch

/- Sweep bounds for arbitrary finite covers, including repeated visits. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace WeightedSweep
open Matrix Finset WeightedRows SchwarzPatch
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : Matrix ι ι ℝ} {w x : ι → ℝ} {μ R ε θ : ℝ} {s : κ → Finset ι}
  {solve : κ → (ι → ℝ) → ι → ℝ}

theorem visits (hd : dominant A w μ) (he : 0 ≤ ε) (hlt : μ+ε < 1)
    (hr : 0 ≤ R)
    (ht : ∀ j z, inside w z R → localTest A w (s j) ε R z (solve j z))
    (order : List κ) (hx : inside w x R) :
    inside w (order.foldl (fun z j => solve j z) x) R ∧
    ∀ i, ((∃ j ∈ order, i ∈ s j) ∨ |x i| ≤ (μ+ε)*R*w i) →
      |order.foldl (fun z j => solve j z) x i| ≤ (μ+ε)*R*w i := by
  induction order generalizing x with
  | nil => exact ⟨hx, fun i hi => hi.resolve_left (by simp)⟩
  | cons j tail ih =>
    have htj := ht j x hx
    obtain ⟨hu, hv⟩ := shrink hd he hlt hr hx htj
    obtain ⟨h1, h2⟩ := ih hu
    refine ⟨h1, fun i hi => h2 i ?_⟩
    by_cases hm : i ∈ s j
    · exact Or.inr (hv i hm)
    · rcases hi with ⟨k, hk, hi⟩ | hi
      · rcases List.mem_cons.mp hk with rfl | htail
        · exact (hm hi).elim
        · exact Or.inl ⟨k, htail, hi⟩
      · exact Or.inr (by rw [htj.1 i hm]; exact hi)

theorem multiplicative (hd : dominant A w μ) (he : 0 ≤ ε) (hlt : μ+ε < 1)
    (hr : 0 ≤ R) (hx : inside w x R)
    (ht : ∀ j z, inside w z R → localTest A w (s j) ε R z (solve j z))
    {order : List κ} (cover : ∀ i, ∃ j ∈ order, i ∈ s j) :
    inside w (order.foldl (fun z j => solve j z) x) ((μ+ε)*R) :=
  fun i => (visits hd he hlt hr ht order hx).2 i (.inl (cover i))

def blend (parts : ι → Finset κ) (θ : ℝ) (x : ι → ℝ) (y : κ → ι → ℝ) (i : ι) :=
  (1-θ*(parts i).card)*x i + θ * ∑ j ∈ parts i, y j i

theorem additive (hd : dominant A w μ) (he : 0 ≤ ε) (hlt : μ+ε < 1)
    (hr : 0 ≤ R) (hx : inside w x R) (hθ : 0 ≤ θ)
    {y : κ → ι → ℝ} (ht : ∀ j, localTest A w (s j) ε R x (y j))
    {parts : ι → Finset κ} (active : ∀ i j, j ∈ parts i → i ∈ s j)
    (cover : ∀ i, (parts i).Nonempty)
    (damp : ∀ i, θ * (parts i).card ≤ 1) :
    inside w (blend parts θ x y) ((1-θ*(1-μ-ε))*R) := by
  intro i
  have hm : (1:ℝ) ≤ (parts i).card := by exact_mod_cast card_pos.mpr (cover i)
  have hs : |∑ j ∈ parts i, y j i| ≤ (parts i).card * ((μ+ε)*R*w i) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => (shrink hd he hlt hr hx (ht j)).2 i (active i j hj)
  unfold blend
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (damp i)), abs_of_nonneg hθ]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr (damp i)))
    (mul_le_mul_of_nonneg_left hs hθ)).trans ?_
  have hpos := mul_nonneg (mul_nonneg hθ (sub_nonneg.mpr hm))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt.le) hr) (hd i).1.le)
  linarith

end WeightedSweep

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `WeightedSweep)
  unless names.contains `WeightedSweep.multiplicative && names.contains `WeightedSweep.additive do
    throwError "Missing companion declarations"
  let sorted := fun (xs : Array Name) => (xs.map Name.toString).qsort (· < ·)
  for n in names do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    let body ← match ci with
      | .thmInfo t => pure t.value
      | .defnInfo d => pure d.value
      | _ => throwError "Unexpected declaration kind for {n}"
    let record := Json.mkObj [
      ("id", toJson n.toString), ("axioms", toJson (sorted axs)),
      ("typeRefs", toJson (sorted ci.type.getUsedConstants)),
      ("bodyRefs", toJson (sorted body.getUsedConstants))]
    IO.println ("SWEEPS " ++ record.compress)

#print axioms WeightedSweep.multiplicative
#print axioms WeightedSweep.additive
