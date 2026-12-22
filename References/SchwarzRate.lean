import Lean
import WeightedSweep

/- Convergence from every initial error, with a row-residual allowance. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SchwarzRate
open WeightedRows SchwarzPatch WeightedSweep Filter Topology
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : Matrix ι ι ℝ} {w : ι → ℝ} {μ ε θ : ℝ} {s : κ → Finset ι}
  {solve : κ → (ι → ℝ) → ι → ℝ}

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem powers {f : (ι → ℝ) → ι → ℝ} {q R : ℝ} (hq : 0 ≤ q)
    (con : ∀ r, 0 ≤ r → ∀ z, inside w z r → inside w (f z) (q*r))
    {x : ι → ℝ} (hr : 0 ≤ R) (hx : inside w x R) (n : ℕ) :
    inside w (f^[n] x) (q^n*R) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact con _ (mul_nonneg (pow_nonneg hq n) hr) _ ih

omit [DecidableEq ι] in
theorem limit {f : (ι → ℝ) → ι → ℝ} {q : ℝ} (hw : ∀ i, 0 < w i)
    (hq : 0 ≤ q) (hl : q < 1)
    (con : ∀ r, 0 ≤ r → ∀ z, inside w z r → inside w (f z) (q*r))
    (x : ι → ℝ) : Tendsto (fun n => f^[n] x) atTop (𝓝 0) := by
  obtain ⟨r, hr, hx, _⟩ := WeightedRows.maximum hw x
  rw [tendsto_pi_nhds]
  intro i
  have h : Tendsto (fun n : ℕ => q^n*r*w i) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).mul_const r).mul_const (w i)
  have hx1 (n : ℕ) := abs_le.mp (powers hq con hr hx n i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.neg) h
    (fun n => (hx1 n).1) (fun n => (hx1 n).2)

def acceptable (A : Matrix ι ι ℝ) (w : ι → ℝ) (s : κ → Finset ι) (ε : ℝ)
    (solve : κ → (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ R, 0 ≤ R → ∀ j z, inside w z R → localTest A w (s j) ε R z (solve j z)

def parallelStep (solve : κ → (ι → ℝ) → ι → ℝ) (parts : ι → Finset κ)
    (θ : ℝ) (x : ι → ℝ) := blend parts θ x (fun j => solve j x)

def successive (solve : κ → (ι → ℝ) → ι → ℝ) (order : List κ) (x : ι → ℝ) :=
  order.foldl (fun z j => solve j z) x

theorem parallel_limit (hd : dominant A w μ) (hm : 0 ≤ μ) (he : 0 ≤ ε)
    (hlt : μ+ε < 1) (ht : acceptable A w s ε solve) (hθ : 0 < θ)
    (h1 : θ ≤ 1) {parts : ι → Finset κ} (active : ∀ i j, j ∈ parts i → i ∈ s j)
    (cover : ∀ i, (parts i).Nonempty) (damp : ∀ i, θ * (parts i).card ≤ 1)
    (x : ι → ℝ) :
    Tendsto (fun n => (parallelStep solve parts θ)^[n] x) atTop (𝓝 0) := by
  have h : θ * (1-μ-ε) ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_left (show 1-μ-ε ≤ 1 by linarith) hθ.le
    linarith
  apply limit (fun i => (hd i).1) (sub_nonneg.mpr h)
    (sub_lt_self _ (mul_pos hθ (by linarith)))
  intro r hr z hz
  exact additive hd he hlt hr hz hθ.le (y := fun j => solve j z)
    (fun j => ht r hr j z hz) active cover damp

theorem successive_limit (hd : dominant A w μ) (hm : 0 ≤ μ) (he : 0 ≤ ε)
    (hlt : μ+ε < 1) (ht : acceptable A w s ε solve)
    {order : List κ} (cover : ∀ i, ∃ j ∈ order, i ∈ s j) (x : ι → ℝ) :
    Tendsto (fun n => (successive solve order)^[n] x) atTop (𝓝 0) :=
  limit (fun i => (hd i).1) (add_nonneg hm he) hlt
    (fun r hr _ hz => multiplicative hd he hlt hr hz (ht r hr) cover) x

end SchwarzRate

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `SchwarzRate)
  unless names.contains `SchwarzRate.parallel_limit && names.contains `SchwarzRate.successive_limit do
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
    IO.println ("MWEIGHT " ++ record.compress)

#print axioms SchwarzRate.parallel_limit
#print axioms SchwarzRate.successive_limit
