import Lean
import PowerProbe
import DenseDraws
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/- Two sampled power estimators on the same random input stream.
   See PowerTests.md for sources, limits and the fixed-operator quantifier. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerTest
open Filter Topology MeasureTheory ProbabilityTheory PowerMean PowerProbe
open scoped ENNReal

variable {E 𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E)

def good (ε : ℝ) (i m : ℕ) (x : ℕ → UnitVec E) : Prop :=
  |estimate A x m i - gelfandRadius A| < ε ∧
  |score (estimate A x m) (i+1) - gelfandRadius A| < ε

theorem cont_peak (m : ℕ) : Continuous (fun x => peak A x m) := by
  have h (j : ℕ) : Continuous (fun x : ℕ → UnitVec E => ‖A (x j)‖) :=
    (A.continuous.comp (continuous_subtype_val.comp (continuous_apply j))).norm
  induction m with
  | zero => exact h 0
  | succ n ih => exact ih.max (h (n+1))

theorem open_good (ε : ℝ) (i m : ℕ) : IsOpen {x | good A ε i m x} := by
  have h (j : ℕ) : Continuous (fun x => estimate A x m j) :=
    (cont_peak (A^(j+1)) m).rpow_const fun _ => Or.inr (by positivity)
  have h' : Continuous (fun x => score (estimate A x m) (i+1)) := by
    unfold score
    apply Continuous.div _ _ (fun x => (denominator (estimate A x m) (Nat.succ_pos i)).ne')
    · exact continuous_finsetSum _ (fun j _ => (h j).mul (h j).rexp)
    · exact continuous_finsetSum _ (fun j _ => (h j).rexp)
  exact (isOpen_lt ((h i).sub continuous_const).abs continuous_const).inter
    (isOpen_lt (h'.sub continuous_const).abs continuous_const)

variable [NormedAlgebra ℝ 𝕜]

theorem horizon {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x : ℕ → UnitVec E, DenseRange x → ∀ᶠ m in atTop, good A ε i m x := by
  let r := gelfandRadius A
  have u : ∀ᶠ i in atTop, |curve A i - r| < ε :=
    (power A).eventually (Metric.eventually_nhds_iff.mpr
      ⟨ε,he,fun y hy => by simpa only [Real.dist_eq] using hy⟩)
  have v : ∀ᶠ i in atTop, |score (curve A) (i+1) - r| < ε :=
    ((softmax A).comp (tendsto_add_atTop_nat 1)).eventually (Metric.eventually_nhds_iff.mpr
      ⟨ε,he,fun y hy => by simpa only [Real.dist_eq] using hy⟩)
  filter_upwards [u, v] with i hi hj
  intro x hx
  have ho := isOpen_lt (continuous_id.sub (continuous_const (y:=r))).abs (continuous_const (y:=ε))
  exact ((observed A x hx i).eventually (ho.mem_nhds hi)).and
    ((weighted A x hx (Nat.succ_pos i)).eventually (ho.mem_nhds hj))

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ℕ → Ω → UnitVec E}

theorem reliability (hm : ∀ n, Measurable (x n)) (hi : iIndepFun x μ)
    (hp : ∀ U : Set (UnitVec E), IsOpen U → U.Nonempty →
      ∃ q : ℝ≥0∞, q ≠ 0 ∧ ∀ n, q ≤ μ (x n ⁻¹' U))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, Tendsto (fun m => μ {ω | good A ε i m (fun n => x n ω)}) atTop (𝓝 1) := by
  filter_upwards [horizon A he] with i hi'
  have hs : Measurable (fun ω n => x n ω) := Measurable.of_eval hm
  have ht (m : ℕ) : MeasurableSet {ω | good A ε i m (fun n => x n ω)} :=
    (open_good A ε i m).measurableSet.preimage hs
  rw [← measure_univ (μ:=μ)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ ht
  filter_upwards [DenseDraws.dense hm hi hp] with ω hw
  filter_upwards [hi' _ hw] with m h
  exact iff_of_true h trivial

theorem confidence (hm : ∀ n, Measurable (x n)) (hi : iIndepFun x μ)
    (hp : ∀ U : Set (UnitVec E), IsOpen U → U.Nonempty →
      ∃ q : ℝ≥0∞, q ≠ 0 ∧ ∀ n, q ≤ μ (x n ⁻¹' U))
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᶠ m in atTop,
      ENNReal.ofReal (1-δ) < μ {ω | good A ε i m (fun n => x n ω)} := by
  filter_upwards [reliability A hm hi hp he] with i h
  exact h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr (by linarith : 1-δ < 1)))

end PowerTest

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `PowerTest)
  unless names.contains `PowerTest.confidence && names.contains `PowerTest.reliability do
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
    IO.println ("PROBABILITY " ++ record.compress)

#print axioms PowerTest.confidence
#print axioms PowerTest.reliability
