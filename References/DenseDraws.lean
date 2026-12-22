import Lean
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Integral.Indicator

/- A full-support sample stream is dense almost surely.
   This module makes no assumption of independence between estimated powers. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace DenseDraws
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {x : ℕ → Ω → X}

theorem hit (hm : ∀ n, Measurable (x n)) (hi : iIndepFun x μ)
    {U : Set X} (hu : MeasurableSet U)
    (hp : ∃ q : ℝ≥0∞, q ≠ 0 ∧ ∀ n, q ≤ μ (x n ⁻¹' U)) :
    ∀ᵐ ω ∂μ, ∃ n, x n ω ∈ U := by
  let S (n : ℕ) := x n ⁻¹' U
  have hs (n : ℕ) : MeasurableSet (S n) := hu.preimage (hm n)
  have hi' : iIndepSet S μ := by
    rw [iIndepSet_iff_meas_biInter hs]
    intro t
    exact hi.measure_inter_preimage_eq_mul t (sets := fun _ => U) (fun _ _ => hu)
  obtain ⟨q, hq, hq'⟩ := hp
  have hs' : (∑' n, μ (S n)) = ∞ := by
    apply top_unique
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hq]
    exact tsum_le_tsum hq'
  have h : limsup S atTop ∈ ae μ :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).mpr (measure_limsup_eq_one hs hi' hs')
  filter_upwards [h] with ω hw
  exact (mem_limsup_iff_frequently_mem.mp hw).exists

variable [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]

theorem dense (hm : ∀ n, Measurable (x n)) (hi : iIndepFun x μ)
    (hp : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ q : ℝ≥0∞, q ≠ 0 ∧ ∀ n, q ≤ μ (x n ⁻¹' U)) :
    ∀ᵐ ω ∂μ, DenseRange (fun n => x n ω) := by
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  have h : ∀ᵐ ω ∂μ, ∀ U ∈ B, U.Nonempty → ∃ n, x n ω ∈ U := by
    apply (ae_ball_iff hB).mpr
    intro U hu
    by_cases hu' : U.Nonempty
    · have ho := hb.isOpen hu
      filter_upwards [hit hm hi ho.measurableSet (hp U ho hu')] with ω hw using fun _ => hw
    · exact Eventually.of_forall fun _ h => (hu' h).elim
  filter_upwards [h] with ω hw
  apply hb.dense_iff.mpr
  intro U hu hne
  obtain ⟨n,hn⟩ := hw U hu hne
  exact ⟨x n ω, hn, n, rfl⟩

end DenseDraws

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `DenseDraws)
  unless names.contains `DenseDraws.dense && names.contains `DenseDraws.hit do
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
    IO.println ("DENSE " ++ record.compress)

#print axioms DenseDraws.dense
#print axioms DenseDraws.hit
