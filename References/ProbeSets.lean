import Lean
import ProbeCaps
import DenseDraws

/- A finite, measurable event on which one may select the linear operator
   after drawing the probes. See ProbeCoverage.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace ProbeSets
open Filter Topology MeasureTheory ProbabilityTheory PowerProbe ProbeCaps
open scoped RealInnerProductSpace

variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {x : ℕ → Ω → X} {q : ℝ}

def miss (x : ℕ → Ω → X) (m : ℕ) (U : Set X) :=
  ⋂ n ∈ Finset.range (m+1), x n ⁻¹' Uᶜ

theorem missed (hm : ∀ n, Measurable (x n)) (hi : iIndepFun x μ)
    {U : Set X} (hu : MeasurableSet U) (m : ℕ)
    (hp : ∀ n ≤ m, q ≤ μ.real (x n ⁻¹' U)) :
    μ.real (miss x m U) ≤ (1-q)^(m+1) := by
  rw [measureReal_def,miss,hi.measure_inter_preimage_eq_mul
      (Finset.range (m+1)) (sets := fun _ => Uᶜ) (fun _ _ => hu.compl), ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _i ∈ Finset.range (m+1), (1-q) := by
      apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
      intro i h
      change μ.real (x i ⁻¹' U)ᶜ ≤ _
      rw [probReal_compl_eq_one_sub (hu.preimage (hm i))]
      exact sub_le_sub_left (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp h))) _
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

theorem all_hit (hm : ∀ n, Measurable (x n)) (hi : iIndepFun x μ) (m : ℕ)
    (J : Finset ι) (U : ι → Set X) (hu : ∀ j ∈ J, MeasurableSet (U j))
    (hp : ∀ j ∈ J, ∀ n ≤ m, q ≤ μ.real (x n ⁻¹' U j)) :
    ∃ H : Set Ω, MeasurableSet H ∧ 1 - J.card*(1-q)^(m+1) ≤ μ.real H ∧
      ∀ ω ∈ H, ∀ j ∈ J, ∃ n ≤ m, x n ω ∈ U j := by
  let B := ⋃ j ∈ J, miss x m (U j)
  have hB : MeasurableSet B := by
    apply MeasurableSet.biUnion J.countable_toSet
    intro j hj
    exact MeasurableSet.biInter (Finset.range (m+1)).countable_toSet
      (fun n _ => ((hu j hj).compl.preimage (hm n)))
  refine ⟨Bᶜ,hB.compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub hB]
    apply sub_le_sub_left
    apply (measureReal_biUnion_finset_le J (fun j => miss x m (U j))).trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=J) (fun j hj => missed hm hi (hu j hj) m (hp j hj))
  · intro ω hω j hj
    by_contra hn
    apply hω
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, Set.mem_biInter fun i hi' =>
      fun hi'' => hn ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi'), hi''⟩⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c d : ℝ}

def geometry (J : Finset ι) (U : ι → Set (UnitVec E)) (c : ℝ) : Prop :=
  ∀ u : UnitVec E, ∃ j ∈ J, ∀ v ∈ U j, c ≤ |⟪(u : E), (v : E)⟫|

theorem cells {J : Finset ι} (y : ι → UnitVec E) (hd : 0 ≤ d)
    (hy : ∀ u : UnitVec E, ∃ j ∈ J, ‖(u : E) - (y j : E)‖ ≤ d/2) :
    geometry (E:=E) J (fun j => {v : UnitVec E | ‖(v : E) - (y j : E)‖ ≤ d/2}) (1-d^2/2) := by
  intro u
  obtain ⟨j,hj,hu⟩ := hy u
  refine ⟨j,hj,?_⟩
  intro v hv
  change ‖(v : E) - (y j : E)‖ ≤ d/2 at hv
  have h : ‖(u : E) - v‖ ≤ d := by
    rw [norm_sub_rev] at hv
    linarith [norm_sub_le_norm_sub_add_norm_sub (u : E) (y j) v]
  have hs := (sq_le_sq₀ (norm_nonneg _) hd).mpr h
  rw [norm_sub_sq_real,u.property,v.property] at hs
  exact le_trans (by linarith) (le_abs_self _)

variable [CompleteSpace E] [MeasurableSpace E] {z : ℕ → Ω → UnitVec E}

theorem simultaneous (hm : ∀ n, Measurable (z n)) (hi : iIndepFun z μ)
    (m : ℕ) (J : Finset ι) (U : ι → Set (UnitVec E))
    (hu : ∀ j ∈ J, MeasurableSet (U j))
    (hp : ∀ j ∈ J, ∀ n ≤ m, q ≤ μ.real (z n ⁻¹' U j))
    (hc : 0 < c) (hg : geometry J U c) :
    ∃ H : Set Ω, MeasurableSet H ∧ 1 - J.card*(1-q)^(m+1) ≤ μ.real H ∧
      ∀ ω ∈ H, ∀ A : E →L[ℝ] E, c*‖A‖ ≤ peak A (fun i => z i ω) m := by
  obtain ⟨H,hH,hP,h⟩ := all_hit hm hi m J U hu hp
  refine ⟨H,hH,hP,?_⟩
  intro ω hω
  apply (exact_iff hc).mp
  intro u
  obtain ⟨j,hj,hv⟩ := hg u
  obtain ⟨i,hi',hz⟩ := h ω hω j hj
  exact ⟨i,hi',hv _ hz⟩

end ProbeSets

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `ProbeSets)
  unless names.contains `ProbeSets.simultaneous && names.contains `ProbeSets.all_hit do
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
    IO.println ("UNIFORM " ++ record.compress)

#print axioms ProbeSets.simultaneous
#print axioms ProbeSets.all_hit
