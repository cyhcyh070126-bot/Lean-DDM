import StripModes

/- Sharp Dirichlet–Neumann relaxation on a matching pair of traces. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace ModeRange
open Matrix Filter Topology DDM Strip StripModes DDM.MatrixEnergy DDM.SharpDN

variable {N M : Block} {n₀ n₂ m₀ m₂ : ℝ}

theorem even_ne : StripModes.even ≠ 0 := by
  intro h
  exact one_ne_zero (show (1:ℝ) = 0 from congrFun h 0)

theorem odd_ne : StripModes.odd ≠ 0 := by
  intro h
  exact one_ne_zero (show (1:ℝ) = 0 from congrFun h 0)

theorem eigenvalues (hn : N.PosDef) (sn : modes N n₀ n₂) : 0 < n₀ ∧ 0 < n₂ := by
  have ha := SharpDN.positive hn even_ne
  have hb := SharpDN.positive hn odd_ne
  rw [(ends sn).1] at ha
  rw [(ends sn).2] at hb
  constructor <;> linarith

theorem modal_work (hn : N.PosDef) (sn : modes N n₀ n₂) (sm : modes M m₀ m₂)
    (x : Trace) :
    Q (N+M) x = (1+m₀/n₀)*(2*n₀*(amplitude even x)^2) +
      (1+m₂/n₂)*(2*n₂*(amplitude odd x)^2) := by
  obtain ⟨ha,hb⟩ := eigenvalues hn sn
  have h : Q (N+M) x = Q N x + Q M x := by rw [Q,add_mulVec,dotProduct_add]; rfl
  rw [h,spectrum sn,spectrum sm]
  field_simp
  ring

theorem sharp (hn : N.PosDef) (hm : M.PosDef)
    (sn : modes N n₀ n₂) (sm : modes M m₀ m₂) :
    Ends N (N+M) (min (1+m₀/n₀) (1+m₂/n₂)) (max (1+m₀/n₀) (1+m₂/n₂)) := by
  obtain ⟨ha,hb⟩ := eigenvalues hn sn
  obtain ⟨hc,hd⟩ := eigenvalues hm sm
  have h0 : ∃ v, v ≠ 0 ∧ Q (N+M) v = (1+m₀/n₀)*Q N v := by
    refine ⟨even,even_ne,?_⟩
    have h : Q (N+M) even = Q N even + Q M even := by rw [Q,add_mulVec,dotProduct_add]; rfl
    rw [h,(ends sn).1,(ends sm).1]
    field_simp
  have h2 : ∃ v, v ≠ 0 ∧ Q (N+M) v = (1+m₂/n₂)*Q N v := by
    refine ⟨odd,odd_ne,?_⟩
    have h : Q (N+M) odd = Q N odd + Q M odd := by rw [Q,add_mulVec,dotProduct_add]; rfl
    rw [h,(ends sn).2,(ends sm).2]
    field_simp
  refine ⟨lt_min (by positivity) (by positivity),min_le_max,?_,?_,?_⟩
  · intro x
    rw [modal_work hn sn sm,spectrum sn,mul_add,mul_add (max _ _)]
    have ha' : 0 ≤ 2*n₀*(amplitude even x)^2 := by positivity
    have hb' : 0 ≤ 2*n₂*(amplitude odd x)^2 := by positivity
    exact ⟨add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ha')
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hb'),
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha')
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hb')⟩
  · rcases min_choice (1+m₀/n₀) (1+m₂/n₂) with h|h
    · rw [h]; exact h0
    · rw [h]; exact h2
  · rcases max_choice (1+m₀/n₀) (1+m₂/n₂) with h|h
    · rw [h]; exact h0
    · rw [h]; exact h2

def band (N M : Block) (a b : ℝ) : Prop :=
  ∀ f g : Trace, ∃ z, (N+M) *ᵥ z = f+g ∧
    (∀ v, (N+M) *ᵥ v = f+g → v = z) ∧
    (∀ w : ℝ, (∀ x, Tendsto (fun n : ℕ => (update N M f g w)^[n] x) atTop (𝓝 z)) ↔
      0 < w ∧ w < 2/b) ∧
    Uniform N M f g z (2/(a+b)) ((b-a)/(a+b)) ∧
    ∀ w R : ℝ, 0 ≤ R → Uniform N M f g z w R → (b-a)/(a+b) ≤ R

theorem exact (hn : N.PosDef) (hm : M.PosDef)
    (sn : modes N n₀ n₂) (sm : modes M m₀ m₂) :
    band N M (min (1+m₀/n₀) (1+m₂/n₂)) (max (1+m₀/n₀) (1+m₂/n₂)) := by
  intro f g
  have h := sharp hn hm sn sm
  obtain ⟨z,hz,hu⟩ := Interface.wellposed hn hm.posSemidef f g
  rw [Interface.balance_iff] at hz
  refine ⟨z,hz,fun v hv => hu _ ((Interface.balance_iff _ _ _ _ _).mpr hv),
    fun w => ?_,optimal hn hm.posSemidef h hz⟩
  rw [← convergence_iff hn hm.posSemidef h hz]
  apply forall_congr'
  intro x
  exact energy_topology hn _ z

theorem two_strips {a b h g k A B G K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hg : 0 < g) (hk : 0 < k)
    (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hK : 0 < K) :
    let r := 1 + inPhase A B h G K / inPhase a b h g k
    let s := 1 + antiPhase A B h G K / antiPhase a b h g k
    band (sliceMatrix a b h g k) (sliceMatrix A B h G K) (min r s) (max r s) := by
  obtain ⟨hn,sn⟩ := physical ha hb hh hg hk
  obtain ⟨hm,sm⟩ := physical hA hB hh hG hK
  exact exact hn hm sn sm

end ModeRange

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `ModeRange)
  unless names.contains `ModeRange.two_strips && names.contains `ModeRange.modal_work do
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
    IO.println ("MECHMODERANGE " ++ record.compress)

#print axioms ModeRange.even_ne
#print axioms ModeRange.odd_ne
#print axioms ModeRange.eigenvalues
#print axioms ModeRange.modal_work
#print axioms ModeRange.sharp
#print axioms ModeRange.exact
#print axioms ModeRange.two_strips
