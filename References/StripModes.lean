import Strip

/- Condensed stiffnesses for equal and opposite trace motions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StripModes
open Matrix Strip DDM.Schur DDM.MatrixEnergy

def even : Trace := ![1,1]
def odd : Trace := ![1,-1]
def modes (M : Block) (r s : ℝ) :=
  M *ᵥ even = r • even ∧ M *ᵥ odd = s • odd

theorem block_even (c d : ℝ) : block c d *ᵥ even = c • even := by
  funext i
  fin_cases i <;> simp [block,mulVec,dotProduct,Fin.sum_univ_two,even]

theorem block_odd (c d : ℝ) : block c d *ᵥ odd = (c+2*d) • odd := by
  funext i
  fin_cases i <;> simp [block,mulVec,dotProduct,Fin.sum_univ_two,odd] <;> ring

theorem block_self (c d : ℝ) : (block c d)ᴴ = block c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem eigen_response {X Y Z : Block} {r s t : ℝ} {v : Trace}
    (hk : (fromBlocks X Y Yᴴ Z).PosDef) (hr : 0 < r) (hy : Yᴴ = Y)
    (ex : X *ᵥ v = r • v) (ey : Y *ᵥ v = s • v) (ez : Z *ᵥ v = t • v) :
    recover X Y 0 v = (-s/r) • v ∧ S X Y Z *ᵥ v = (t-s^2/r) • v := by
  have hu : (-s/r) • v = recover X Y 0 v := by
    apply (inner_row hk ..).mp
    rw [mulVec_smul,ex,ey,smul_smul,← add_smul,div_mul_cancel₀ _ hr.ne',neg_add_cancel,zero_smul]
  refine ⟨hu.symm,?_⟩
  have hv : Yᴴ *ᵥ recover X Y 0 v + Z *ᵥ v = (t-s^2/r) • v := by
    rw [← hu,hy,mulVec_smul,ey,ez,smul_smul,← add_smul]
    congr 1
    ring
  simpa only [rhs,mulVec_zero,sub_zero] using
    (condensed_row X Y Z 0 ((t-s^2/r) • v) v).mp hv

def s0 (a b c d : ℝ) := d/b^2 - (d/b^2)^2/(c/a^2+d/b^2)
def s2 (a b h c d : ℝ) :=
  d/b^2+2*(d/h^2) - (d/b^2)^2/(c/a^2+d/b^2+2*(c/h^2+d/h^2))

variable {a b h c d : ℝ}

theorem pair (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d) :
    modes (condensed a b h c d) (s0 a b c d) (s2 a b h c d) := by
  have hk := Strip.positive ha hb hh hc hd
  rw [blocks] at hk
  constructor
  · have h₁ : 0 < c/a^2 + d/b^2 := by positivity
    have e := eigen_response (v:=even) hk h₁ (block_self _ _) (block_even _ _)
      (block_even _ _) (block_even _ _)
    simpa only [condensed,s0,neg_sq] using e.2
  · have h₂ : 0 < c/a^2+d/b^2+2*(c/h^2+d/h^2) := by positivity
    have e := eigen_response (v:=odd) hk h₂ (block_self _ _) (block_odd _ _)
      (block_odd _ _) (block_odd _ _)
    simpa only [condensed,s2,mul_zero,add_zero,neg_sq] using e.2

def sliceMatrix (a b h g k : ℝ) :=
  condensed a b h (g*a*h/2) (k*b*h/2)

def inPhase (a b h g k : ℝ) := h*g*k/(2*(b*g+a*k))
def antiPhase (a b h g k : ℝ) := s2 a b h (g*a*h/2) (k*b*h/2)

theorem physical {g k : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hg : 0 < g) (hk : 0 < k) :
    (sliceMatrix a b h g k).PosDef ∧
      modes (sliceMatrix a b h g k) (inPhase a b h g k) (antiPhase a b h g k) := by
  have hc : 0 < g*a*h/2 := by positivity
  have hd : 0 < k*b*h/2 := by positivity
  have he : inPhase a b h g k = s0 a b (g*a*h/2) (k*b*h/2) := by
    unfold inPhase s0
    field_simp
    ring
  rw [he]
  exact ⟨interface_pos ha hb hh hc hd,pair ha hb hh hc hd⟩

def amplitude (v x : Trace) := (v ⬝ᵥ x)/2

theorem expand (x : Trace) :
    amplitude even x • even + amplitude odd x • odd = x := by
  funext i
  fin_cases i <;> simp [amplitude,even,odd,dotProduct,Fin.sum_univ_two] <;> ring

theorem spectrum {M : Block} {r s : ℝ} (h : modes M r s) (x : Trace) :
    Q M x = 2*r*(amplitude even x)^2 + 2*s*(amplitude odd x)^2 := by
  unfold Q
  conv_lhs => rhs; rhs; rw [← expand x]
  rw [mulVec_add,mulVec_smul,mulVec_smul,h.1,h.2,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul,amplitude,dotProduct_comm x even,dotProduct_comm x odd]
  ring

theorem ends {M : Block} {r s : ℝ} (m : modes M r s) :
    Q M even = 2*r ∧ Q M odd = 2*s := by
  simp only [Q,m.1,m.2,dotProduct_smul,smul_eq_mul]
  norm_num [even,odd,dotProduct,Fin.sum_univ_two,mul_comm]

end StripModes

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `StripModes)
  unless names.contains `StripModes.physical && names.contains `StripModes.spectrum do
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
    IO.println ("MECHSTRIPMODES " ++ record.compress)

#print axioms StripModes.block_even
#print axioms StripModes.block_odd
#print axioms StripModes.block_self
#print axioms StripModes.eigen_response
#print axioms StripModes.pair
#print axioms StripModes.physical
#print axioms StripModes.expand
#print axioms StripModes.spectrum
#print axioms StripModes.ends
