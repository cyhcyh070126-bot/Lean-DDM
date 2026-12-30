import StripTest

/- Equivalence with global virtual work and the exact six displacements. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace GlobalStrip
open Matrix DDM DDM.Schur Strip StripModes Triangulation StripTest

variable {a b h c d A₁ B₁ C₁ D₁ : ℝ}

def side (a b h c d : ℝ) (u z x y : Trace) :=
  ∑ i, nodal mesh (Sum.elim x y) i ⬝ᵥ
      (Triangle.element (dx a b i) (dx h h i) (wt c d i) *ᵥ nodal mesh (Sum.elim u z) i)

def innerNodes (a b h c d : ℝ) (z : Trace) :=
  recover (A a b h c d) (B b d) 0 z

theorem fixed_work (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hc : 0 < c) (hd : 0 < d) (z x y : Trace) :
    side a b h c d (innerNodes a b h c d z) z x y =
      y ⬝ᵥ (condensed a b h c d *ᵥ z) := by
  have step := (Strip.equilibrium ha hb hh hc hd 0 (condensed a b h c d *ᵥ z)
    (innerNodes a b h c d z) z).mpr ⟨rfl,by simp [rhs]⟩ (Sum.elim x y)
  rw [sumElim_dotProduct_sumElim,dotProduct_zero,zero_add] at step
  exact step

theorem interior_work (a b h c d : ℝ) (u z x : Trace) :
    side a b h c d u z x 0 = x ⬝ᵥ (A a b h c d *ᵥ u + B b d *ᵥ z) := by
  rw [side,← assembly mesh,show (Elasticity.stiffness (grad mesh (dx a b) (dx h h))
    (material (wt c d))) = K a b h c d from rfl, bilinear]
  simp [dotProduct_add]

theorem recover_iff (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (u z : Trace) :
    (∀ x, side a b h c d u z x 0 = 0) ↔ u = innerNodes a b h c d z := by
  have hp := Strip.positive ha hb hh hc hd
  rw [blocks] at hp
  simp_rw [interior_work]
  rw [innerNodes,← inner_row hp]
  constructor
  · intro he; funext i
    simpa only [single_dotProduct,one_mul,Pi.zero_apply] using he (Pi.single i 1)
  · intro he x; rw [he,dotProduct_zero]

def equilibrium (a b h c d A₁ B₁ C₁ D₁ : ℝ) (u v z p : Trace) : Prop :=
  ∀ x t y, side a b h c d u z x y + side A₁ B₁ h C₁ D₁ v z t y = y ⬝ᵥ p

theorem assembled (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 < A₁) (hB : 0 < B₁) (hC : 0 < C₁) (hD : 0 < D₁)
    (u v z p : Trace) :
    equilibrium a b h c d A₁ B₁ C₁ D₁ u v z p ↔
    u = innerNodes a b h c d z ∧ v = innerNodes A₁ B₁ h C₁ D₁ z ∧
    (condensed a b h c d + condensed A₁ B₁ h C₁ D₁) *ᵥ z = p := by
  constructor
  · intro H
    have hu := (recover_iff ha hb hh hc hd u z).mp
      (fun x => by simpa only [interior_work,zero_dotProduct,add_zero] using H x 0 0)
    have hv := (recover_iff hA hB hh hC hD v z).mp
      (fun x => by simpa only [interior_work,zero_dotProduct,zero_add] using H 0 x 0)
    refine ⟨hu,hv,?_⟩
    subst u; subst v
    funext j
    have he := H 0 0 (Pi.single j 1)
    rw [fixed_work ha hb hh hc hd,fixed_work hA hB hh hC hD,
      ← dotProduct_add,← add_mulVec,single_dotProduct,single_dotProduct,one_mul,one_mul] at he
    exact he
  · rintro ⟨rfl,rfl,hz⟩ x t y
    rw [fixed_work ha hb hh hc hd,fixed_work hA hB hh hC hD,
      ← dotProduct_add,← add_mulVec,hz]

def leftPair : Trace := ![226/2235,221/2235]
def rightPair : Trace := ![226/447,221/447]

theorem exact_field (u v z : Trace) :
    equilibrium 1 1 1 (5/2) (1/2) 1 1 (1/2) (5/2) u v z load ↔
    u = leftPair ∧ v = rightPair ∧ z = solution := by
  have h : (0:ℝ) < 1 := one_pos
  have a : (0:ℝ) < 5/2 := by norm_num
  have b : (0:ℝ) < 1/2 := by norm_num
  have hr := Strip.positive h h h a b
  have hs := Strip.positive h h h b a
  rw [blocks] at hr hs
  have he : receiver = condensed 1 1 1 (5/2) (1/2) := by simp [receiver,sliceMatrix]
  have hf : sender = condensed 1 1 1 (1/2) (5/2) := by simp [sender,sliceMatrix]
  have hl : leftPair = innerNodes 1 1 1 (5/2) (1/2) solution := by
    rw [innerNodes,← inner_row hr]
    funext i
    fin_cases i <;> norm_num [A,B,block,leftPair,solution,even,odd,mulVec,dotProduct,Fin.sum_univ_two]
  have hd : rightPair = innerNodes 1 1 1 (1/2) (5/2) solution := by
    rw [innerNodes,← inner_row hs]
    funext i
    fin_cases i <;> norm_num [A,B,block,rightPair,solution,even,odd,mulVec,dotProduct,Fin.sum_univ_two]
  have hsolve := balance
  rw [add_zero] at hsolve
  rw [assembled h h h a b h h b a,← he,← hf]
  constructor
  · rintro ⟨hu,hv,hz⟩
    have hsln : z = solution :=
      (receiver_modes.1.add_posSemidef sender_modes.1.posSemidef).mulVec_injective
        (hz.trans hsolve.symm)
    subst z
    exact ⟨hu.trans hl.symm,hv.trans hd.symm,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨hl,hd,hsolve⟩

end GlobalStrip

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `GlobalStrip)
  unless names.contains `GlobalStrip.assembled && names.contains `GlobalStrip.exact_field do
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
    IO.println ("MECHGLOBALSTRIP " ++ record.compress)

#print axioms GlobalStrip.fixed_work
#print axioms GlobalStrip.interior_work
#print axioms GlobalStrip.recover_iff
#print axioms GlobalStrip.assembled
#print axioms GlobalStrip.exact_field
