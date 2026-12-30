import Triangulation

/- Four assembled right triangles between a clamp and a free trace. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Strip
open Matrix Elasticity LegMesh Triangulation DDM.Schur

abbrev Pair := Fin 2
abbrev Free := Pair ⊕ Pair
abbrev Cell := Pair × Pair
abbrev Trace := Pair → ℝ
abbrev Block := Matrix Pair Pair ℝ

def mesh : Cells Free Cell := fun i =>
  ![![![none,some (.inl 0),none],![some (.inl 1),none,some (.inl 0)]],
    ![![some (.inl 0),some (.inr 0),some (.inl 1)],
      ![some (.inr 1),some (.inl 1),some (.inr 0)]]] i.1 i.2

def dx (a b : ℝ) (i : Cell) := ![![a,-a],![b,-b]] i.1 i.2
def wt (c d : ℝ) (i : Cell) := ![c,d] i.1
def K (a b h c d : ℝ) :=
  stiffness (grad mesh (dx a b) (dx h h)) (material (wt c d))

theorem support : anchored (origin mesh) (tip mesh) := by
  have p : Relation.ReflTransGen (adjacent (origin mesh) (tip mesh)) none (some (.inl 0)) :=
    .single ⟨((0,0),0),Or.inl ⟨rfl,rfl⟩⟩
  have q : Relation.ReflTransGen (adjacent (origin mesh) (tip mesh)) none (some (.inl 1)) :=
    .single ⟨((0,1),0),Or.inr ⟨rfl,rfl⟩⟩
  rintro (i|i)
  · fin_cases i
    · exact p
    · exact q
  · fin_cases i
    · exact p.tail ⟨((1,0),0),Or.inl ⟨rfl,rfl⟩⟩
    · exact q.tail ⟨((1,1),0),Or.inr ⟨rfl,rfl⟩⟩

variable {a b h c d : ℝ}

theorem nonzero (ha : a ≠ 0) (hb : b ≠ 0) (i : Cell) : dx a b i ≠ 0 := by
  rcases i with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> simp [dx,ha,hb]

theorem wt_pos (hc : 0 < c) (hd : 0 < d) (i : Cell) : 0 < wt c d i := by
  rcases i with ⟨j,k⟩
  fin_cases j
  · exact hc
  · exact hd

theorem positive (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d) :
    (K a b h c d).PosDef :=
  (grounded mesh (nonzero ha.ne' hb.ne') (nonzero hh.ne' hh.ne') (wt_pos hc hd)).mpr support

def block (s t : ℝ) : Block := Matrix.of ![![s+t,-t],![-t,s+t]]
def A (a b h c d : ℝ) := block (c/a^2 + d/b^2) (c/h^2 + d/h^2)
def B (b d : ℝ) := block (-(d/b^2)) 0
def D (b h d : ℝ) := block (d/b^2) (d/h^2)
def condensed (a b h c d : ℝ) := S (A a b h c d) (B b d) (D b h d)

theorem work (s t : ℝ) (u v : Trace) :
    v ⬝ᵥ (block s t *ᵥ u) = s*(v 0*u 0 + v 1*u 1) + t*(v 0-v 1)*(u 0-u 1) := by
  simp [block,mulVec,dotProduct,Fin.sum_univ_two]
  ring

set_option maxHeartbeats 800000 in
theorem bilinear (a b h c d : ℝ) (x y u v : Trace) :
    Sum.elim x y ⬝ᵥ (K a b h c d *ᵥ Sum.elim u v) =
      x ⬝ᵥ (A a b h c d *ᵥ u) + x ⬝ᵥ (B b d *ᵥ v) +
      y ⬝ᵥ ((B b d)ᴴ *ᵥ u) + y ⬝ᵥ (D b h d *ᵥ v) := by
  rw [K,assembly,transpose_work,dotProduct_comm (B b d *ᵥ y) u]
  simp only [A,B,D,work,Fintype.sum_prod_type,Fin.sum_univ_two,Triangle.element_work]
  simp [nodal,extend,mesh,dx,wt]
  ring

theorem blocks (a b h c d : ℝ) :
    K a b h c d = fromBlocks (A a b h c d) (B b d) (B b d)ᴴ (D b h d) := by
  have e (x y : Free → ℝ) : x ⬝ᵥ (K a b h c d *ᵥ y) =
      x ⬝ᵥ (fromBlocks (A a b h c d) (B b d) (B b d)ᴴ (D b h d) *ᵥ y) := by
    have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
    have hy : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by funext i; cases i <;> rfl
    have hw := bilinear a b h c d (x ∘ Sum.inl) (x ∘ Sum.inr) (y ∘ Sum.inl) (y ∘ Sum.inr)
    rw [hx,hy] at hw
    rw [hw,fromBlocks_mulVec]
    conv_rhs => lhs; rw [← hx]
    rw [sumElim_dotProduct_sumElim,dotProduct_add,dotProduct_add]
    abel
  ext i j
  simpa [mulVec_single] using
    e (Pi.single i 1) (Pi.single j 1)

theorem interface_pos (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d) :
    (condensed a b h c d).PosDef := by
  have hp := positive ha hb hh hc hd
  rw [blocks] at hp
  exact DDM.Schur.positive hp

theorem equilibrium (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (f g u v : Trace) :
    (∀ z, (∑ i, nodal mesh z i ⬝ᵥ
      (Triangle.element (dx a b i) (dx h h i) (wt c d i) *ᵥ nodal mesh (Sum.elim u v) i)) =
      z ⬝ᵥ Sum.elim f g) ↔
      u = recover (A a b h c d) (B b d) f v ∧
      condensed a b h c d *ᵥ v = rhs (A a b h c d) (B b d) f g := by
  have hp := positive ha hb hh hc hd
  rw [blocks] at hp
  have eg : ∀ z, (∑ i, nodal mesh z i ⬝ᵥ
      (Triangle.element (dx a b i) (dx h h i) (wt c d i) *ᵥ nodal mesh (Sum.elim u v) i)) =
          z ⬝ᵥ (K a b h c d *ᵥ Sum.elim u v) :=
    fun z => (assembly mesh (dx a b) (dx h h) (wt c d) (Sum.elim u v) z).symm
  simp_rw [eg,blocks]
  unfold condensed
  rw [← condensation hp]
  constructor
  · intro hs
    funext j
    simpa only [single_dotProduct,one_mul] using hs (Pi.single j 1)
  · intro hs z
    rw [hs]

end Strip

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `Strip)
  unless names.contains `Strip.positive && names.contains `Strip.equilibrium do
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
    IO.println ("MECHSTRIP " ++ record.compress)

#print axioms Strip.support
#print axioms Strip.nonzero
#print axioms Strip.wt_pos
#print axioms Strip.positive
#print axioms Strip.work
#print axioms Strip.bilinear
#print axioms Strip.blocks
#print axioms Strip.interface_pos
#print axioms Strip.equilibrium
