import Lean
import DDM.Schur
import DDM.SharpDN
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Discrete virtual work, affine loading and two-body equilibrium.
See Elasticity.md for the boundary conditions and the force convention. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Elasticity
open Matrix Filter Topology DDM DDM.Schur

section Assembly
variable {Q U V : Type*} [Fintype Q] [Fintype U] [Fintype V]

/-- The rows of B are assembled strain samples. C contains the work weights. -/
def stiffness (B : Matrix Q U ℝ) (C : Matrix Q Q ℝ) : Matrix U U ℝ :=
  Bᴴ * C * B

/-- The pairing is between a nodal displacement and a nodal force. -/
theorem transpose_work (P : Matrix U V ℝ) (t : U → ℝ) (v : V → ℝ) :
    v ⬝ᵥ (Pᴴ *ᵥ t) = (P *ᵥ v) ⬝ᵥ t := by
  rw [dotProduct_mulVec, vecMul_conjTranspose, star_trivial, star_trivial]

theorem transfer_iff (P : Matrix U V ℝ) (t : U → ℝ) (r : V → ℝ) :
    (∀ v, v ⬝ᵥ r = (P *ᵥ v) ⬝ᵥ t) ↔ r = Pᴴ *ᵥ t := by
  classical
  constructor
  · intro h
    funext i
    have e := (h (Pi.single i 1)).trans (transpose_work P t _).symm
    simpa only [single_dotProduct, one_mul] using e
  · rintro rfl
    exact transpose_work P t

theorem internal_work (B : Matrix Q U ℝ) (C : Matrix Q Q ℝ) (u v : U → ℝ) :
    v ⬝ᵥ (stiffness B C *ᵥ u) = (B *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ u)) := by
  rw [stiffness, ← mulVec_mulVec, ← mulVec_mulVec, transpose_work]

theorem galerkin_iff (B : Matrix Q U ℝ) (C : Matrix Q Q ℝ) (u f : U → ℝ) :
    (∀ v, (B *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ u)) = v ⬝ᵥ f) ↔ stiffness B C *ᵥ u = f := by
  classical
  simp_rw [← internal_work]
  constructor
  · intro h
    funext i
    simpa only [single_dotProduct, one_mul] using h (Pi.single i 1)
  · intro h v
    rw [h]

theorem stiffness_pos_iff (B : Matrix Q U ℝ) {C : Matrix Q Q ℝ} (hc : C.PosDef) :
    (stiffness B C).PosDef ↔ ∀ u, B *ᵥ u = 0 → u = 0 := by
  constructor
  · intro h u hu
    apply h.mulVec_injective
    rw [stiffness, ← mulVec_mulVec, hu, mulVec_zero, mulVec_zero]
  · intro h
    apply hc.conjTranspose_mul_mul_same
    intro u v huv
    exact sub_eq_zero.mp (h (u-v) (by rw [mulVec_sub, huv, sub_self]))

/-- Static assembly after the interior and trace columns have been separated. -/
def join (X : Matrix Q U ℝ) (Z : Matrix Q V ℝ) : Matrix Q (U ⊕ V) ℝ :=
  Matrix.of fun i j => Sum.elim (X i) (Z i) j

omit [Fintype U] [Fintype V] in
theorem block_stiffness (X : Matrix Q U ℝ) (Z : Matrix Q V ℝ)
    {C : Matrix Q Q ℝ} (hc : C.IsHermitian) :
    stiffness (join X Z) C =
      fromBlocks (stiffness X C) (Xᴴ * C * Z) (Xᴴ * C * Z)ᴴ (stiffness Z C) := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hc.eq, ← Matrix.mul_assoc]
  ext i j
  cases i <;> cases j <;> simp [stiffness, join, Matrix.mul_apply, Function.swap]

theorem discrete_condensation [DecidableEq U] (X : Matrix Q U ℝ) (Z : Matrix Q V ℝ)
    {C : Matrix Q Q ℝ} (hc : C.PosDef) (hfix : ∀ w, join X Z *ᵥ w = 0 → w = 0)
    (f u : U → ℝ) (g v : V → ℝ) :
    (∀ w, (join X Z *ᵥ w) ⬝ᵥ (C *ᵥ (join X Z *ᵥ Sum.elim u v)) =
      w ⬝ᵥ Sum.elim f g) ↔
    u = recover (stiffness X C) (Xᴴ * C * Z) f v ∧
    S (stiffness X C) (Xᴴ * C * Z) (stiffness Z C) *ᵥ v =
      rhs (stiffness X C) (Xᴴ * C * Z) f g := by
  have hk := (stiffness_pos_iff _ hc).mpr hfix
  rw [galerkin_iff, block_stiffness X Z hc.1]
  rw [block_stiffness X Z hc.1] at hk
  exact DDM.Schur.condensation hk f u g v

end Assembly

section Potential
open DDM.MatrixEnergy
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

/-- Total potential at fixed trace. The two mixed half-terms agree by duality. -/
def potential (A : Matrix I I ℝ) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (f u : I → ℝ) (g v : J → ℝ) :=
  Q (fromBlocks A B Bᴴ D) (Sum.elim u v) / 2 - Sum.elim u v ⬝ᵥ Sum.elim f g

omit [DecidableEq I] in
theorem potential_blocks (A : Matrix I I ℝ) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (f u : I → ℝ) (g v : J → ℝ) :
    potential A B D f u g v =
      Q A u / 2 - u ⬝ᵥ (f - B *ᵥ v) + Q D v / 2 - v ⬝ᵥ g := by
  simp only [potential, Q, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    dotProduct_add, dotProduct_sub, transpose_work,
    show Sum.elim u v ∘ Sum.inl = u from rfl,
    show Sum.elim u v ∘ Sum.inr = v from rfl, dotProduct_comm (B *ᵥ v) u]
  ring

theorem loaded_gap (hk : (fromBlocks A B Bᴴ D).PosDef) (f u : I → ℝ) (g v : J → ℝ) :
    potential A B D f u g v - potential A B D f (recover A B f v) g v =
      Q A (u - recover A B f v) / 2 := by
  have he := (inner_row hk f (recover A B f v) v).mpr rfl
  have ea := interior_pos hk
  rw [potential_blocks, potential_blocks]
  rw [← eq_sub_iff_add_eq.mpr he, diff ea, cross ea (recover A B f v) u]
  unfold Q
  ring

theorem loaded_minimum (hk : (fromBlocks A B Bᴴ D).PosDef) (f u : I → ℝ) (g v : J → ℝ) :
    (∀ w, potential A B D f u g v ≤ potential A B D f w g v) ↔ u = recover A B f v := by
  constructor
  · intro h
    have h0 := sub_nonpos.mpr (h (recover A B f v))
    rw [loaded_gap hk] at h0
    by_contra hn
    exact (not_lt_of_ge h0) (half_pos (SharpDN.positive (interior_pos hk) (sub_ne_zero.mpr hn)))
  · rintro rfl w
    rw [← sub_nonneg, loaded_gap hk]
    exact div_nonneg (nonneg (interior_pos hk).posSemidef _) (by norm_num)

/-- The reaction is the coefficient of the applied virtual trace in first variation. -/
theorem trace_variation (hk : (fromBlocks A B Bᴴ D).PosDef)
    (f : I → ℝ) (g v w : J → ℝ) (t : ℝ) :
    let u := recover A B f v
    potential A B D f u g (v + t • w) - potential A B D f u g v =
      t * (w ⬝ᵥ (Interface.reaction (S A B D) (rhs A B f g) v)) +
      t ^ 2 * Q D w / 2 := by
  intro u
  have hr := Interface.recovered_reaction hk f u g v ((inner_row hk f u v).mpr rfl)
  have hd : D.PosDef := hk.submatrix (e := Sum.inr) Sum.inr_injective
  rw [← hr, potential_blocks, potential_blocks]
  simp only [Q, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    transpose_work, cross hd v w, dotProduct_comm (B *ᵥ w) u]
  ring

end Potential

section Coupling
open DDM.Interface DDM.SharpDN
variable {L R : Type*} [Fintype L] [Fintype R]

/-- Both subdomains use their own outward sign. The additional load p
is prescribed once, on the common trace. -/
def imbalance (P : Matrix L R ℝ) (N : Matrix R R ℝ) (D : Matrix L L ℝ)
    (f : R → ℝ) (g : L → ℝ) (p x : R → ℝ) :=
  reaction N f x + Pᴴ *ᵥ reaction D g (P *ᵥ x) - p

theorem residual_work (P : Matrix L R ℝ) (N : Matrix R R ℝ) (D : Matrix L L ℝ)
    (f : R → ℝ) (g : L → ℝ) (p x w : R → ℝ) :
    w ⬝ᵥ imbalance P N D f g p x =
      w ⬝ᵥ reaction N f x + (P *ᵥ w) ⬝ᵥ reaction D g (P *ᵥ x) - w ⬝ᵥ p := by
  rw [imbalance, dotProduct_sub, dotProduct_add, transpose_work]

theorem residual_form (P : Matrix L R ℝ) (N : Matrix R R ℝ) (D : Matrix L L ℝ)
    (f : R → ℝ) (g : L → ℝ) (p x : R → ℝ) :
    imbalance P N D f g p x = reaction N (f+p) x +
      reaction (Pᴴ * D * P) (Pᴴ *ᵥ g) x := by
  simp only [imbalance, reaction, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
  abel

theorem balance_system (P : Matrix L R ℝ) (N : Matrix R R ℝ) (D : Matrix L L ℝ)
    (f : R → ℝ) (g : L → ℝ) (p x : R → ℝ) :
    imbalance P N D f g p x = 0 ↔
      (N + Pᴴ * D * P) *ᵥ x = f + p + Pᴴ *ᵥ g := by
  rw [residual_form, balance_iff]

variable [DecidableEq R]
def sweep (P : Matrix L R ℝ) (N : Matrix R R ℝ) (D : Matrix L L ℝ)
    (f : R → ℝ) (g : L → ℝ) (p : R → ℝ) (ω : ℝ) (x : R → ℝ) :=
  x - ω • (N⁻¹ *ᵥ imbalance P N D f g p x)

theorem sweep_formula (P : Matrix L R ℝ) (N : Matrix R R ℝ) (D : Matrix L L ℝ)
    (f : R → ℝ) (g : L → ℝ) (p : R → ℝ) (ω : ℝ) :
    sweep P N D f g p ω = update N (Pᴴ * D * P) (f+p) (Pᴴ *ᵥ g) ω := by
  funext x
  rw [sweep, update, step, add_zero, residual_form]

/-- Sharp all-start range for a displacement transfer of arbitrary rank.
The receiving side supplies the inverse in the correction. -/
theorem nonmatching_dn [Nonempty R] (P : Matrix L R ℝ)
    {N : Matrix R R ℝ} {D : Matrix L L ℝ} (hn : N.PosDef) (hd : D.PosSemidef)
    (f : R → ℝ) (g : L → ℝ) (p : R → ℝ) :
    ∃ z a b, imbalance P N D f g p z = 0 ∧
      (∀ v, imbalance P N D f g p v = 0 → v = z) ∧
      1 ≤ a ∧ Ends N (N + Pᴴ * D * P) a b ∧
      (∀ ω, (∀ v, Tendsto (fun n : ℕ => (sweep P N D f g p ω)^[n] v) atTop (𝓝 z)) ↔
        0 < ω ∧ ω < 2/b) ∧
      ∀ v, MatrixEnergy.Q N (sweep P N D f g p (2/(a+b)) v - z) ≤
        ((b-a)/(a+b))^2 * MatrixEnergy.Q N (v-z) := by
  obtain ⟨z,a,b,hz,hu,ha,he,hc,ho,_⟩ :=
    DDM.SharpDN.dirichlet_neumann hn (hd.conjTranspose_mul_mul_same P) (f+p) (Pᴴ *ᵥ g)
  refine ⟨z,a,b,(balance_system _ _ _ _ _ _ _).mpr hz,
    fun v hv => hu v ((balance_system _ _ _ _ _ _ _).mp hv),ha,he,?_,?_⟩
  · intro ω
    rw [sweep_formula]
    exact hc ω
  · intro v
    rw [sweep_formula]
    exact ho v

end Coupling

end Elasticity

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `Elasticity)
  unless names.contains `Elasticity.discrete_condensation && names.contains `Elasticity.nonmatching_dn do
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
    IO.println ("MECHELASTICITY " ++ record.compress)

#print axioms Elasticity.transpose_work
#print axioms Elasticity.transfer_iff
#print axioms Elasticity.internal_work
#print axioms Elasticity.galerkin_iff
#print axioms Elasticity.stiffness_pos_iff
#print axioms Elasticity.block_stiffness
#print axioms Elasticity.discrete_condensation
#print axioms Elasticity.potential_blocks
#print axioms Elasticity.loaded_gap
#print axioms Elasticity.loaded_minimum
#print axioms Elasticity.trace_variation
#print axioms Elasticity.residual_work
#print axioms Elasticity.residual_form
#print axioms Elasticity.balance_system
#print axioms Elasticity.sweep_formula
#print axioms Elasticity.nonmatching_dn
