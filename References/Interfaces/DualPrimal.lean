import Lean
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module

namespace DualPrimal

variable {V U W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

/-- The adjoint uses the energy product on V. No isometry assumption on T. -/
def reduced (T : U →ₗ[ℝ] V) (L : V →ₗ[ℝ] U) : U →ₗ[ℝ] U :=
  L ∘ₗ adjoint L ∘ₗ adjoint T ∘ₗ T

def gram (P : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := P ∘ₗ adjoint P

variable {P Q : V →ₗ[ℝ] V} {μ : ℝ} {x : V}
  {T : U →ₗ[ℝ] V} {L : V →ₗ[ℝ] U}

theorem lift (T : U →ₗ[ℝ] V) (L : V →ₗ[ℝ] U) (u : U) :
    gram (T ∘ₗ L) (T u) = T (reduced T L u) := by
  simp only [gram,reduced,adjoint_comp,comp_apply]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
theorem projection (h : Function.LeftInverse L T) :
    (T ∘ₗ L) ∘ₗ (T ∘ₗ L) = T ∘ₗ L := by
  ext v
  exact congrArg T (h (L v))

theorem fixed_on_mode (h : P ∘ₗ P = P) (hm : μ ≠ 0)
    (e : gram P x = μ • x) : P x = x := by
  have hh : P (gram P x) = gram P x := DFunLike.congr_fun h (adjoint P x)
  rw [e,map_smul] at hh
  exact smul_right_injective V hm hh

theorem excess (hx : P x = x) (e : gram P x = μ • x) :
    ‖adjoint P x - x‖ ^ 2 = (μ - 1) * ‖x‖ ^ 2 := by
  have hi : ‖adjoint P x‖ ^ 2 = μ * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,adjoint_inner_left]
    change ⟪x,gram P x⟫ = _
    rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real,hi,adjoint_inner_left,hx,real_inner_self_eq_norm_sq]
  ring

theorem interval (hn : x ≠ 0) (hx : P x = x) (e : gram P x = μ • x) :
    1 ≤ μ ∧ μ ≤ ‖P.toContinuousLinearMap‖ ^ 2 := by
  have pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) 2
  have h1 : 0 ≤ (μ-1) * ‖x‖ ^ 2 := (excess hx e) ▸ sq_nonneg _
  have low : 1 ≤ μ := sub_nonneg.mp (nonneg_of_mul_nonneg_left h1 pos)
  refine ⟨low,?_⟩
  have step : ‖P (adjoint P x)‖ ≤ ‖P.toContinuousLinearMap‖ * ‖adjoint P x‖ :=
    P.toContinuousLinearMap.le_opNorm _
  have hi : ‖adjoint P x‖ ^ 2 = μ * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,adjoint_inner_left]
    change ⟪x,gram P x⟫ = _
    rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change ‖gram P x‖ ≤ _ at step
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_trans zero_le_one low)] at step
  have sq := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ μ) (norm_nonneg x)) step 2
  rw [mul_pow,mul_pow,hi] at sq
  apply le_of_mul_le_mul_right _ (mul_pos (by linarith : 0 < μ) pos)
  calc
    _ = μ^2 * ‖x‖^2 := by ring
    _ ≤ _ := sq

theorem reduced_bounds (h : Function.LeftInverse L T) {u : U} (hu : u ≠ 0)
    (e : reduced T L u = μ • u) : 1 ≤ μ ∧ μ ≤ ‖(T ∘ₗ L).toContinuousLinearMap‖ ^ 2 := by
  have hne : T u ≠ 0 := fun he => hu (h.injective (he.trans (map_zero T).symm))
  exact interval hne (congrArg T (h u) : (T ∘ₗ L) (T u) = T u) (by rw [lift,e,map_smul])

theorem lift_iff (h : Function.LeftInverse L T) (u : U) :
    reduced T L u = μ • u ↔ gram (T ∘ₗ L) (T u) = μ • T u := by
  rw [lift,← map_smul]
  exact h.injective.eq_iff.symm

def liftedSpace (h : Function.LeftInverse L T) (hm : μ ≠ 0) :
    End.eigenspace (reduced T L) μ ≃ₗ[ℝ] End.eigenspace (gram (T ∘ₗ L)) μ where
  toFun u := ⟨T u, End.mem_eigenspace_iff.mpr
    ((lift_iff h u).mp (End.mem_eigenspace_iff.mp u.property))⟩
  invFun y := ⟨L y, End.mem_eigenspace_iff.mpr (by
    have e := End.mem_eigenspace_iff.mp y.property
    have f : T (L y) = y := fixed_on_mode (projection h) hm e
    exact (lift_iff h _).mpr (by rw [f]; exact e))⟩
  left_inv u := Subtype.ext (h u)
  right_inv y := Subtype.ext (fixed_on_mode (projection h) hm (End.mem_eigenspace_iff.mp y.property))
  map_add' u v := Subtype.ext (map_add T (u : U) (v : U))
  map_smul' a u := Subtype.ext (map_smul T a (u : U))

/-- On the μ-mode, the forward and return maps compose to μ(μ-1) times identity. -/
theorem cross_mode (h : P ∘ₗ P = P) (hc : P + Q = LinearMap.id)
    (hm : μ ≠ 0) (e : gram P x = μ • x) :
    gram Q (Q (adjoint P x)) = μ • Q (adjoint P x) ∧
    P (adjoint Q (Q (adjoint P x))) = (μ*(μ-1)) • x := by
  have hx := fixed_on_mode h hm e
  have hQ : Q = LinearMap.id - P := by rw [← hc,add_sub_cancel_left]
  have hq : Q x = 0 := by rw [hQ,LinearMap.sub_apply,id_apply,hx,sub_self]
  have h1 : P (adjoint P x) = μ • x := e
  have h2 : adjoint P (adjoint P x) = adjoint P x := by
    have hh : adjoint P ∘ₗ adjoint P = adjoint P := by rw [← adjoint_comp,h]
    exact DFunLike.congr_fun hh x
  have ha : adjoint Q (Q (adjoint P x)) = μ • (adjoint P x - x) := by
    rw [hQ,map_sub,adjoint_id,LinearMap.sub_apply,id_apply,LinearMap.sub_apply,id_apply,h1,
        map_sub,h2,map_smul,sub_sub_sub_comm,sub_self,zero_sub,neg_sub,smul_sub]
  constructor
  · change Q (adjoint Q (Q (adjoint P x))) = _
    rw [ha,map_smul,map_sub,hq,sub_zero]
  · rw [ha,map_smul,map_sub,h1,hx,mul_smul,sub_smul,one_smul]

def crossEquiv (h : P ∘ₗ P = P) (g : Q ∘ₗ Q = Q) (hc : P + Q = LinearMap.id)
    (hm : μ ≠ 0) (h1 : μ ≠ 1) :
    End.eigenspace (gram P) μ ≃ₗ[ℝ] End.eigenspace (gram Q) μ :=
  let c := μ*(μ-1)
  have hn : c ≠ 0 := mul_ne_zero hm (sub_ne_zero.mpr h1)
  have hc' : Q + P = LinearMap.id := (add_comm Q P).trans hc
  { toFun := fun u => ⟨Q (adjoint P u), End.mem_eigenspace_iff.mpr
      (cross_mode h hc hm (End.mem_eigenspace_iff.mp u.property)).1⟩
    invFun := fun y => ⟨c⁻¹ • P (adjoint Q y), Submodule.smul_mem _ _ (End.mem_eigenspace_iff.mpr
      (cross_mode g hc' hm (End.mem_eigenspace_iff.mp y.property)).1)⟩
    left_inv := fun u => Subtype.ext (by
      change c⁻¹ • P (adjoint Q (Q (adjoint P (u : V)))) = (u : V)
      rw [(cross_mode h hc hm (End.mem_eigenspace_iff.mp u.property)).2]
      exact inv_smul_smul₀ hn _)
    right_inv := fun y => Subtype.ext (by
      change Q (adjoint P (c⁻¹ • P (adjoint Q (y : V)))) = (y : V)
      rw [map_smul,map_smul,(cross_mode g hc' hm (End.mem_eigenspace_iff.mp y.property)).2]
      exact inv_smul_smul₀ hn _)
    map_add' := fun u v => Subtype.ext (map_add (Q ∘ₗ adjoint P) (u : V) (v : V))
    map_smul' := fun a u => Subtype.ext (map_smul (Q ∘ₗ adjoint P) a (u : V)) }

variable {S : W →ₗ[ℝ] V} {M : V →ₗ[ℝ] W}

def pairEquiv (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) (hm : μ ≠ 0) (h1 : μ ≠ 1) :
    End.eigenspace (reduced T L) μ ≃ₗ[ℝ] End.eigenspace (reduced S M) μ :=
  ((liftedSpace h hm).trans (crossEquiv (projection h) (projection g) hc hm h1)).trans
    (liftedSpace g hm).symm

theorem nonzero_multiplicity (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) (hm : μ ≠ 0) (h1 : μ ≠ 1) :
    finrank ℝ (End.eigenspace (reduced T L) μ) =
    finrank ℝ (End.eigenspace (reduced S M) μ) :=
  (pairEquiv h g hc hm h1).finrank_eq

theorem eigen_bounds (h : Function.LeftInverse L T)
    (he : End.HasEigenvalue (reduced T L) μ) :
    1 ≤ μ ∧ μ ≤ ‖(T ∘ₗ L).toContinuousLinearMap‖ ^ 2 := by
  obtain ⟨u,hu⟩ := he.exists_hasEigenvector
  exact reduced_bounds h hu.2 (End.mem_eigenspace_iff.mp hu.1)

theorem zero_space (h : Function.LeftInverse L T) :
    End.eigenspace (reduced T L) 0 = ⊥ := by
  by_contra hn
  exact zero_lt_one.not_ge (eigen_bounds h (End.hasEigenvalue_iff.mpr hn)).1

theorem equal_multiplicity (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) (h1 : μ ≠ 1) :
    finrank ℝ (End.eigenspace (reduced T L) μ) =
    finrank ℝ (End.eigenspace (reduced S M) μ) := by
  by_cases hm : μ = 0
  · subst μ
    rw [zero_space h,zero_space g]
    simp
  exact nonzero_multiplicity h g hc hm h1

theorem eigen_transfer (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) (h1 : μ ≠ 1)
    (he : End.HasEigenvalue (reduced T L) μ) : End.HasEigenvalue (reduced S M) μ := by
  have hm : μ ≠ 0 := ne_of_gt (zero_lt_one.trans_le (eigen_bounds h he).1)
  obtain ⟨u,hu⟩ := he.exists_hasEigenvector
  let x : End.eigenspace (reduced T L) μ := ⟨u,hu.1⟩
  let E := pairEquiv h g hc hm h1
  apply End.hasEigenvalue_of_hasEigenvector (x := (E x : W))
  refine ⟨(E x).property,fun hz => hu.2 ?_⟩
  have he0 : E x = 0 := Subtype.ext hz
  have hx : x = 0 := E.injective (he0.trans (map_zero E).symm)
  exact congrArg Subtype.val hx

theorem shared_spectrum (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) (h1 : μ ≠ 1) :
    End.HasEigenvalue (reduced T L) μ ↔ End.HasEigenvalue (reduced S M) μ :=
  ⟨eigen_transfer h g hc h1, eigen_transfer g h ((add_comm _ _).trans hc) h1⟩

theorem unit_iff (h : Function.LeftInverse L T) (u : U) :
    reduced T L u = u ↔ adjoint (T ∘ₗ L) (T u) = T u := by
  have hx : (T ∘ₗ L) (T u) = T u := congrArg T (h u)
  constructor
  · intro e
    have hg : gram (T ∘ₗ L) (T u) = (1:ℝ) • T u := by rw [lift,e,one_smul]
    have hz := excess hx hg
    rw [sub_self,zero_mul,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at hz
    exact hz
  · intro e
    apply h.injective
    rw [← lift,gram,comp_apply,e,hx]

/-- The reduced operator is symmetric for the inner product pulled back by T. -/
theorem shifted_symmetry (T : U →ₗ[ℝ] V) (L : V →ₗ[ℝ] U) (μ : ℝ) (u v : U) :
    let D := reduced T L - μ • (1 : End ℝ U)
    ⟪T (D u), T v⟫ = ⟪T u, T (D v)⟫ := by
  intro D
  simp only [D,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,← lift]
  apply congrArg (fun a : ℝ => a - μ * ⟪T u,T v⟫)
  exact (adjoint_inner_right (T ∘ₗ L) (adjoint (T ∘ₗ L) (T u)) (T v)).symm.trans
    (adjoint_inner_left (T ∘ₗ L) (adjoint (T ∘ₗ L) (T v)) (T u))

theorem no_chain (h : Function.LeftInverse L T)
    (μ : ℝ) (n : ℕ) (u : U) :
    let D := reduced T L - μ • (1 : End ℝ U)
    (D ^ n) u = 0 → D u = 0 := by
  intro D
  induction n generalizing u with
  | zero =>
    intro he
    have hu : u = 0 := by simpa using he
    rw [hu,map_zero]
  | succ n ih =>
    intro he
    rw [pow_succ,mul_apply_eq_comp] at he
    have hz := ih (D u) he
    have hs : ⟪T (D u),T (D u)⟫ = ⟪T u,T (D (D u))⟫ :=
      shifted_symmetry T L μ u (D u)
    rw [hz,map_zero,inner_zero_right,inner_self_eq_zero] at hs
    exact h.injective (hs.trans (map_zero T).symm)

theorem semisimple (h : Function.LeftInverse L T) (μ : ℝ) :
    End.maxGenEigenspace (reduced T L) μ = End.eigenspace (reduced T L) μ := by
  refine le_antisymm ?_ End.eigenspace_le_maxGenEigenspace
  intro u hu
  obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hu
  apply End.mem_eigenspace_iff.mpr
  exact sub_eq_zero.mp (no_chain h μ n u hn)

theorem algebraic_multiplicity (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) (h1 : μ ≠ 1) :
    (reduced T L).charpoly.rootMultiplicity μ =
    (reduced S M).charpoly.rootMultiplicity μ := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq,← LinearMap.finrank_maxGenEigenspace_eq,
      semisimple h,semisimple g]
  exact equal_multiplicity h g hc h1

theorem adjoint_left (h : Function.LeftInverse L T) :
    Function.LeftInverse (adjoint T) (adjoint L) := by
  have e : L ∘ₗ T = LinearMap.id := LinearMap.ext h
  have e' : adjoint T ∘ₗ adjoint L = LinearMap.id := by rw [← adjoint_comp,e,adjoint_id]
  exact fun x => DFunLike.congr_fun e' x

theorem unit_kernel (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) :
    End.eigenspace (reduced T L) 1 = LinearMap.ker (adjoint S ∘ₗ T) := by
  ext u
  rw [End.mem_eigenspace_iff,one_smul,unit_iff h,LinearMap.mem_ker,comp_apply]
  have hd := congrArg (fun A : V →ₗ[ℝ] V => adjoint A) hc
  change adjoint (T ∘ₗ L + S ∘ₗ M) = adjoint LinearMap.id at hd
  rw [map_add,adjoint_comp S,adjoint_id] at hd
  have eq : adjoint (T ∘ₗ L) (T u) + adjoint M (adjoint S (T u)) = T u :=
    DFunLike.congr_fun hd (T u)
  constructor
  · intro he
    rw [he] at eq
    exact (adjoint_left g).injective ((add_left_cancel (eq.trans (add_zero (T u)).symm)).trans
      (map_zero (adjoint M)).symm)
  · intro he
    rwa [he,map_zero,add_zero] at eq

theorem unit_balance (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) :
    finrank ℝ (End.eigenspace (reduced T L) 1) + finrank ℝ W =
    finrank ℝ (End.eigenspace (reduced S M) 1) + finrank ℝ U := by
  rw [unit_kernel h g hc,unit_kernel g h ((add_comm _ _).trans hc)]
  have eq := finrank_range_adjoint (adjoint S ∘ₗ T)
  rw [adjoint_comp,adjoint_adjoint] at eq
  have hU := finrank_range_add_finrank_ker (adjoint S ∘ₗ T)
  have hW := finrank_range_add_finrank_ker (adjoint T ∘ₗ S)
  omega

/-- Reverse the two factors on the dual space, as in the dual preconditioner. -/
def dual (S : W →ₗ[ℝ] V) (M : V →ₗ[ℝ] W) : W →ₗ[ℝ] W :=
  adjoint S ∘ₗ S ∘ₗ M ∘ₗ adjoint M

theorem dual_reduced (S : W →ₗ[ℝ] V) (M : V →ₗ[ℝ] W) :
    dual S M = reduced (adjoint M) (adjoint S) := by
  simp only [dual,reduced,adjoint_adjoint]

theorem dual_adjoint (S : W →ₗ[ℝ] V) (M : V →ₗ[ℝ] W) :
    dual S M = adjoint (reduced S M) := by
  ext w
  simp only [dual,reduced,adjoint_comp,adjoint_adjoint,comp_apply]

theorem adjoint_dimension (A : V →ₗ[ℝ] V) (μ : ℝ) :
    finrank ℝ (End.eigenspace (adjoint A) μ) = finrank ℝ (End.eigenspace A μ) := by
  rw [End.eigenspace_def,End.eigenspace_def]
  have ha := finrank_range_adjoint (A - μ • (1 : End ℝ V))
  rw [map_sub,map_smulₛₗ,adjoint_one] at ha
  change finrank ℝ (LinearMap.range (adjoint A - μ • (1 : End ℝ V))) =
    finrank ℝ (LinearMap.range (A - μ • (1 : End ℝ V))) at ha
  have h1 := finrank_range_add_finrank_ker (adjoint A - μ • (1 : End ℝ V))
  have h2 := finrank_range_add_finrank_ker (A - μ • (1 : End ℝ V))
  omega

theorem primal_dual (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) (h1 : μ ≠ 1) :
    (reduced T L).charpoly.rootMultiplicity μ = (dual S M).charpoly.rootMultiplicity μ := by
  rw [algebraic_multiplicity h g hc h1,← LinearMap.finrank_maxGenEigenspace_eq,
      ← LinearMap.finrank_maxGenEigenspace_eq,dual_reduced,semisimple (adjoint_left g),
      semisimple g,← dual_reduced,dual_adjoint,adjoint_dimension]

theorem unit_exception (h : Function.LeftInverse L T) (g : Function.LeftInverse M S)
    (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) :
    (reduced T L).charpoly.rootMultiplicity 1 + finrank ℝ W =
    (dual S M).charpoly.rootMultiplicity 1 + finrank ℝ U := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq,← LinearMap.finrank_maxGenEigenspace_eq,
    dual_reduced,semisimple (adjoint_left g),semisimple h,
    ← dual_reduced,dual_adjoint,adjoint_dimension]
  exact unit_balance h g hc

theorem dual_bounds (g : Function.LeftInverse M S)
    (he : End.HasEigenvalue (dual S M) μ) :
    1 ≤ μ ∧ μ ≤ ‖(S ∘ₗ M).toContinuousLinearMap‖ ^ 2 := by
  rw [dual_reduced] at he
  have b := eigen_bounds (adjoint_left g) he
  rwa [← adjoint_comp,adjoint_toContinuousLinearMap,LinearIsometryEquiv.norm_map] at b

/- A second input with the same Q component and a rescaled P component. -/
omit [FiniteDimensional ℝ V] in
theorem rescaled (u v : V) :
    ‖‖v‖^2 • u + ‖u‖^2 • v‖ ^ 2 = ‖u‖^2 * ‖v‖^2 * ‖u+v‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real u v,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
  ring

theorem swap_bound (u v : V) (hv : v ≠ 0) (hu : u ≠ 0) (hz : Q u = 0) (he : Q v = v) :
    ‖u‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖u+v‖ := by
  let z := ‖v‖ ^ 2 • u + ‖u‖ ^ 2 • v
  have hs : ‖Q z‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖z‖ := Q.toContinuousLinearMap.le_opNorm z
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hz' : Q z = ‖u‖^2 • v := by simp [z,hz,he]
  rw [hz',norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,mul_pow,
      show ‖z‖ ^ 2 = _ from rescaled u v] at hsq
  have hp := mul_pos (pow_pos (norm_pos_iff.mpr hu) 2) (pow_pos (norm_pos_iff.mpr hv) 2)
  have hd : ‖u‖^2 ≤ (‖Q.toContinuousLinearMap‖ * ‖u+v‖)^2 := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = (‖u‖^2)^2 * ‖v‖^2 := by ring
      _ ≤ _ := hsq
      _ = _ := by ring
  exact le_of_sq_le_sq hd (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem complementary_bound (h : P ∘ₗ P = P) (hc : P + Q = LinearMap.id)
    (hv : ∃ y, y ≠ 0 ∧ Q y = y) :
    ‖P.toContinuousLinearMap‖ ≤ ‖Q.toContinuousLinearMap‖ := by
  obtain ⟨y,hy,he⟩ := hv
  have hy' : ‖Q y‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖y‖ := Q.toContinuousLinearMap.le_opNorm _
  rw [he] at hy'
  have h1 : 1 ≤ ‖Q.toContinuousLinearMap‖ :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hy') (norm_pos_iff.mpr hy)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have total (x : V) : P x + Q x = x := DFunLike.congr_fun hc x
  change ‖P z‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖z‖
  by_cases hu : P z = 0
  · rw [hu,norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases hq : Q z = 0
  · have hp := total z
    rw [hq,add_zero] at hp
    rw [hp]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hz : Q (P z) = 0 := by
    have t := total (P z)
    rw [show P (P z) = P z from DFunLike.congr_fun h z] at t
    exact add_left_cancel (t.trans (add_zero _).symm)
  have he' : Q (Q z) = Q z := by
    have t := congrArg Q (total z)
    rwa [map_add,hz,zero_add] at t
  exact (swap_bound (P z) (Q z) hq hu hz he').trans_eq (by rw [total])

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem equal_norms [Nontrivial U] [Nontrivial W] (h : Function.LeftInverse L T)
    (g : Function.LeftInverse M S) (hc : T ∘ₗ L + S ∘ₗ M = LinearMap.id) :
    ‖(T ∘ₗ L).toContinuousLinearMap‖ = ‖(S ∘ₗ M).toContinuousLinearMap‖ := by
  obtain ⟨u,hu⟩ := exists_ne (0 : U)
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  exact le_antisymm
    (complementary_bound (projection h) hc
      ⟨S v,fun e => hv (g.injective (e.trans (map_zero S).symm)),congrArg S (g v)⟩)
    (complementary_bound (projection g) ((add_comm _ _).trans hc)
      ⟨T u,fun e => hu (h.injective (e.trans (map_zero T).symm)),congrArg T (h u)⟩)


section P1

/-- On either reflected square column zero is the interface. Column n is grounded. -/
abbrev Grid (n : ℕ) := Fin n → Fin (n+1) → ℝ
abbrev Edge (n : ℕ) := Fin (n+1) → ℝ
abbrev Legs (n : ℕ) := Fin n × Fin n × Bool × Bool

variable {n : ℕ}

def nodal (u : Grid n) (i j : Fin (n+1)) : ℝ :=
  if h : i.val < n then u ⟨i.val,h⟩ j else 0

/-- For each square take bottom and top horizontal, then left and right vertical
differences. The right angles are at the southwest and northeast vertices. -/
def ends (k : Legs n) : (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1)) :=
  let (i,j,vertical,high) := k
  if vertical then
    let x := if high then i.succ else i.castSucc
    ((x,j.succ),(x,j.castSucc))
  else
    let y := if high then j.succ else j.castSucc
    ((i.succ,y),(i.castSucc,y))

def legs (n : ℕ) : Grid n →ₗ[ℝ] EuclideanSpace ℝ (Legs n) where
  toFun u := WithLp.toLp 2 fun k =>
    nodal u (ends k).1.1 (ends k).1.2 - nodal u (ends k).2.1 (ends k).2.2
  map_add' u v := by
    apply PiLp.ext
    intro k
    simp [nodal]
    split_ifs <;> ring
  map_smul' r u := by
    apply PiLp.ext
    intro k
    simp [nodal]
    split_ifs <;> ring

/-- Element assembly in the doubled energy convention. -/
theorem leg_sum (u v : Grid n) :
    ⟪legs n u, legs n v⟫ = ∑ k, (legs n u) k * (legs n v) k := by
  simp only [PiLp.inner_apply, Real.inner_apply]

theorem right_triangle {h : ℝ} (hh : 0 < h) (dx dy ex ey : ℝ) :
    (h^2/2) * ((dx/h)*(ex/h) + (dy/h)*(ey/h)) = (dx*ex + dy*ey)/2 := by
  field_simp

theorem legs_injective (n : ℕ) : Function.Injective (legs n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  funext r y
  have step (i : Fin n) (j : Fin (n+1)) : nodal u i.succ j = nodal u i.castSucc j := by
    have eq (s : Fin n) (b : Bool) := congrArg
      (fun z : EuclideanSpace ℝ (Legs n) => z (i,s,false,b)) hu
    induction j using Fin.lastCases with
    | cast j => exact sub_eq_zero.mp (eq j false)
    | last =>
      have hn := i.isLt
      let j : Fin n := ⟨n-1,by omega⟩
      have hj : Fin.last n = j.succ := by apply Fin.ext; simp [j]; omega
      rw [hj]
      exact sub_eq_zero.mp (eq j true)
  have const (i : Fin (n+1)) : nodal u i y = nodal u 0 y := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (step i y).trans ih
  have h := (const r.castSucc).trans (const (Fin.last n)).symm
  simpa [nodal, r.isLt] using h

abbrev Cell (n : ℕ) := LinearMap.range (legs n)
def gridEnergy (n : ℕ) : Grid n ≃ₗ[ℝ] Cell n := LinearEquiv.ofInjective (legs n) (legs_injective n)

def side (n : ℕ) [NeZero n] : Cell n →ₗ[ℝ] Edge n :=
  (LinearMap.proj (0 : Fin n)) ∘ₗ (gridEnergy n).symm.toLinearMap

theorem side_onto (n : ℕ) [NeZero n] : Function.Surjective (side n) := by
  intro z
  refine ⟨gridEnergy n (fun _ => z), ?_⟩
  simp [side]

section
variable {E Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup Z] [Module ℝ Z]

/-- The minimum-energy extension, constructed by eliminating the zero-trace space. -/
def freeTrace (B : E →ₗ[ℝ] Z) (onto : Function.Surjective B) :
    (LinearMap.ker B)ᗮ ≃ₗ[ℝ] Z := by
  let K := LinearMap.ker B
  apply LinearEquiv.ofBijective (B.domRestrict Kᗮ)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : (x : E) ∈ K ⊓ Kᗮ := ⟨hx,x.property⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hz
    apply Subtype.ext
    simpa using hz
  · intro z
    obtain ⟨x,hx⟩ := onto z
    refine ⟨⟨x - K.starProjection x,Submodule.sub_starProjection_mem_orthogonal x⟩,?_⟩
    change B (x - K.starProjection x) = z
    have hz : B (K.starProjection x) = 0 := (K.orthogonalProjectionOnto x).property
    rw [map_sub,hz,sub_zero,hx]

theorem lifting_energy (B : E →ₗ[ℝ] Z) (onto : Function.Surjective B)
    (z : Z) (x : E) (hx : B x = z) :
    let u : E := (freeTrace B onto).symm z
    ⟪x,x⟫ = ⟪u,u⟫ + ⟪x-u,x-u⟫ := by
  let u : E := (freeTrace B onto).symm z
  have hu : B u = z := (freeTrace B onto).apply_symm_apply z
  have hz : x-u ∈ LinearMap.ker B := by rw [LinearMap.mem_ker,map_sub,hx,hu,sub_self]
  have e := (Submodule.mem_orthogonal (LinearMap.ker B) u).mp
    ((freeTrace B onto).symm z).property (x-u) hz
  change ⟪x,x⟫ = ⟪u,u⟫ + ⟪x-u,x-u⟫
  rw [inner_sub_left] at e
  rw [inner_sub_left, inner_sub_right, inner_sub_right,real_inner_comm x u]
  linarith

end

abbrev Harmonic (n : ℕ) [NeZero n] : Type := ↥((LinearMap.ker (side n))ᗮ)
def traceIso (n : ℕ) [NeZero n] : Harmonic n ≃ₗ[ℝ] Edge n :=
  freeTrace (side n) (side_onto n)

theorem harmonic_dimension (n : ℕ) [NeZero n] : finrank ℝ (Harmonic n) = n+1 := by
  rw [(traceIso n).finrank_eq,finrank_pi,Fintype.card_fin]

def corners (n : ℕ) [NeZero n] : Harmonic n →ₗ[ℝ] (Bool → ℝ) where
  toFun u b := traceIso n u (if b then Fin.last n else 0)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

theorem corners_onto (n : ℕ) [NeZero n] : Function.Surjective (corners n) := by
  intro z
  refine ⟨(traceIso n).symm (fun i => z (decide (i = Fin.last n))),?_⟩
  have nz : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro eq
    exact NeZero.ne n (by simpa using (congrArg Fin.val eq).symm)
  funext i
  cases i <;> simp [corners,nz]

abbrev Fine (n : ℕ) [NeZero n] :=
  (corners n).ker

abbrev perpSpace (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : Submodule ℝ F) : Submodule ℝ F := Dᗮ

abbrev Primal (n : ℕ) [NeZero n] := perpSpace (Harmonic n) (Fine n)

theorem splits_dim (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (D : Submodule ℝ F) :
    finrank ℝ D + finrank ℝ (perpSpace F D) = finrank ℝ F :=
  D.finrank_add_finrank_orthogonal

def makePrimal (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (B : F →ₗ[ℝ] (Bool → ℝ)) (h : Function.Surjective B) :
    (perpSpace F B.ker) ≃ₗ[ℝ] (Bool → ℝ) := freeTrace B h

set_option maxHeartbeats 800000 in
def coarseIso (n : ℕ) [NeZero n] : Primal n ≃ₗ[ℝ] (Bool → ℝ) :=
  makePrimal (Harmonic n) (corners n) (corners_onto n)

theorem coarse_dimension (n : ℕ) [NeZero n] : finrank ℝ (Primal n) = 2 := by
  rw [(coarseIso n).finrank_eq,finrank_pi,Fintype.card_bool]

theorem fine_dimension (n : ℕ) [NeZero n] : finrank ℝ (Fine n) + 1 = n := by
  have eq := splits_dim (Harmonic n) (Fine n)
  change finrank ℝ (Fine n) + finrank ℝ (Primal n) = _ at eq
  rw [coarse_dimension,harmonic_dimension] at eq
  omega

end P1

section BDDC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The partially assembled pair has only constraint values in common.
The data are the assembled Schur operator applied to u and tested against
weighted averaging. Both component products use the same unscaled form. -/
def PartialSolve (D : Submodule ℝ E) (a b t : ℝ) (u x y : E) : Prop :=
  x-y ∈ D ∧ ∀ v w : E, v-w ∈ D →
    a * ⟪x,v⟫ + b * ⟪y,w⟫ = (a+b) * ⟪u,t • v + (1-t) • w⟫

def localAnswer (D : Submodule ℝ E) (r : ℝ) (u : E) : E :=
  (u - D.starProjection u) + r • D.starProjection u

theorem star_mem (D : Submodule ℝ E) (u : E) : D.starProjection u ∈ D :=
  (D.orthogonalProjectionOnto u).property

theorem partial_solve (D : Submodule ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) (u : E) : PartialSolve D a b t u
    (localAnswer D ((a+b)*t/a) u) (localAnswer D ((a+b)*(1-t)/b) u) := by
  constructor
  · unfold localAnswer
    rw [add_sub_add_left_eq_sub]
    exact D.sub_mem (D.smul_mem _ (star_mem D u)) (D.smul_mem _ (star_mem D u))
  intro v w h
  have hz := (Submodule.mem_orthogonal D _).mp
    (Submodule.sub_starProjection_mem_orthogonal u) (v-w) h
  rw [real_inner_comm, inner_sub_right, inner_sub_left, inner_sub_left] at hz
  have e : ⟪u,v⟫ = ⟪D.starProjection u,v⟫ + (⟪u,w⟫ - ⟪D.starProjection u,w⟫) := by linarith
  simp only [localAnswer,inner_add_left,inner_sub_left,real_inner_smul_left,
    inner_add_right,real_inner_smul_right,e]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem partial_unique {D : Submodule ℝ E} {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) {u x y x' y' : E}
    (p : PartialSolve D a b t u x y) (q : PartialSolve D a b t u x' y') :
    x = x' ∧ y = y' := by
  have hz : x-x'-(y-y') ∈ D := by
    rw [sub_sub_sub_comm]
    exact D.sub_mem p.1 q.1
  have e := (p.2 _ _ hz).trans (q.2 _ _ hz).symm
  have z : a * ⟪x-x',x-x'⟫ + b * ⟪y-y',y-y'⟫ = 0 := by
    rw [inner_sub_left,inner_sub_left (x := y)]
    linarith
  have hx := mul_nonneg ha.le (real_inner_self_nonneg (x := x-x'))
  have hy := mul_nonneg hb.le (real_inner_self_nonneg (x := y-y'))
  constructor
  · by_contra h
    have hpos := mul_pos ha (real_inner_self_pos.mpr (sub_ne_zero.mpr h))
    linarith
  · by_contra h
    have hpos := mul_pos hb (real_inner_self_pos.mpr (sub_ne_zero.mpr h))
    linarith

def gain (a b t : ℝ) := (a+b) * (t^2/a + (1-t)^2/b)

theorem gain_excess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    gain a b t = 1 + ((a+b)*t-a)^2/(a*b) := by
  unfold gain
  field_simp
  ring

theorem gain_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) : 1 ≤ gain a b t := by
  rw [gain_excess ha hb]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos ha hb).le)

theorem exact_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    gain a b t = 1 ↔ t = a/(a+b) := by
  rw [gain_excess ha hb, add_eq_left, div_eq_zero_iff]
  simp only [(mul_pos ha hb).ne',or_false,sq_eq_zero_iff,sub_eq_zero]
  rw [eq_div_iff (add_pos ha hb).ne',mul_comm]

def corrected (D : Submodule ℝ E) (a b t : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + (gain a b t - 1) • D.starProjection.toLinearMap

theorem average_solution {D : Submodule ℝ E} {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u x y : E} (p : PartialSolve D a b t u x y) :
    t • x + (1-t) • y = corrected D a b t u := by
  obtain ⟨rflx,rfly⟩ := partial_unique ha hb p (partial_solve D ha hb t u)
  rw [rflx,rfly]
  change _ = u + (gain a b t - 1) • D.starProjection u
  unfold localAnswer
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,add_sub_cancel,
    one_smul,smul_smul,smul_smul,← add_smul]
  have e : t * ((a+b)*t/a) + (1-t) * ((a+b)*(1-t)/b) = gain a b t := by
    unfold gain
    ring
  rw [e,sub_smul,one_smul]
  abel

theorem exact_correction (D : Submodule ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    corrected D a b (a/(a+b)) = LinearMap.id := by
  rw [corrected,(exact_weight ha hb _).mpr rfl,sub_self,zero_smul,add_zero]

theorem corner_mode {D : Submodule ℝ E} {u : E} (h : u ∈ Dᗮ) (a b t : ℝ) :
    corrected D a b t u = u := by
  change u + (gain a b t - 1) • D.starProjection u = u
  rw [(D.starProjection_apply_eq_zero_iff).mpr h,smul_zero,add_zero]

theorem edge_mode {D : Submodule ℝ E} {u : E} (h : u ∈ D) (a b t : ℝ) :
    corrected D a b t u = gain a b t • u := by
  change u + (gain a b t - 1) • D.starProjection u = _
  rw [Submodule.starProjection_eq_self_iff.mpr h,sub_smul,one_smul,add_sub_cancel]

end BDDC

section MeshEstimate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The positive spectral condition number. Both endpoints must be attained. -/
def SpectralRatio (A : E →ₗ[ℝ] E) (k : ℝ) : Prop :=
  ∃ l r : ℝ, 0 < l ∧ End.HasEigenvalue A l ∧ End.HasEigenvalue A r ∧
    (∀ μ, End.HasEigenvalue A μ → l ≤ μ ∧ μ ≤ r) ∧ k = r / l

omit [FiniteDimensional ℝ E] in
theorem ratio_unique {A : E →ₗ[ℝ] E} {k j : ℝ} (p : SpectralRatio A k)
    (q : SpectralRatio A j) : k = j := by
  obtain ⟨l,r,_,hl,hr,h,rfl⟩ := p
  obtain ⟨m,s,_,hm,hs,g,rfl⟩ := q
  rw [le_antisymm (h m hm).1 (g l hl).1,le_antisymm (g r hr).2 (h s hs).2]

theorem project_pair (D : Submodule ℝ E) (u v : E) :
    ⟪D.starProjection u,v⟫ = ⟪D.starProjection u,D.starProjection v⟫ := by
  have h := (Submodule.mem_orthogonal D _).mp
    (Submodule.sub_starProjection_mem_orthogonal v) _ (star_mem D u)
  rwa [inner_sub_right,sub_eq_zero] at h

theorem correction_symmetric (D : Submodule ℝ E) (a b t : ℝ) (u v : E) :
    ⟪corrected D a b t u,v⟫ = ⟪u,corrected D a b t v⟫ := by
  change ⟪u + (gain a b t - 1) • D.starProjection u,v⟫ =
    ⟪u,v + (gain a b t - 1) • D.starProjection v⟫
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    project_pair D u v,real_inner_comm (D.starProjection v) u,project_pair D v u,real_inner_comm (D.starProjection u) (D.starProjection v)]

theorem correction_positive (D : Submodule ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) {u : E} (hu : u ≠ 0) : 0 < ⟪corrected D a b t u,u⟫ := by
  change 0 < ⟪u + (gain a b t - 1) • D.starProjection u,u⟫
  rw [inner_add_left,real_inner_smul_left,project_pair]
  exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu)
    (mul_nonneg (sub_nonneg.mpr (gain_ge ha hb t)) real_inner_self_nonneg)

theorem two_modes (D : Submodule ℝ E) {a b t μ : ℝ}
    (h : End.HasEigenvalue (corrected D a b t) μ) : μ = 1 ∨ μ = gain a b t := by
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have eq := End.mem_eigenspace_iff.mp hu
  change u + (gain a b t - 1) • D.starProjection u = μ • u at eq
  by_cases hd : D.starProjection u = 0
  · rw [hd,smul_zero,add_zero] at eq
    left
    exact smul_left_injective ℝ hne (eq.symm.trans (one_smul ℝ u).symm)
  · right
    have e := congrArg D.starProjection eq
    rw [map_add,map_smul,map_smul,
      Submodule.starProjection_eq_self_iff.mpr (star_mem D u),sub_smul,one_smul,add_sub_cancel] at e
    exact smul_left_injective ℝ hd e.symm

theorem attained (D : Submodule ℝ E) (hf : 0 < finrank ℝ D)
    (hc : 0 < finrank ℝ (perpSpace E D)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) : SpectralRatio (corrected D a b t) (gain a b t) := by
  have nd : D ≠ ⊥ := by intro h; rw [h] at hf; simp at hf
  have nc : Dᗮ ≠ ⊥ := by
    change 0 < finrank ℝ Dᗮ at hc
    intro h
    rw [h] at hc
    simp at hc
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nc
  obtain ⟨y,hy,hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nd
  refine ⟨1,gain a b t,one_pos,?_,?_,?_,(div_one _).symm⟩
  · intro h
    change End.eigenspace (corrected D a b t) 1 = ⊥ at h
    have m : x ∈ End.eigenspace (corrected D a b t) 1 :=
      End.mem_eigenspace_iff.mpr ((corner_mode hx a b t).trans (one_smul ℝ x).symm)
    rw [h] at m
    exact hne (by simpa using m)
  · intro h
    change End.eigenspace (corrected D a b t) (gain a b t) = ⊥ at h
    have m := End.mem_eigenspace_iff.mpr (edge_mode hy a b t)
    rw [h] at m
    exact hyne (by simpa using m)
  · intro μ hm
    rcases two_modes D hm with rfl | rfl
    · exact ⟨le_rfl,gain_ge ha hb t⟩
    · exact ⟨gain_ge ha hb t,le_rfl⟩

set_option maxHeartbeats 850000 in
def meshOperator (n : ℕ) [NeZero n] (a b t : ℝ) : Harmonic n →ₗ[ℝ] Harmonic n :=
  corrected (E := Harmonic n) (Fine n) a b t

set_option maxHeartbeats 850000 in
theorem mesh_ratio (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    SpectralRatio (E := Harmonic n) (meshOperator n a b t) (1 + ((a+b)*t-a)^2/(a*b)) := by
  rw [← gain_excess ha hb]
  apply attained (E := Harmonic n) (Fine n) _ _ ha hb t
  · have hf := fine_dimension n
    omega
  · change 0 < finrank ℝ (Primal n)
    rw [coarse_dimension]
    decide

end MeshEstimate

section P1Assembly

variable {n : ℕ}

/-- The four legs of each square carry the two affine gradient products.
Area is h²/2. One copy of each component is used per triangle. -/
def stiffness (h : ℝ) (u v : Grid n) : ℝ :=
  ∑ k, (h^2/2) * (((legs n u) k/h)*((legs n v) k/h))

theorem stiffness_eq {h : ℝ} (hh : 0 < h) (u v : Grid n) :
    stiffness h u v = ⟪legs n u,legs n v⟫ / 2 := by
  rw [leg_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simpa using right_triangle hh (legs n u i) 0 (legs n v i) 0

variable [NeZero n]

def harmonicGrid (n : ℕ) [NeZero n] (z : Edge n) : Grid n :=
  (gridEnergy n).symm ((traceIso n).symm z).val

theorem trace_grid (z : Edge n) : harmonicGrid n z 0 = z :=
  (traceIso n).apply_symm_apply z

theorem harmonic_form {h : ℝ} (hh : 0 < h) (z w : Edge n) :
    stiffness h (harmonicGrid n z) (harmonicGrid n w) =
      ⟪(traceIso n).symm z,(traceIso n).symm w⟫ / 2 := by
  have rep (r : Edge n) : legs n (harmonicGrid n r) = ((traceIso n).symm r).val.val :=
    congrArg Subtype.val ((gridEnergy n).apply_symm_apply ((traceIso n).symm r).val)
  rw [stiffness_eq hh,rep,rep]
  rfl

theorem assembled_form {h : ℝ} (hh : 0 < h) (a b : ℝ) (z w : Edge n) :
    a * stiffness h (harmonicGrid n z) (harmonicGrid n w) +
    b * stiffness h (harmonicGrid n z) (harmonicGrid n w) =
    (a+b) * ⟪(traceIso n).symm z,(traceIso n).symm w⟫ / 2 := by
  rw [harmonic_form hh]
  ring

theorem endpoint_match (x y : Harmonic n) :
    x-y ∈ Fine n ↔ corners n x = corners n y := by
  change corners n (x-y) = 0 ↔ _
  rw [map_sub,sub_eq_zero]

theorem coarse_values (n : ℕ) [NeZero n] (z : Bool → ℝ) :
    corners n ((coarseIso n).symm z).val = z :=
  (coarseIso n).apply_symm_apply z

theorem minimum_trace (x : Cell n) (z : Edge n) (hz : side n x = z) :
    let y := ((traceIso n).symm z).val
    ⟪x,x⟫ = ⟪y,y⟫ + ⟪x-y,x-y⟫ :=
  lifting_energy (side n) (side_onto n) z x hz

end P1Assembly

/-- Specialize B to corners n to obtain the two minimizing vertex columns. -/
theorem minimum_corners (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (B : F →ₗ[ℝ] (Bool → ℝ)) (onto : Function.Surjective B)
    (x : F) (z : Bool → ℝ) (hz : B x = z) :
    let y := ((makePrimal F B onto).symm z).val
    ⟪x,x⟫ = ⟪y,y⟫ + ⟪x-y,x-y⟫ :=
  lifting_energy B onto z x hz

section Certificate

/-- A statement about the operator realized by solving the constrained equations,
including existence, uniqueness and identification after weighted averaging. -/
def Realizes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Submodule ℝ E) (a b t : ℝ) (A : E →ₗ[ℝ] E) : Prop :=
  ∀ u : E, ∃ x y : E, PartialSolve D a b t u x y ∧
    t • x + (1-t) • y = A u ∧
    ∀ v w : E, PartialSolve D a b t u v w → v = x ∧ w = y

theorem solve_and_average (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : Submodule ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) : Realizes E D a b t (corrected D a b t) := by
  intro u
  have h := partial_solve D ha hb t u
  exact ⟨_,_,h,average_solution ha hb h,fun _ _ p => partial_unique ha hb p h⟩

theorem mirror_bddc (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Realizes (Harmonic n) (Fine n) a b t (meshOperator n a b t) ∧
    SpectralRatio (E := Harmonic n) (meshOperator n a b t) (1 + ((a+b)*t-a)^2/(a*b)) :=
  ⟨solve_and_average (Harmonic n) (Fine n) ha hb t, mesh_ratio n hn ha hb t⟩

theorem refinement_invariant (m n : ℕ) [NeZero m] [NeZero n] (hm : 2 ≤ m)
    (hn : 2 ≤ n) {a b t k j : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : SpectralRatio (E := Harmonic m) (meshOperator m a b t) k)
    (q : SpectralRatio (E := Harmonic n) (meshOperator n a b t) j) : k = j :=
  (ratio_unique (E := Harmonic m) p (mirror_bddc m hm ha hb t).2).trans
    (ratio_unique (E := Harmonic n) q (mirror_bddc n hn ha hb t).2).symm

end Certificate

/-! Scalar BDDC averaging with a prescribed jump space.
See Contrast.md for the two optimization problems and ScalingSources.md for the literature.
The variational form uses doubled P1 energies on both sides. -/

section Comparison

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- A real symmetric positive definite form, with no reference norm. -/
structure Energy (X : Type) [AddCommGroup X] [Module ℝ X] where
  form : LinearMap.BilinForm ℝ X
  sym : ∀ x y, form x y = form y x
  pos : ∀ x, x ≠ 0 → 0 < form x x

theorem form_nonneg (A : Energy X) (x : X) : 0 ≤ A.form x x := by
  by_cases h : x = 0
  · simp [h]
  exact (A.pos x h).le

theorem form_zero (A : Energy X) {x : X} (h : A.form x x ≤ 0) : x = 0 := by
  by_contra hn
  exact not_lt.mpr h (A.pos x hn)

theorem form_regular (A : Energy X) : A.form.Nondegenerate :=
  ⟨fun x hx => form_zero A (hx x).le, fun x hx => form_zero A (hx x).le⟩

theorem form_unique (A : Energy X) {x y : X} (h : ∀ v, A.form x v = A.form y v) :
    x = y := by
  apply sub_eq_zero.mp
  apply (form_regular A).1
  intro v
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

def pullEnergy (A : Energy X) (T : Y →ₗ[ℝ] X) (inj : Function.Injective T) :
    Energy Y where
  form := A.form.comp T T
  sym x y := A.sym (T x) (T y)
  pos x hx := A.pos (T x) (fun hz => hx (inj (hz.trans (map_zero T).symm)))

def solveEnergy [FiniteDimensional ℝ X] (A : Energy X) : Module.Dual ℝ X →ₗ[ℝ] X :=
  (A.form.toDual (form_regular A)).symm.toLinearMap

theorem solve_test [FiniteDimensional ℝ X] (A : Energy X) (f : Module.Dual ℝ X) (v : X) :
    A.form (solveEnergy A f) v = f v :=
  LinearMap.BilinForm.apply_toDual_symm_apply f v

/-- Remove the zero-trace correction from an arbitrary linear extension. -/
def harmonicLift [FiniteDimensional ℝ X] (A : Energy X) (R : X →ₗ[ℝ] Y)
    (J : Y →ₗ[ℝ] X) : Y →ₗ[ℝ] X :=
  let K := ker R
  let a := pullEnergy A K.subtype K.subtype_injective
  J - K.subtype ∘ₗ solveEnergy a ∘ₗ K.subtype.dualMap ∘ₗ A.form ∘ₗ J

theorem harmonic_trace [FiniteDimensional ℝ X] (A : Energy X) {R : X →ₗ[ℝ] Y}
    {J : Y →ₗ[ℝ] X} (hj : Function.LeftInverse R J) :
    Function.LeftInverse R (harmonicLift A R J) := by
  intro z
  have h0 (v : ker R) : R ((ker R).subtype v) = 0 := v.property
  simp only [harmonicLift, LinearMap.sub_apply, comp_apply, map_sub, hj z,h0,sub_zero]

theorem harmonic_stationary [FiniteDimensional ℝ X] (A : Energy X) (R : X →ₗ[ℝ] Y)
    (J : Y →ₗ[ℝ] X) (z : Y) (v : X) (hv : R v = 0) :
    A.form (harmonicLift A R J z) v = 0 := by
  let K := ker R
  let a := pullEnergy A K.subtype K.subtype_injective
  let f := K.subtype.dualMap (A.form (J z))
  have step := solve_test a f (⟨v,hv⟩ : K)
  change A.form (J z - K.subtype (solveEnergy a f)) v = 0
  rw [map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr step.symm

def schurForm [FiniteDimensional ℝ X] (A : Energy X) {R : X →ₗ[ℝ] Y}
    {J : Y →ₗ[ℝ] X} (hj : Function.LeftInverse R J) : Energy Y :=
  pullEnergy A (harmonicLift A R J) (harmonic_trace A hj).injective

theorem schur_min [FiniteDimensional ℝ X] (A : Energy X) {R : X →ₗ[ℝ] Y}
    {J : Y →ₗ[ℝ] X} (hj : Function.LeftInverse R J) (z : Y) (x : X) (hx : R x = z) :
    (schurForm A hj).form z z ≤ A.form x x := by
  let y := harmonicLift A R J z
  have e := harmonic_stationary A R J z (x-y) (by rw [map_sub,hx,harmonic_trace A hj z,sub_self])
  have b := form_nonneg A (x-y)
  change A.form y y ≤ _
  change A.form y (x-y) = 0 at e
  rw [map_sub] at e
  simp only [map_sub, LinearMap.sub_apply, A.sym x y] at b
  linarith

/-- The two local minimizers need not agree. -/
theorem schur_order [FiniteDimensional ℝ X] (A B : Energy X) {R : X →ₗ[ℝ] Y}
    {J : Y →ₗ[ℝ] X} (hj : Function.LeftInverse R J) {r : ℝ} (hr : 0 ≤ r)
    (cmp : ∀ x, r * B.form x x ≤ A.form x x) (z : Y) :
    r * (schurForm B hj).form z z ≤ (schurForm A hj).form z z := by
  exact (mul_le_mul_of_nonneg_left
    (schur_min B hj z _ (harmonic_trace A hj z)) hr).trans (cmp _)

theorem schur_upper [FiniteDimensional ℝ X] (A B : Energy X) {R : X →ₗ[ℝ] Y}
    {J : Y →ₗ[ℝ] X} (hj : Function.LeftInverse R J) {r : ℝ}
    (cmp : ∀ x, A.form x x ≤ r * B.form x x) (z : Y) :
    (schurForm A hj).form z z ≤ r * (schurForm B hj).form z z :=
  (schur_min A hj z _ (harmonic_trace B hj z)).trans (cmp _)

end Comparison

section Envelope

variable {X : Type} [AddCommGroup X] [Module ℝ X]

def blend (t : ℝ) (x y : X) : X := t • x + (1-t) • y

theorem blend_diag (t : ℝ) (x : X) : blend t x x = x := by
  rw [blend, ← add_smul, add_sub_cancel, one_smul]

/-- A completion of squares works even when the comparison form is singular. -/
theorem weighted_square (D : LinearMap.BilinForm ℝ X)
    (ps : ∀ z, 0 ≤ D z z) {r c : ℝ} (hr : 0 < r)
    (t : ℝ) (hc : gain r 1 t ≤ c) (x y : X) :
    (r+1) * D (blend t x y) (blend t x y) ≤ c * (r * D x x + D y y) := by
  have id : gain r 1 t * (r * D x x + D y y) -
      (r+1) * D (blend t x y) (blend t x y) =
      ((r+1)/r) * D ((r*(1-t)) • x - t • y) ((r*(1-t)) • x - t • y) := by
    simp only [gain, blend, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring
  exact (sub_nonneg.mp (id.symm ▸
    mul_nonneg (div_nonneg (by linarith : 0 ≤ r+1) hr.le) (ps _) :
    0 ≤ gain r 1 t * (r * D x x + D y y) -
      (r+1) * D (blend t x y) (blend t x y))).trans
      (mul_le_mul_of_nonneg_right hc (add_nonneg (mul_nonneg hr.le (ps x)) (ps y)))

def envelope (l u t : ℝ) := max (gain l 1 t) (gain u 1 t)

def Compared (A B : Energy X) (l u : ℝ) : Prop :=
  ∀ x, l * B.form x x ≤ A.form x x ∧ A.form x x ≤ u * B.form x x

theorem envelope_ge {l : ℝ} (hl : 0 < l) (u t : ℝ) : 1 ≤ envelope l u t :=
  (gain_ge hl zero_lt_one t).trans (le_max_left _ _)

theorem comparison_average (A B : Energy X) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (cmp : Compared A B l u) (t : ℝ) (x y : X) :
    A.form (blend t x y) (blend t x y) + B.form (blend t x y) (blend t x y) ≤
      envelope l u t * (A.form x x + B.form y y) := by
  have left : gain l 1 t ≤ envelope l u t := le_max_left _ _
  rcases hu.eq_or_lt with rfl | h
  · have eq (z : X) := le_antisymm (cmp z).2 (cmp z).1
    rw [eq (blend t x y), eq x]
    linarith only [weighted_square B.form (form_nonneg B) hl t left x y]
  have right : gain u 1 t ≤ envelope l u t := le_max_right _ _
  have a := weighted_square (A.form - l • B.form)
    (fun z => sub_nonneg.mpr (cmp z).1) (hl.trans h) t right x y
  have b := weighted_square (u • B.form - A.form)
    (fun z => sub_nonneg.mpr (cmp z).2) hl t left x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at a b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [a,b]

/-- The optimal scalar is specified by its odds, the positive geometric mean. -/
def balanced (l u : ℝ) := Real.sqrt (l*u) / (1 + Real.sqrt (l*u))

theorem balance_values {l u s : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hs : 0 < s) (e : s^2 = l*u) :
    gain l 1 (s/(1+s)) = gain u 1 (s/(1+s)) := by
  have hp : 0 < 1+s := by linarith
  unfold gain
  field_simp
  grind +ring

theorem gain_rise {r p t : ℝ} (hr : 0 < r)
    (hp : r ≤ (r+1)*p) (h : p < t) : gain r 1 p < gain r 1 t := by
  rw [gain_excess hr zero_lt_one, gain_excess hr zero_lt_one]
  have e := mul_lt_mul_of_pos_left h (show 0 < r+1 by linarith)
  exact add_lt_add_right (div_lt_div_of_pos_right
    (pow_lt_pow_left₀ (sub_lt_sub_right e r) (sub_nonneg.mpr hp) (by decide : 2 ≠ 0))
    (mul_pos hr zero_lt_one)) _

theorem gain_fall {r p t : ℝ} (hr : 0 < r)
    (hp : (r+1)*p ≤ r) (h : t < p) : gain r 1 p < gain r 1 t := by
  rw [gain_excess hr zero_lt_one, gain_excess hr zero_lt_one]
  have e := mul_lt_mul_of_pos_left h (show 0 < r+1 by linarith)
  have sq : ((r+1)*p-r)^2 < ((r+1)*t-r)^2 := by
    rw [← neg_sq, ← neg_sq ((r+1)*t-r), neg_sub, neg_sub]
    exact pow_lt_pow_left₀ (sub_lt_sub_left e r) (sub_nonneg.mpr hp) (by decide)
  exact add_lt_add_right (div_lt_div_of_pos_right sq (mul_pos hr zero_lt_one)) _

theorem minimax_weight {l u : ℝ} (hl : 0 < l) (hu : l ≤ u) {t : ℝ}
    (ht : t ≠ balanced l u) :
    envelope l u (balanced l u) < envelope l u t := by
  let s := Real.sqrt (l*u)
  have h := hl.trans_le hu
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hl h)
  have e : s^2 = l*u := Real.sq_sqrt (mul_pos hl h).le
  have hp : 0 < 1+s := by linarith
  have he : gain l 1 (balanced l u) = gain u 1 (balanced l u) :=
    balance_values hl h hs e
  rcases lt_or_gt_of_ne ht with ht | ht
  · have hi : s ≤ u := by nlinarith
    have g : (u+1)*balanced l u ≤ u := by
      change (u+1)*(s/(1+s)) ≤ u
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith
    rw [envelope, he, max_self]
    exact (gain_fall h g ht).trans_le (le_max_right _ _)
  · have lo : l ≤ s := by nlinarith
    have g : l ≤ (l+1)*balanced l u := by
      change l ≤ (l+1)*(s/(1+s))
      rw [← mul_div_assoc, le_div_iff₀ hp]
      linarith
    rw [envelope, ← he, max_self]
    exact (gain_rise hl g ht).trans_le (le_max_left _ _)

end Envelope

section Auxiliary

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def Stable (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X) (c : ℝ) : Prop :=
  ∀ v, S.form (L v) (L v) ≤ c * H.form v v

def Upper (S : Energy X) (M : X →ₗ[ℝ] X) (c : ℝ) : Prop :=
  ∀ z, S.form z (M z) ≤ c * S.form z z

theorem energy_difference (H : Energy Y) (p v : Y) (t : ℝ) :
    H.form (p - t • v) (p - t • v) =
      H.form p p - 2*t*H.form p v + t^2 * H.form v v := by
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, H.sym v p]
  ring

theorem mode_of_eq (M : X →ₗ[ℝ] X) {x : X} {c : ℝ} (hx : x ≠ 0)
    (he : M x = c • x) : End.HasEigenvalue M c := by
  intro h
  have m : x ∈ End.eigenspace M c := End.mem_eigenspace_iff.mpr he
  change End.eigenspace M c = ⊥ at h
  rw [h] at m
  exact hx (by simpa using m)

variable [FiniteDimensional ℝ Y]

def auxiliary (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X) : X →ₗ[ℝ] Y :=
  solveEnergy H ∘ₗ L.dualMap ∘ₗ S.form

def action (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X) : X →ₗ[ℝ] X :=
  L ∘ₗ auxiliary S H L

theorem aux_test (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X) (z : X) (v : Y) :
    H.form (auxiliary S H L z) v = S.form z (L v) :=
  solve_test H (L.dualMap (S.form z)) v

theorem action_sym (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X) (z w : X) :
    S.form z (action S H L w) = S.form w (action S H L z) := by
  change S.form z (L _) = S.form w (L _)
  rw [← aux_test, H.sym, aux_test]

theorem action_lower (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X)
    (J : X →ₗ[ℝ] Y) (inv : Function.LeftInverse L J)
    (iso : ∀ z, H.form (J z) (J z) = S.form z z) (z : X) :
    S.form z z ≤ S.form z (action S H L z) := by
  have h := form_nonneg H (auxiliary S H L z - (1:ℝ) • J z)
  rw [energy_difference, aux_test, aux_test, iso, inv z] at h
  change S.form z z ≤ S.form z (L (auxiliary S H L z))
  linarith

theorem stable_iff (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X)
    {c : ℝ} (hc : 0 < c) :
    Stable S H L c ↔ Upper S (action S H L) c := by
  constructor
  · intro h z
    let p := auxiliary S H L z
    have bound := h p
    rw [show H.form p p = S.form z (L p) from aux_test S H L z p] at bound
    have nn := form_nonneg S (L p - c • z)
    rw [energy_difference, S.sym (L p) z] at nn
    change S.form z (L p) ≤ c * S.form z z
    apply le_of_mul_le_mul_left _ hc
    linarith only [bound,nn]
  · intro h v
    have b := h (L v)
    let p := auxiliary S H L (L v)
    have nn := form_nonneg H (p - c • v)
    rw [energy_difference, show H.form p p = S.form (L v) (L p) from aux_test S H L _ _,
      show H.form p v = S.form (L v) (L v) from aux_test S H L _ _] at nn
    change S.form (L v) (L p) ≤ c * S.form (L v) (L v) at b
    apply le_of_mul_le_mul_left _ hc
    linarith only [b,nn]

theorem sharp_mode (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X)
    {c : ℝ} (hc : 0 < c) (st : Stable S H L c) {v : Y} (hv : L v ≠ 0)
    (att : S.form (L v) (L v) = c * H.form v v) :
    End.HasEigenvalue (action S H L) c := by
  have b := (stable_iff S H L hc).mp st (L v)
  let p := auxiliary S H L (L v)
  have eq : p = c • v := by
    apply sub_eq_zero.mp
    apply form_zero H
    rw [energy_difference, show H.form p p = S.form (L v) (L p) from aux_test S H L _ _,
      show H.form p v = S.form (L v) (L v) from aux_test S H L _ _]
    change S.form (L v) (L p) ≤ c * S.form (L v) (L v) at b
    rw [att] at b ⊢
    linarith
  apply mode_of_eq _ hv
  change L p = _
  rw [eq, map_smul]

theorem mode_bounds (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X)
    (J : X →ₗ[ℝ] Y) (inv : Function.LeftInverse L J)
    (iso : ∀ z, H.form (J z) (J z) = S.form z z) {c : ℝ}
    (hc : 0 < c) (st : Stable S H L c) {μ : ℝ}
    (e : End.HasEigenvalue (action S H L) μ) : 1 ≤ μ ∧ μ ≤ c := by
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  have a := action_lower S H L J inv iso z
  have b := (stable_iff S H L hc).mp st z
  rw [End.mem_eigenspace_iff.mp hz, map_smul, smul_eq_mul] at a b
  exact ⟨le_of_mul_le_mul_right (by simpa only [one_mul] using a) (S.pos z hn),
    le_of_mul_le_mul_right b (S.pos z hn)⟩

end Auxiliary

section Pairs

variable {X : Type} [AddCommGroup X] [Module ℝ X]

def paired (D : Submodule ℝ X) : Submodule ℝ (X × X) :=
  D.comap (LinearMap.fst ℝ X X - LinearMap.snd ℝ X X)

def pairOf {D : Submodule ℝ X} (x y : X) (h : x - y ∈ D) : paired D :=
  ⟨(x,y), h⟩

def firstTrace (D : Submodule ℝ X) : paired D →ₗ[ℝ] X :=
  LinearMap.fst ℝ X X ∘ₗ (paired D).subtype

def secondTrace (D : Submodule ℝ X) : paired D →ₗ[ℝ] X :=
  LinearMap.snd ℝ X X ∘ₗ (paired D).subtype

def jumpMap (D : Submodule ℝ X) := firstTrace D - secondTrace D

def meanMap (D : Submodule ℝ X) (t : ℝ) : paired D →ₗ[ℝ] X :=
  t • firstTrace D + (1-t) • secondTrace D

def joint (D : Submodule ℝ X) : X →ₗ[ℝ] paired D :=
  ((LinearMap.id : X →ₗ[ℝ] X).prod LinearMap.id).codRestrict (paired D)
    (fun x => (show x - x ∈ D by rw [sub_self]; exact D.zero_mem))

theorem joint_mean (D : Submodule ℝ X) (t : ℝ) :
    Function.LeftInverse (meanMap D t) (joint D) := fun x => blend_diag t x

theorem jump_in (D : Submodule ℝ X) (p : paired D) : jumpMap D p ∈ D := p.property

theorem joint_of_no_jump (D : Submodule ℝ X) (p : paired D) (hz : jumpMap D p = 0) :
    p = joint D (firstTrace D p) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact (sub_eq_zero.mp (show p.val.1 - p.val.2 = 0 from hz)).symm

def partialEnergy (D : Submodule ℝ X) (A B : Energy X) : Energy (paired D) where
  form := A.form.comp (firstTrace D) (firstTrace D) +
    B.form.comp (secondTrace D) (secondTrace D)
  sym v w := congrArg₂ (· + ·) (A.sym (firstTrace D v) (firstTrace D w))
    (B.sym (secondTrace D v) (secondTrace D w))
  pos v h := by
    by_cases hv : firstTrace D v = 0
    · have hn : secondTrace D v ≠ 0 := fun ht => h (Subtype.ext (Prod.ext hv ht))
      exact add_pos_of_nonneg_of_pos (form_nonneg A _) (B.pos _ hn)
    exact add_pos_of_pos_of_nonneg (A.pos _ hv) (form_nonneg B _)

def combined (A B : Energy X) : Energy X where
  form := A.form + B.form
  sym x y := congrArg₂ (· + ·) (A.sym x y) (B.sym x y)
  pos x h := add_pos_of_pos_of_nonneg (A.pos x h) (form_nonneg B x)

theorem joint_energy (D : Submodule ℝ X) (A B : Energy X) (z w : X) :
    (partialEnergy D A B).form (joint D z) (joint D w) = (combined A B).form z w := rfl

theorem mean_stable (D : Submodule ℝ X) (A B : Energy X) {l u : ℝ}
    (hl : 0 < l) (hu : l ≤ u) (cmp : Compared A B l u) (t : ℝ) :
    Stable (combined A B) (partialEnergy D A B) (meanMap D t) (envelope l u t) :=
  fun p => comparison_average A B hl hu cmp t (firstTrace D p) (secondTrace D p)

variable [FiniteDimensional ℝ X]

def bddc (D : Submodule ℝ X) (A B : Energy X) (t : ℝ) :=
  action (combined A B) (partialEnergy D A B) (meanMap D t)

theorem bddc_interval (D : Submodule ℝ X) (A B : Energy X) {l u : ℝ}
    (hl : 0 < l) (hu : l ≤ u) (cmp : Compared A B l u) (t : ℝ) {μ : ℝ}
    (he : End.HasEigenvalue (bddc D A B t) μ) : 1 ≤ μ ∧ μ ≤ envelope l u t :=
  mode_bounds _ _ _ (joint D) (joint_mean D t) (fun z => joint_energy D A B z z)
    (zero_lt_one.trans_le (envelope_ge hl u t)) (mean_stable D A B hl hu cmp t) he

theorem jump_kernel (D : Submodule ℝ X) (hd : D ≠ ⊤) (P : X →ₗ[ℝ] paired D) :
    ∃ z, z ≠ 0 ∧ jumpMap D (P z) = 0 := by
  have h : ker (jumpMap D ∘ₗ P) ≠ ⊥ := by
    intro he
    have onto := LinearMap.injective_iff_surjective.mp (ker_eq_bot.mp he)
    apply hd
    apply top_unique
    intro z _
    obtain ⟨v,rfl⟩ := onto z
    exact jump_in D (P v)
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨z,hn,hz⟩

theorem bddc_unit (D : Submodule ℝ X) (hd : D ≠ ⊤) (A B : Energy X) (t : ℝ) :
    End.HasEigenvalue (bddc D A B t) 1 := by
  let P := auxiliary (combined A B) (partialEnergy D A B) (meanMap D t)
  obtain ⟨z,hn,hj⟩ := jump_kernel D hd P
  have h := joint_of_no_jump D (P z) hj
  have eq : firstTrace D (P z) = z := by
    apply form_unique (combined A B)
    intro v
    rw [← joint_energy D A B, ← h]
    exact (aux_test (combined A B) (partialEnergy D A B) (meanMap D t) z (joint D v)).trans
      (congrArg ((combined A B).form z) (joint_mean D t v))
  apply mode_of_eq _ hn
  change meanMap D t (P z) = (1:ℝ) • z
  rw [one_smul, h, joint_mean D t, eq]

end Pairs

section Witness

variable {X : Type} [AddCommGroup X] [Module ℝ X]

theorem extremal_pair (A B : Energy X) (D : Submodule ℝ X) (hd : D ≠ ⊥)
    {r : ℝ} (hr : 0 < r) (prop : Compared A B r r) (t : ℝ) :
    ∃ v : paired D, meanMap D t v ≠ 0 ∧
      (combined A B).form (meanMap D t v) (meanMap D t v) =
        gain r 1 t * (partialEnergy D A B).form v v := by
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  let a := (r+1)*t/r
  let b := (r+1)*(1-t)
  let v : paired D := pairOf (a • z) (b • z) (D.sub_mem (D.smul_mem a hz) (D.smul_mem b hz))
  have h : meanMap D t v = gain r 1 t • z := by
    change t • a • z + (1-t) • b • z = _
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    dsimp [a,b,gain]
    ring
  refine ⟨v,?_,?_⟩
  · rw [h]
    exact smul_ne_zero (zero_lt_one.trans_le (gain_ge hr zero_lt_one t)).ne' hn
  rw [h]
  change A.form _ _ + B.form _ _ = gain r 1 t *
    (A.form (a • z) (a • z) + B.form (b • z) (b • z))
  have eq := le_antisymm (prop z).2 (prop z).1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, eq]
  dsimp only [a,b,gain]
  field_simp

variable [FiniteDimensional ℝ X]

theorem proportional_mode (A B : Energy X) (D : Submodule ℝ X) (hd : D ≠ ⊥)
    {r : ℝ} (hr : 0 < r) (prop : Compared A B r r) (t : ℝ) :
    End.HasEigenvalue (bddc D A B t) (gain r 1 t) := by
  obtain ⟨v,hv,eq⟩ := extremal_pair A B D hd hr prop t
  have st := mean_stable D A B hr le_rfl prop t
  rw [envelope,max_self] at st
  exact sharp_mode _ _ _ (zero_lt_one.trans_le (gain_ge hr zero_lt_one t)) st hv eq

theorem sharp_endpoints (A B : Energy X) (D : Submodule ℝ X) (fine : D ≠ ⊥)
    (coarse : D ≠ ⊤) {r : ℝ} (hr : 0 < r) (prop : Compared A B r r) (t : ℝ) :
    End.HasEigenvalue (bddc D A B t) 1 ∧
    End.HasEigenvalue (bddc D A B t) (gain r 1 t) ∧
    ∀ μ, End.HasEigenvalue (bddc D A B t) μ → 1 ≤ μ ∧ μ ≤ gain r 1 t := by
  refine ⟨bddc_unit D coarse A B t, proportional_mode A B D fine hr prop t, ?_⟩
  intro μ he
  simpa only [envelope,max_self] using bddc_interval D A B hr le_rfl prop t he

end Witness

section WeightedGrid

variable {n : ℕ}

/-- One diffusivity per triangle. Each right angle supplies two differences. -/
structure Material (n : ℕ) where
  value : Fin n → Fin n → Bool → ℝ
  positive : ∀ i j k, 0 < value i j k

def atLeg (a : Material n) (k : Legs n) := a.value k.1 k.2.1 k.2.2.2

def weightedForm (a : Material n) : LinearMap.BilinForm ℝ (Grid n) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ k, atLeg a k * (legs n x k * legs n y k))
    (by intro x y z; simp [add_mul, mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring)
    (by intro x y z; simp [mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring)

theorem weighted_sym (a : Material n) (x y : Grid n) :
    weightedForm a x y = weightedForm a y x := by
  change (∑ k, atLeg a k * (legs n x k * legs n y k)) =
    ∑ k, atLeg a k * (legs n y k * legs n x k)
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (legs n x i)]

theorem weighted_pos (a : Material n) (x : Grid n) (hx : x ≠ 0) :
    0 < weightedForm a x x := by
  have h : ∃ k, legs n x k ≠ 0 := by
    by_contra! he
    apply hx
    apply legs_injective n
    rw [map_zero]
    exact PiLp.ext he
  obtain ⟨k,hk⟩ := h
  change 0 < ∑ i, atLeg a i * (legs n x i * legs n x i)
  refine Finset.sum_pos' (fun i _ => mul_nonneg (a.positive _ _ _).le (mul_self_nonneg _))
    ⟨k,Finset.mem_univ _,?_⟩
  exact mul_pos (a.positive _ _ _) (mul_self_pos.mpr hk)

def gridForm (a : Material n) : Energy (Grid n) :=
  ⟨weightedForm a, weighted_sym a, weighted_pos a⟩

theorem weighted_assembly (a : Material n) {h : ℝ} (hh : 0 < h) (x y : Grid n) :
    ∑ k, atLeg a k * ((h^2 / 2) * ((legs n x k / h) * (legs n y k / h))) =
      (gridForm a).form x y / 2 := by
  change _ = (∑ k, atLeg a k * (legs n x k * legs n y k)) / 2
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

def Contrast (a b : Material n) (l u : ℝ) : Prop :=
  ∀ i j k, l * b.value i j k ≤ a.value i j k ∧ a.value i j k ≤ u * b.value i j k

theorem grid_compare (a b : Material n) {l u : ℝ} (h : Contrast a b l u) :
    Compared (gridForm a) (gridForm b) l u := by
  intro x
  let q (k : Legs n) := legs n x k * legs n x k
  change l * (∑ k, atLeg b k * q k) ≤ (∑ k, atLeg a k * q k) ∧
    (∑ k, atLeg a k * q k) ≤ u * (∑ k, atLeg b k * q k)
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro k _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ _ _).1 (mul_self_nonneg _)
  · apply Finset.sum_le_sum
    intro k _
    rw [← mul_assoc u]
    exact mul_le_mul_of_nonneg_right (h _ _ _).2 (mul_self_nonneg _)

variable [NeZero n]

def edgeTrace (n : ℕ) [NeZero n] : Grid n →ₗ[ℝ] Edge n where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constantExtension (n : ℕ) : Edge n →ₗ[ℝ] Grid n where
  toFun z := fun _ => z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trace_right (n : ℕ) [NeZero n] :
    Function.LeftInverse (edgeTrace n) (constantExtension n) := fun _ => rfl

def traceEnergy (a : Material n) : Energy (Edge n) :=
  schurForm (gridForm a) (trace_right n)

theorem trace_compare (a b : Material n) {l u : ℝ} (hl : 0 < l) (h : Contrast a b l u) :
    Compared (traceEnergy a) (traceEnergy b) l u :=
  fun z => ⟨schur_order (gridForm a) (gridForm b) (trace_right n) hl.le
      (fun x => (grid_compare a b h x).1) z,
    schur_upper (gridForm a) (gridForm b) (trace_right n)
      (fun x => (grid_compare a b h x).2) z⟩

end WeightedGrid

section Robust

variable {n : ℕ}

def interiorEdge (n : ℕ) : Submodule ℝ (Edge n) where
  carrier := {z | z 0 = 0 ∧ z (Fin.last n) = 0}
  add_mem' := by
    intro x y hx hy
    exact ⟨(congrArg₂ (· + ·) hx.1 hy.1).trans (zero_add _),
      (congrArg₂ (· + ·) hx.2 hy.2).trans (zero_add _)⟩
  zero_mem' := ⟨rfl,rfl⟩
  smul_mem' := by
    intro r x hx
    exact ⟨(congrArg (r • ·) hx.1).trans (smul_zero _),
      (congrArg (r • ·) hx.2).trans (smul_zero _)⟩

theorem endpoint_pair (x y : Edge n) :
    (x,y) ∈ paired (interiorEdge n) ↔ x 0 = y 0 ∧ x (Fin.last n) = y (Fin.last n) :=
  and_congr sub_eq_zero sub_eq_zero

theorem proper_edge (n : ℕ) : interiorEdge n ≠ ⊤ := by
  intro h
  have hm : (fun _ => (1:ℝ)) ∈ interiorEdge n := by rw [h]; trivial
  exact one_ne_zero hm.1

theorem active_edge (hn : 2 ≤ n) : interiorEdge n ≠ ⊥ := by
  let p : Fin (n+1) := ⟨1, by omega⟩
  let z : Edge n := fun i => if i = p then 1 else 0
  have hf : Fin.last n ≠ p := fun h => by
    have hv : n = 1 := congrArg Fin.val h
    omega
  have hz : z ∈ interiorEdge n := by
    change z 0 = 0 ∧ z (Fin.last n) = 0
    have h0 : (0 : Fin (n+1)) ≠ p := fun h => by
      have hv : (0:ℕ) = 1 := congrArg Fin.val h
      omega
    simp [z,h0,hf]
  intro h
  rw [h, Submodule.mem_bot] at hz
  have bad := congrFun hz p
  simp [z] at bad

def scaledMaterial (b : Material n) (r : ℝ) (hr : 0 < r) : Material n where
  value i j k := r * b.value i j k
  positive i j k := mul_pos hr (b.positive i j k)

theorem scaled_between (b : Material n) {l r u : ℝ} (hr : 0 < r) (h : l ≤ r) (g : r ≤ u) :
    Contrast (scaledMaterial b r hr) b l u :=
  fun i j k => ⟨mul_le_mul_of_nonneg_right h (b.positive i j k).le,
    mul_le_mul_of_nonneg_right g (b.positive i j k).le⟩

variable [NeZero n]

def weightedBDDC (a b : Material n) (t : ℝ) :=
  bddc (interiorEdge n) (traceEnergy a) (traceEnergy b) t

theorem weighted_bounds (a b : Material n) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (h : Contrast a b l u) (t : ℝ) :
    End.HasEigenvalue (weightedBDDC a b t) 1 ∧
    ∀ μ, End.HasEigenvalue (weightedBDDC a b t) μ → 1 ≤ μ ∧ μ ≤ envelope l u t :=
  ⟨bddc_unit _ (proper_edge n) _ _ t,
    fun _ he => bddc_interval _ _ _ hl hu (trace_compare a b hl h) t he⟩

theorem endpoint_witness (b : Material n) (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    End.HasEigenvalue (weightedBDDC (scaledMaterial b r hr) b t) (gain r 1 t) :=
  proportional_mode _ _ _ (active_edge hn) hr
    (trace_compare _ _ hr (scaled_between b hr le_rfl le_rfl)) t

/-- Hold the entire right-hand material field fixed, including its internal jumps. -/
def UniformCeiling (b : Material n) (l u t c : ℝ) : Prop :=
  ∀ a : Material n, Contrast a b l u →
    ∀ μ, End.HasEigenvalue (weightedBDDC a b t) μ → μ ≤ c

theorem sharp_ceiling (b : Material n) (hn : 2 ≤ n) {l u : ℝ}
    (hl : 0 < l) (hu : l ≤ u) (t c : ℝ) :
    UniformCeiling b l u t c ↔ envelope l u t ≤ c := by
  constructor
  · intro h
    exact max_le (h _ (scaled_between b hl le_rfl hu) _ (endpoint_witness b hn hl t))
      (h _ (scaled_between b (hl.trans_le hu) hu le_rfl) _
        (endpoint_witness b hn (hl.trans_le hu) t))
  · intro h a cmp μ he
    exact ((weighted_bounds a b hl hu cmp t).2 μ he).2.trans h

/-- The same weight is the unique minimizer for every resolution with a fine mode. -/
theorem minimax_grid (b : Material n) (hn : 2 ≤ n) {l u : ℝ}
    (hl : 0 < l) (hu : l ≤ u) (t : ℝ) :
    UniformCeiling b l u t (envelope l u (balanced l u)) ↔ t = balanced l u := by
  rw [sharp_ceiling b hn hl hu]
  exact ⟨fun h => Classical.byContradiction fun g => (minimax_weight hl hu g).not_ge h,
    fun h => le_of_eq (congrArg (envelope l u) h)⟩

end Robust

section Complement

variable {X : Type} [AddCommGroup X] [Module ℝ X]

theorem swap_energy (H : Energy X) (p q : X) :
    H.form (H.form q q • p + H.form p p • q) (H.form q q • p + H.form p p • q) =
      H.form p p * H.form q q * H.form (p+q) (p+q) := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem swap_projection (H : Energy X) (P : X →ₗ[ℝ] X) {c : ℝ}
    (hc : 1 ≤ c) (hp : P ∘ₗ P = P) (st : Stable H H P c) (v : X) :
    H.form (v-P v) (v-P v) ≤ c * H.form v v := by
  let p := P v
  let q := v - P v
  have decomp : p + q = v := by unfold p q; abel
  have fixed : P p = p := DFunLike.congr_fun hp v
  have killed : P q = 0 := by
    change P (v - P v) = 0
    rw [map_sub, sub_eq_zero]
    exact fixed.symm
  change H.form q q ≤ _
  by_cases h : p = 0
  · rw [h, zero_add] at decomp
    rw [decomp]
    exact le_mul_of_one_le_left (form_nonneg H v) hc
  by_cases k : q = 0
  · rw [k]
    simpa using mul_nonneg (zero_le_one.trans hc) (form_nonneg H v)
  have g := st (H.form q q • p + H.form p p • q)
  rw [swap_energy, decomp, map_add, map_smul, map_smul, fixed, killed, smul_zero, add_zero,
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at g
  apply le_of_mul_le_mul_left _ (mul_pos (H.pos p h) (H.pos q k))
  linarith only [g]

theorem complementary_energy (H : Energy X) (P : X →ₗ[ℝ] X) {c : ℝ}
    (hc : 1 ≤ c) (hp : P ∘ₗ P = P) :
    Stable H H P c ↔ Stable H H (LinearMap.id - P) c := by
  refine ⟨fun h v => swap_projection H P hc hp h v, ?_⟩
  intro h v
  have idem : (LinearMap.id - P) ∘ₗ (LinearMap.id - P) = LinearMap.id - P := by
    apply LinearMap.ext
    intro x
    have hx : P (P x) = P x := DFunLike.congr_fun hp x
    simp only [comp_apply, LinearMap.sub_apply, id_apply, map_sub, hx, sub_self, sub_zero]
  simpa only [LinearMap.sub_apply, id_apply, sub_sub_cancel] using
    swap_projection H _ hc idem h v

def jumpCost (A B : Energy X) (d : X) (t : ℝ) :=
  (1-t)^2 * A.form d d + t^2 * B.form d d

theorem jump_energy (A B : Energy X) (D : Submodule ℝ X) (t : ℝ) (p : paired D) :
    let q := p - joint D (meanMap D t p)
    (partialEnergy D A B).form q q = jumpCost A B (jumpMap D p) t := by
  let q := p - joint D (meanMap D t p)
  have a : firstTrace D q = (1-t) • jumpMap D p := by
    change p.val.1 - blend t p.val.1 p.val.2 = (1-t) • (p.val.1 - p.val.2)
    simp only [blend, smul_sub, sub_smul, one_smul]
    abel
  have b : secondTrace D q = -(t • jumpMap D p) := by
    change p.val.2 - blend t p.val.1 p.val.2 = -(t • (p.val.1 - p.val.2))
    rw [blend, smul_sub, sub_smul, one_smul]
    abel
  change A.form (firstTrace D q) (firstTrace D q) +
    B.form (secondTrace D q) (secondTrace D q) = _
  rw [a,b]
  simp only [jumpCost,map_smul,LinearMap.smul_apply,smul_eq_mul,map_neg,
    LinearMap.neg_apply]
  ring

theorem jump_criterion (D : Submodule ℝ X) (A B : Energy X) (t : ℝ)
    {c : ℝ} (hc : 1 ≤ c) :
    Stable (combined A B) (partialEnergy D A B) (meanMap D t) c ↔
    ∀ p : paired D, jumpCost A B (jumpMap D p) t ≤ c * (partialEnergy D A B).form p p := by
  let P := joint D ∘ₗ meanMap D t
  have equiv := complementary_energy (partialEnergy D A B) P hc
    (by
      apply LinearMap.ext
      intro x
      change joint D (meanMap D t (joint D (meanMap D t x))) = joint D (meanMap D t x)
      rw [joint_mean D t (meanMap D t x)])
  constructor
  · intro st p
    rw [← jump_energy]
    exact equiv.mp (fun v => st v) p
  · intro cond
    have h : Stable (partialEnergy D A B) (partialEnergy D A B) (LinearMap.id - P) c := by
      intro v
      have h := cond v
      rw [← jump_energy] at h
      exact h
    exact fun v => equiv.mpr h v

end Complement

section JumpReduction

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- The first trace in the minimum-energy pair with jump d. -/
def splitTrace (A B : Energy X) (d : X) := solveEnergy (combined A B) (B.form d)

def parallelValue (A B : Energy X) (d : X) : ℝ :=
  let w := splitTrace A B d
  A.form w w + B.form (w-d) (w-d)

theorem split_test (A B : Energy X) (d z : X) :
    A.form (splitTrace A B d) z + B.form (splitTrace A B d) z = B.form d z :=
  solve_test (combined A B) (B.form d) z

theorem parallel_identity (A B : Energy X) (x y : X) :
    let d := x-y
    let w := splitTrace A B d
    A.form x x + B.form y y = parallelValue A B d + (combined A B).form (x-w) (x-w) := by
  let w := splitTrace A B (x-y)
  have e1 : A.form w x + B.form w x = B.form (x-y) x := split_test A B (x-y) x
  have e2 : A.form w w + B.form w w = B.form (x-y) w := split_test A B (x-y) w
  change A.form x x + B.form y y = A.form w w + B.form (w-(x-y)) (w-(x-y)) +
    (A.form (x-w) (x-w) + B.form (x-w) (x-w))
  simp only [map_sub, LinearMap.sub_apply, A.sym x w, B.sym x w, B.sym y w, B.sym x y] at *
  linarith only [e1,e2]

theorem parallel_min (A B : Energy X) (x y : X) :
    parallelValue A B (x-y) ≤ A.form x x + B.form y y := by
  rw [parallel_identity]
  exact le_add_of_nonneg_right (form_nonneg _ _)

theorem parallel_pos (A B : Energy X) {d : X} (hd : d ≠ 0) :
    0 < parallelValue A B d := by
  let w := splitTrace A B d
  by_cases h : w = 0
  · have hn : w-d ≠ 0 := by rw [h,zero_sub]; exact neg_ne_zero.mpr hd
    exact add_pos_of_nonneg_of_pos (form_nonneg A _) (B.pos _ hn)
  exact add_pos_of_pos_of_nonneg (A.pos _ h) (form_nonneg B _)

theorem parallel_le_cost (A B : Energy X) (d : X) (t : ℝ) :
    parallelValue A B d ≤ jumpCost A B d t := by
  have h := parallel_min A B ((1-t) • d) (-(t • d))
  rw [show (1-t) • d - -(t • d) = d by rw [sub_smul,one_smul]; abel] at h
  simp only [map_smul, LinearMap.smul_apply, map_neg, LinearMap.neg_apply, smul_eq_mul] at h
  unfold jumpCost
  linarith only [h]

theorem parallel_quarter (A B : Energy X) (d : X) :
    4 * parallelValue A B d ≤ A.form d d + B.form d d := by
  have h := parallel_le_cost A B d (1/2)
  unfold jumpCost at h
  linarith only [h]

def JumpBound (D : Submodule ℝ X) (A B : Energy X) (t c : ℝ) : Prop :=
  ∀ d ∈ D, jumpCost A B d t ≤ c * parallelValue A B d

theorem jump_floor {D : Submodule ℝ X} (hd : D ≠ ⊥) {A B : Energy X} {t c : ℝ}
    (h : JumpBound D A B t c) : 1 ≤ c := by
  obtain ⟨d,hm,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  have b := (parallel_le_cost A B d t).trans (h d hm)
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using b) (parallel_pos A B hn)

theorem reduce_jump (D : Submodule ℝ X) (A B : Energy X) (t : ℝ) {c : ℝ}
    (hc : 1 ≤ c) :
    Stable (combined A B) (partialEnergy D A B) (meanMap D t) c ↔ JumpBound D A B t c := by
  rw [jump_criterion D A B t hc]
  constructor
  · intro h d hd
    let w := splitTrace A B d
    have hj : w-(w-d) = d := sub_sub_cancel w d
    let p : paired D := pairOf w (w-d) (by rw [hj]; exact hd)
    have hp : jumpMap D p = d := hj
    have b := h p
    rw [hp] at b
    exact b
  · intro h p
    exact (h _ (jump_in D p)).trans (mul_le_mul_of_nonneg_left
      (parallel_min A B (firstTrace D p) (secondTrace D p)) (zero_le_one.trans hc))

theorem energy_iff_jumps (D : Submodule ℝ X) (hd : D ≠ ⊥) (A B : Energy X) (t c : ℝ) :
    Upper (combined A B) (bddc D A B t) c ↔ JumpBound D A B t c := by
  have aux (hc : 1 ≤ c) :
      Upper (combined A B) (bddc D A B t) c ↔ JumpBound D A B t c :=
    (stable_iff _ _ _ (zero_lt_one.trans_le hc)).symm.trans (reduce_jump D A B t hc)
  refine ⟨fun h => (aux ?_).mp h, fun h => (aux (jump_floor hd h)).mpr h⟩
  obtain ⟨d,_,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  have lo := action_lower (combined A B) (partialEnergy D A B) (meanMap D t)
    (joint D) (joint_mean D t) (fun z => joint_energy D A B z z) d
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact lo.trans (h d)) ((combined A B).pos d hn)

end JumpReduction

section Certificates

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t s c r L : ℝ}

def halfSlope (A B : Energy X) (d : X) (t : ℝ) :=
  t * (A.form d d + B.form d d) - A.form d d

omit [FiniteDimensional ℝ X] in
theorem jump_expansion (A B : Energy X) (d : X) (s t : ℝ) :
    jumpCost A B d s = jumpCost A B d t + 2 * (s-t) * halfSlope A B d t +
      (s-t)^2 * (A.form d d + B.form d d) := by
  unfold jumpCost halfSlope
  ring

theorem one_direction (h : JumpBound D A B s c) {d : X} (hm : d ∈ D) (hn : d ≠ 0)
    (ha : L * parallelValue A B d ≤ jumpCost A B d t)
    (hs : 0 ≤ (s-t) * halfSlope A B d t) : L + 4*(s-t)^2 ≤ c := by
  apply le_of_mul_le_mul_right _ (parallel_pos A B hn)
  refine le_trans ?_ (h d hm)
  rw [jump_expansion A B d s t]
  linarith only [ha, hs, mul_le_mul_of_nonneg_left (parallel_quarter A B d) (sq_nonneg (s-t))]

/-- Two lower tests. Repetition is allowed when the derivative vanishes. -/
def Bracket (D : Submodule ℝ X) (A B : Energy X) (t L : ℝ) : Prop :=
  (∃ d ∈ D, d ≠ 0 ∧ L * parallelValue A B d ≤ jumpCost A B d t ∧ halfSlope A B d t ≤ 0) ∧
  (∃ d ∈ D, d ≠ 0 ∧ L * parallelValue A B d ≤ jumpCost A B d t ∧ 0 ≤ halfSlope A B d t)

theorem two_jump_bound (w : Bracket D A B t L)
    (h : Upper (combined A B) (bddc D A B s) c) : L + 4*(s-t)^2 ≤ c := by
  obtain ⟨⟨d,hm,hn,ha,hb⟩,⟨e,em,en,ea,eb⟩⟩ := w
  have hd : D ≠ ⊥ := fun g => hn (by simpa [g] using hm)
  have hq := (energy_iff_jumps D hd A B s c).mp h
  rcases le_total s t with hs|hs
  · exact one_direction hq hm hn ha (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) hb)
  · exact one_direction hq em en ea (mul_nonneg (sub_nonneg.mpr hs) eb)

theorem radius_test (w : Bracket D A B t L)
    (h : Upper (combined A B) (bddc D A B s) c) (hr : c ≤ r) :
    |s-t| ≤ Real.sqrt (r-L)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs]
  linarith only [hr,two_jump_bound w h]

theorem interpolate_jumps (h : JumpBound D A B t c) (g : JumpBound D A B s r)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    JumpBound D A B ((1-a)*t+a*s) ((1-a)*c+a*r-4*a*(1-a)*(s-t)^2) := by
  intro d hd
  have h1 := mul_le_mul_of_nonneg_left (h d hd) (sub_nonneg.mpr hb)
  have h2 := mul_le_mul_of_nonneg_left (g d hd) ha
  have h3 := mul_le_mul_of_nonneg_left (parallel_quarter A B d)
    (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (sq_nonneg (s-t)))
  unfold jumpCost at *
  linarith only [h1,h2,h3]

end Certificates

section Optimum

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t s c r : ℝ}

def Best (D : Submodule ℝ X) (A B : Energy X) (t c : ℝ) : Prop :=
  t ∈ Set.Icc 0 1 ∧ JumpBound D A B t c ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ r, JumpBound D A B s r → c ≤ r

theorem exists_best (hd : D ≠ ⊥) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : JumpBound D A B t c) :
    ∃ x y, Best D A B x y := by
  let F := (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (1:ℝ) c) ∩
    {p : ℝ × ℝ | JumpBound D A B p.1 p.2}
  have hf : IsCompact F := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    unfold JumpBound
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun d => isClosed_iInter fun _ => ?_
    unfold jumpCost
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hm : (t,c) ∈ F := ⟨⟨ht,jump_floor hd h,le_rfl⟩,h⟩
  obtain ⟨p,hp,lo⟩ := hf.exists_isMinOn ⟨_,hm⟩ continuous_snd.continuousOn
  refine ⟨_,_,hp.1.1,hp.2,fun z hz b hb => ?_⟩
  rcases le_total b c with hbc|hbc
  · exact lo (show (z,b) ∈ F from ⟨⟨hz,jump_floor hd hb,hbc⟩,hb⟩)
  · exact (lo hm).trans hbc

theorem optimum_gap (opt : Best D A B t c) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : JumpBound D A B s r) : c + 4*(s-t)^2 ≤ r := by
  have hcr := opt.2.2 s hs r h
  by_contra! bad
  have hd : 0 < 4*(s-t)^2 := by linarith
  let a := (c+4*(s-t)^2-r)/(4*(s-t)^2)/2
  have ha : 0 < a := half_pos (div_pos (sub_pos.mpr bad) hd)
  have hb : a ≤ 1 := by
    have hh : (c+4*(s-t)^2-r)/(4*(s-t)^2) ≤ 1 := (div_le_one hd).mpr (by linarith)
    unfold a
    linarith only [hh]
  have hc : (1-a)*t+a*s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hb) opt.1.1) (mul_nonneg ha.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left opt.1.2 (sub_nonneg.mpr hb),
        mul_le_mul_of_nonneg_left hs.2 ha.le]⟩
  have hmin := opt.2.2 _ hc _ (interpolate_jumps opt.2.1 h ha.le hb)
  have he : a * (4*(s-t)^2) = (c+4*(s-t)^2-r)/2 := by
    unfold a
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hd.ne']
  have ha' : 0 < c+4*(s-t)^2-r-a*(4*(s-t)^2) := by rw [he]; linarith only [bad]
  linarith only [hmin, mul_pos ha ha']

theorem optimum_unique (opt : Best D A B t c) (other : Best D A B s r) :
    s = t ∧ r = c := by
  have h := optimum_gap opt other.1 other.2.1
  have he := le_antisymm (other.2.2 t opt.1 c opt.2.1) (opt.2.2 s other.1 r other.2.1)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h, he,sq_nonneg (s-t)])),he⟩

end Optimum

section Active

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t s c r : ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ X] in
theorem chart_energy (A : Energy X) (T : Z →ₗ[ℝ] X) :
    Continuous (fun z => A.form (T z) (T z)) := by
  let f : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ := A.form.comp T T
  let g : Z →L[ℝ] Z →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp f).toContinuousLinearMap
  exact g.continuous.clm_apply continuous_id

theorem chart_parallel (A B : Energy X) (T : Z →ₗ[ℝ] X) :
    Continuous (fun z => parallelValue A B (T z)) := by
  let w := (solveEnergy (combined A B)).comp (LinearMap.comp B.form T)
  exact (chart_energy A w).add (chart_energy B (w-T))

theorem parallel_smul (A B : Energy X) (d : X) (a : ℝ) :
    parallelValue A B (a • d) = a^2 * parallelValue A B d := by
  unfold parallelValue splitTrace
  simp only [map_smul, ← smul_sub, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ X] in
theorem cost_smul (A B : Energy X) (d : X) (t a : ℝ) :
    jumpCost A B (a • d) t = a^2 * jumpCost A B d t := by
  simp only [jumpCost, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ Z] in
/-- A normalized test that strictly violates the optimal ceiling at a different weight. -/
theorem violating_test (e : Z ≃ₗ[ℝ] D) (opt : Best D A B t c)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hne : s ≠ t) :
    ∃ z ∈ Metric.sphere (0:Z) 1, c * parallelValue A B (e z) < jumpCost A B (e z) s := by
  have h : ¬ JumpBound D A B s c := by
    intro bad
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith only [hsq,optimum_gap opt hs bad]
  unfold JumpBound at h
  push Not at h
  obtain ⟨d,hd,hv⟩ := h
  obtain ⟨z,hz⟩ := e.surjective ⟨d,hd⟩
  have eq : (e z : X) = d := congrArg Subtype.val hz
  have hp : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hd0 : d = 0 := by rw [← eq,he,map_zero]; rfl
    simp [hd0, parallelValue, splitTrace, jumpCost] at hv
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [map_smul,Submodule.coe_smul_of_tower,eq,parallel_smul,cost_smul,mul_left_comm]
    exact mul_lt_mul_of_pos_left hv (sq_pos_of_pos (inv_pos.mpr hp))

end Active

section Direction

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t c r : ℝ}

/-- Approach an optimal weight from the side of r. No simple eigenvalue is needed. -/
theorem active_toward (opt : Best D A B t c) (hr : r ∈ Set.Icc (0:ℝ) 1) (hne : r ≠ t) :
    ∃ d ∈ D, d ≠ 0 ∧ c * parallelValue A B d ≤ jumpCost A B d t ∧
      0 ≤ (r-t)*halfSlope A B d t := by
  let Z := Fin (finrank ℝ D) → ℝ
  let e : Z ≃ₗ[ℝ] D := (finBasis ℝ D).equivFun.symm
  let T : Z →ₗ[ℝ] X := D.subtype.comp e.toLinearMap
  let w := fun a : ℝ => (1-a)*t+a*r
  let F := ((Set.Icc (0:ℝ) 1) ×ˢ Metric.sphere (0:Z) 1) ∩
    ({p : ℝ × Z | c * parallelValue A B (T p.2) ≤ jumpCost A B (T p.2) (w p.1)} ∩
     {p : ℝ × Z | 0 ≤ (r-t)*halfSlope A B (T p.2) (w p.1)})
  have hf : IsCompact F := by
    have hA : Continuous (fun p : ℝ × Z => A.form (T p.2) (T p.2)) :=
      (chart_energy A T).comp continuous_snd
    have hB : Continuous (fun p : ℝ × Z => B.form (T p.2) (T p.2)) :=
      (chart_energy B T).comp continuous_snd
    have hw : Continuous (fun p : ℝ × Z => w p.1) := by unfold w; fun_prop
    refine (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_le (continuous_const.mul ((chart_parallel A B T).comp continuous_snd))
        ((((continuous_const.sub hw).pow 2).mul hA).add ((hw.pow 2).mul hB))
    · exact isClosed_le continuous_const (continuous_const.mul ((hw.mul (hA.add hB)).sub hA))
  have inc : Set.Ioc (0:ℝ) 1 ⊆ Prod.fst '' F := by
    intro a ha
    have hwa : w a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) opt.1.1) (mul_nonneg ha.1.le hr.1),
        by unfold w; linarith only [mul_le_mul_of_nonneg_left opt.1.2 (sub_nonneg.mpr ha.2),
          mul_le_mul_of_nonneg_left hr.2 ha.1.le]⟩
    have he : w a - t = a*(r-t) := by unfold w; ring
    have hg : w a ≠ t := sub_ne_zero.mp (he ▸ mul_ne_zero ha.1.ne' (sub_ne_zero.mpr hne))
    obtain ⟨z,hz,hv⟩ := violating_test e opt hwa hg
    refine ⟨(a,z),⟨⟨⟨ha.1.le,ha.2⟩,hz⟩,hv.le,?_⟩,rfl⟩
    have hq := opt.2.1 (e z) (e z).property
    have h1 := jump_expansion A B (e z) t (w a)
    have hp := mul_nonneg (sq_nonneg (t-w a)) (add_nonneg
      (form_nonneg A (e z)) (form_nonneg B (e z)))
    change 0 ≤ (r-t)*halfSlope A B (e z) (w a)
    apply nonneg_of_mul_nonneg_right _ ha.1
    rw [← mul_assoc,← he]
    linarith only [h1,hv,hq,hp]
  have hz0 := closure_minimal inc (hf.image continuous_fst).isClosed
  rw [closure_Ioc zero_ne_one] at hz0
  obtain ⟨⟨a,z⟩, ⟨⟨_,hz⟩,hq,hg⟩, he⟩ := hz0 (Set.left_mem_Icc.mpr zero_le_one)
  change a = 0 at he
  subst a
  have hw0 : w 0 = t := by simp [w]
  refine ⟨T z,(e z).property,?_,?_,?_⟩
  · intro he
    have hei : e z = 0 := Subtype.ext he
    have hez := e.map_eq_zero_iff.mp hei
    simp [hez] at hz
  · change c * parallelValue A B (T z) ≤ jumpCost A B (T z) (w 0) at hq
    rwa [hw0] at hq
  · change 0 ≤ (r-t)*halfSlope A B (T z) (w 0) at hg
    rwa [hw0] at hg

theorem optimum_interior (opt : Best D A B t c) : 0 < t ∧ t < 1 := by
  constructor
  · refine lt_of_le_of_ne opt.1.1 ?_
    intro eq
    subst t
    obtain ⟨d,_,hn,_,he⟩ := active_toward opt ⟨zero_le_one,le_rfl⟩ one_ne_zero
    unfold halfSlope at he
    linarith only [he,A.pos d hn]
  · refine lt_of_le_of_ne opt.1.2 ?_
    intro eq
    subst t
    obtain ⟨d,_,hn,_,he⟩ := active_toward opt ⟨le_rfl,zero_le_one⟩ zero_ne_one
    unfold halfSlope at he
    linarith only [he,B.pos d hn]

theorem optimum_bracket (opt : Best D A B t c) : Bracket D A B t c := by
  obtain ⟨hl,hr⟩ := optimum_interior opt
  obtain ⟨x,hx,nx,ax,sx⟩ := active_toward opt ⟨le_rfl,zero_le_one⟩ hl.ne
  obtain ⟨y,hy,ny,ay,sy⟩ := active_toward opt ⟨zero_le_one,le_rfl⟩ hr.ne'
  refine ⟨⟨x,hx,nx,ax,?_⟩,⟨y,hy,ny,ay,?_⟩⟩
  · exact nonpos_of_mul_nonneg_right sx (sub_neg.mpr hl)
  · exact nonneg_of_mul_nonneg_right sy (sub_pos.mpr hr)

end Direction

section Combine

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t c : ℝ} {x y : X}

theorem parallel_parallelogram (A B : Energy X) (x y : X) :
    parallelValue A B (x+y) + parallelValue A B (x-y) =
      2*(parallelValue A B x + parallelValue A B y) := by
  simp only [parallelValue, splitTrace, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

omit [FiniteDimensional ℝ X] in
theorem cost_parallelogram (A B : Energy X) (x y : X) (t : ℝ) :
    jumpCost A B (x+y) t + jumpCost A B (x-y) t =
      2*(jumpCost A B x t + jumpCost A B y t) := by
  simp only [jumpCost, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

theorem active_sum (h : JumpBound D A B t c) (hx : x ∈ D) (hy : y ∈ D)
    (ax : c * parallelValue A B x ≤ jumpCost A B x t)
    (ay : c * parallelValue A B y ≤ jumpCost A B y t) (a b : ℝ) :
    c * parallelValue A B (a • x + b • y) ≤ jumpCost A B (a • x + b • y) t := by
  have h1 := h _ (D.sub_mem (D.smul_mem a hx) (D.smul_mem b hy))
  have h2 := congrArg (c * ·) (parallel_parallelogram A B (a • x) (b • y))
  have h3 := cost_parallelogram A B (a • x) (b • y) t
  rw [parallel_smul, parallel_smul] at h2
  rw [cost_smul, cost_smul] at h3
  linarith only [h1,h2,h3, mul_le_mul_of_nonneg_left ax (sq_nonneg a),
    mul_le_mul_of_nonneg_left ay (sq_nonneg b)]

omit [FiniteDimensional ℝ X] in
theorem slope_smul (A B : Energy X) (x : X) (t a : ℝ) :
    halfSlope A B (a • x) t = a^2 * halfSlope A B x t := by
  simp only [halfSlope, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ X] in
theorem zero_slope_between (hx : halfSlope A B x t < 0) (hy : 0 < halfSlope A B y t) :
    ∃ a : ℝ, (1-a) • x + a • y ≠ 0 ∧ halfSlope A B ((1-a) • x + a • y) t = 0 := by
  let f := fun a : ℝ => halfSlope A B ((1-a) • x + a • y) t
  have hf : Continuous f := by
    simp only [f,halfSlope,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    fun_prop
  have h0 : f 0 ≤ 0 := by simpa [f] using hx.le
  have h1 : 0 ≤ f 1 := by simpa [f] using hy.le
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0,h1⟩)
  refine ⟨a,?_,ha⟩
  intro he
  have heq : (1-a) • x = (-a) • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left he
  have h := congrArg (fun z => halfSlope A B z t) heq
  change halfSlope A B ((1-a) • x) t = halfSlope A B ((-a) • y) t at h
  rw [slope_smul,slope_smul,neg_sq] at h
  by_cases hz : a = 0
  · simp [hz] at h
    exact hx.ne h
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-a)) hx.le).not_gt
    (h.symm ▸ mul_pos (sq_pos_of_ne_zero hz) hy)

/-- One real direction is simultaneously worst at t and minimized by t. -/
def Saddle (D : Submodule ℝ X) (A B : Energy X) (t c : ℝ) : Prop :=
  ∃ d ∈ D, d ≠ 0 ∧ jumpCost A B d t = c * parallelValue A B d ∧ halfSlope A B d t = 0

theorem single_jump (h : JumpBound D A B t c) (b : Bracket D A B t c) :
    Saddle D A B t c := by
  obtain ⟨⟨x,hx,nx,ax,sx⟩,⟨y,hy,ny,ay,sy⟩⟩ := b
  rcases sx.eq_or_lt with ex|lx
  · exact ⟨x,hx,nx,le_antisymm (h x hx) ax,ex⟩
  rcases sy.eq_or_lt with ey|ly
  · exact ⟨y,hy,ny,le_antisymm (h y hy) ay,ey.symm⟩
  obtain ⟨a,hn,he⟩ := zero_slope_between lx ly
  exact ⟨_, D.add_mem (D.smul_mem (1-a) hx) (D.smul_mem a hy), hn,
    le_antisymm (h _ (D.add_mem (D.smul_mem (1-a) hx) (D.smul_mem a hy)))
      (active_sum h hx hy ax ay _ _), he⟩

end Combine

section Quotients

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t c s r : ℝ}

/-- A directional minimum, with the convention for division by zero unused. -/
def directional (A B : Energy X) (d : X) :=
  A.form d d * B.form d d / ((A.form d d+B.form d d) * parallelValue A B d)

omit [FiniteDimensional ℝ X] in
theorem direction_square (A B : Energy X) (d : X) (t : ℝ) :
    (A.form d d+B.form d d) * jumpCost A B d t =
    A.form d d * B.form d d + halfSlope A B d t ^ 2 := by
  unfold jumpCost halfSlope
  ring

theorem direction_lower (h : JumpBound D A B t c) {d : X} (hm : d ∈ D) (hn : d ≠ 0) :
    directional A B d ≤ c := by
  have hp := add_pos (A.pos d hn) (B.pos d hn)
  apply (div_le_iff₀ (mul_pos hp (parallel_pos A B hn))).mpr
  have he := mul_le_mul_of_nonneg_left (h d hm) hp.le
  rw [direction_square] at he
  linarith only [he,sq_nonneg (halfSlope A B d t)]

theorem exact_direction (opt : Best D A B t c) :
    ∃ d ∈ D, d ≠ 0 ∧ t = A.form d d / (A.form d d+B.form d d) ∧
      directional A B d = c ∧ jumpCost A B d t = c * parallelValue A B d := by
  obtain ⟨d,hm,hn,ha,hs⟩ := single_jump opt.2.1 (optimum_bracket opt)
  have hp := add_pos (A.pos d hn) (B.pos d hn)
  refine ⟨d,hm,hn,(eq_div_iff hp.ne').mpr (sub_eq_zero.mp hs),?_,ha⟩
  apply (div_eq_iff (mul_pos hp (parallel_pos A B hn)).ne').mpr
  have he := direction_square A B d t
  rw [ha,hs] at he
  linarith only [he]

theorem maximin_identity (opt : Best D A B t c) :
    IsGreatest (directional A B '' {d | d ∈ D ∧ d ≠ 0}) c := by
  obtain ⟨d,hm,hn,_,he,_⟩ := exact_direction opt
  refine ⟨⟨d,⟨hm,hn⟩,he⟩,?_⟩
  rintro _ ⟨x,⟨hx,nx⟩,rfl⟩
  exact direction_lower opt.2.1 hx nx

omit [FiniteDimensional ℝ X] in
theorem stationarity (A B : Energy X) (d : X) {t : ℝ} (hs : halfSlope A B d t = 0) :
    jumpCost A B d t = t*(1-t)*(A.form d d+B.form d d) := by
  unfold halfSlope at hs
  unfold jumpCost
  linarith only [congrArg ((1-2*t) * ·) hs]

theorem relative_gap (opt : Best D A B t c) (h : JumpBound D A B s r) :
    c * (1 + (s-t)^2/(t*(1-t))) ≤ r := by
  obtain ⟨d,hm,hn,ha,hs⟩ := single_jump opt.2.1 (optimum_bracket opt)
  obtain ⟨hp,hq⟩ := optimum_interior opt
  have hden := mul_pos hp (sub_pos.mpr hq)
  have g := h d hm
  rw [jump_expansion A B d s t,hs,ha] at g
  have he := stationarity A B d hs
  rw [ha] at he
  rw [mul_add,mul_one,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ hden]
  apply le_of_mul_le_mul_right _ (parallel_pos A B hn)
  linarith only [mul_le_mul_of_nonneg_left g hden.le,congrArg ((s-t)^2 * ·) he]

end Quotients

section Extremes

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t c : ℝ}

omit [FiniteDimensional ℝ X] in
theorem swap_attained {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X) (J : X →ₗ[ℝ] Y)
    (inv : Function.LeftInverse L J) (iso : ∀ z, H.form (J z) (J z) = S.form z z)
    (hc : 1 < c) (st : Stable S H L c) (v : Y) (hv : 0 < H.form v v)
    (eq : H.form (v-J (L v)) (v-J (L v)) = c * H.form v v) :
    End.HasEigenvalue (action S H L) c := by
  let p := J (L v)
  let q := v-p
  have decomp : p + q = v := by unfold q; abel
  have fixed : L p = L v := inv _
  have killed : L q = 0 := by rw [show q = v-p from rfl,map_sub,fixed,sub_self]
  have nz : L v ≠ 0 := by
    intro hz
    rw [hz,map_zero,sub_zero] at eq
    exact (lt_mul_of_one_lt_left hv hc).ne eq
  change H.form q q = c * H.form v v at eq
  have hq : 0 < H.form q q := by rw [eq]; exact mul_pos (zero_lt_one.trans hc) hv
  let w := H.form q q • p + H.form p p • q
  have hw : L w = H.form q q • L v := by
    unfold w
    rw [map_add,map_smul,map_smul,fixed,killed,smul_zero,add_zero]
  apply sharp_mode S H L (zero_lt_one.trans hc) st (v := w) (by
    rw [hw]; exact smul_ne_zero hq.ne' nz)
  rw [hw,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ← iso (L v),show H.form w w = _ from swap_energy H p q,decomp]
  change H.form q q * (H.form q q * H.form p p) =
    c * (H.form p p * H.form q q * H.form v v)
  rw [eq]
  ring

theorem jump_mode (hp : D ≠ ⊤) (h : JumpBound D A B t c)
    {d : X} (hm : d ∈ D) (hn : d ≠ 0) (eq : jumpCost A B d t = c * parallelValue A B d) :
    End.HasEigenvalue (bddc D A B t) c := by
  have hc := jump_floor (show D ≠ ⊥ from fun g => hn (by simpa [g] using hm)) h
  rcases hc.eq_or_lt with he|hl
  · rw [← he]; exact bddc_unit D hp A B t
  let w := splitTrace A B d
  have hj : w-(w-d) = d := sub_sub_cancel w d
  let v : paired D := pairOf w (w-d) (by rw [hj]; exact hm)
  have hd : jumpMap D v = d := hj
  apply swap_attained (combined A B) (partialEnergy D A B) (meanMap D t) (joint D)
    (joint_mean D t) (fun z => joint_energy D A B z z) hl
    ((reduce_jump D A B t hl.le).mpr h) v (parallel_pos A B hn)
  rw [jump_energy,hd]
  exact eq

def TopMode (D : Submodule ℝ X) (A B : Energy X) (t c : ℝ) : Prop :=
  IsGreatest {μ | End.HasEigenvalue (bddc D A B t) μ} c

theorem extreme_modes (hp : D ≠ ⊤) (h : JumpBound D A B t c)
    {d : X} (hm : d ∈ D) (hn : d ≠ 0) (eq : jumpCost A B d t = c * parallelValue A B d) :
    IsLeast {μ | End.HasEigenvalue (bddc D A B t) μ} 1 ∧ TopMode D A B t c := by
  have hc := jump_floor (show D ≠ ⊥ from fun g => hn (by simpa [g] using hm)) h
  have hb {μ : ℝ} (he : End.HasEigenvalue (bddc D A B t) μ) :=
    mode_bounds (combined A B) (partialEnergy D A B) (meanMap D t) (joint D)
      (joint_mean D t) (fun z => joint_energy D A B z z) (zero_lt_one.trans_le hc)
      ((reduce_jump D A B t hc).mpr h) he
  exact ⟨⟨bddc_unit D hp A B t,fun _ he => (hb he).1⟩,
    jump_mode hp h hm hn eq,fun _ he => (hb he).2⟩

end Extremes

section Peak

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t c : ℝ}

theorem peak_jump (hd : D ≠ ⊥) (A B : Energy X) (t : ℝ) :
    ∃ c, JumpBound D A B t c ∧
      ∃ d ∈ D, d ≠ 0 ∧ jumpCost A B d t = c * parallelValue A B d := by
  let Z := Fin (finrank ℝ D) → ℝ
  let e : Z ≃ₗ[ℝ] D := (finBasis ℝ D).equivFun.symm
  let T : Z →ₗ[ℝ] X := D.subtype.comp e.toLinearMap
  let K := Metric.sphere (0:Z) 1
  let f := fun z => jumpCost A B (T z) t / parallelValue A B (T z)
  have nz : ∀ z ∈ K, T z ≠ 0 := by
    intro z hz he
    have hez := e.map_eq_zero_iff.mp (show e z = 0 from Subtype.ext he)
    simp [hez,K] at hz
  have hf : ContinuousOn f K := by
    have num : Continuous (fun z => jumpCost A B (T z) t) :=
      (continuous_const.mul (chart_energy A T)).add (continuous_const.mul (chart_energy B T))
    exact num.continuousOn.div (chart_parallel A B T).continuousOn
      (fun z hz => (parallel_pos A B (nz z hz)).ne')
  have normed (d : X) (hm : d ∈ D) (hn : d ≠ 0) :
      ∃ z ∈ K, ∃ a : ℝ, a ≠ 0 ∧ T z = a • d := by
    obtain ⟨z,hz⟩ := e.surjective ⟨d,hm⟩
    have he : T z = d := congrArg Subtype.val hz
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr (by intro hez; apply hn; rw [← he,hez,map_zero])
    refine ⟨‖z‖⁻¹ • z,?_,‖z‖⁻¹, (inv_pos.mpr hp).ne',by rw [map_smul, he]⟩
    unfold K
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  obtain ⟨z,hz,_⟩ := normed x hx nx
  obtain ⟨y,hy,hmax⟩ := (isCompact_sphere (0:Z) 1).exists_isMaxOn ⟨z,hz⟩ hf
  refine ⟨f y,?_,T y,(e y).property,nz y hy,(div_eq_iff (parallel_pos A B (nz y hy)).ne').mp rfl⟩
  intro d hm
  by_cases hn : d = 0
  · simp [hn,jumpCost,parallelValue,splitTrace]
  obtain ⟨u,hu,a,ha,he⟩ := normed d hm hn
  have g := (div_le_iff₀ (parallel_pos A B (nz u hu))).mp (hmax hu)
  rw [he,cost_smul,parallel_smul,mul_left_comm (f y)] at g
  exact le_of_mul_le_mul_left g (sq_pos_of_ne_zero ha)

theorem peak_spectrum (hd : D ≠ ⊥) (hp : D ≠ ⊤) (A B : Energy X) (t : ℝ) :
    ∃ c, TopMode D A B t c ∧ JumpBound D A B t c := by
  obtain ⟨c,h,d,hm,hn,he⟩ := peak_jump hd A B t
  exact ⟨c,(extreme_modes hp h hm hn he).2,h⟩

theorem spectrum_iff_jumps (hd : D ≠ ⊥) (hp : D ≠ ⊤) :
    (∀ μ, End.HasEigenvalue (bddc D A B t) μ → μ ≤ c) ↔ JumpBound D A B t c := by
  constructor
  · intro h
    obtain ⟨r,hr,hb⟩ := peak_spectrum hd hp A B t
    intro d hm
    exact (hb d hm).trans (mul_le_mul_of_nonneg_right (h r hr.1)
      (add_nonneg (form_nonneg A _) (form_nonneg B _)))
  · intro h μ he
    have hc := jump_floor hd h
    exact (mode_bounds (combined A B) (partialEnergy D A B) (meanMap D t) (joint D)
      (joint_mean D t) (fun z => joint_energy D A B z z) (zero_lt_one.trans_le hc)
      ((reduce_jump D A B t hc).mpr h) he).2

end Peak

section ScalarChoice

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {D : Submodule ℝ X} {A B : Energy X} {t c s r : ℝ}

/-- The smallest achievable top eigenvalue, with an attaining jump and a relative gap. -/
def OptimalSpectrum (D : Submodule ℝ X) (A B : Energy X) (t c : ℝ) : Prop :=
  t ∈ Set.Ioo 0 1 ∧
  IsLeast {μ | End.HasEigenvalue (bddc D A B t) μ} 1 ∧ TopMode D A B t c ∧
  IsGreatest (directional A B '' {d | d ∈ D ∧ d ≠ 0}) c ∧
  (∃ d ∈ D, d ≠ 0 ∧ t = A.form d d / (A.form d d + B.form d d) ∧ directional A B d = c) ∧
  ∀ s : ℝ, ∃ r, TopMode D A B s r ∧ c * (1 + (s-t)^2/(t*(1-t))) ≤ r

theorem spectral_saddle (hd : D ≠ ⊥) (hp : D ≠ ⊤) (A B : Energy X) :
    ∃ t c, OptimalSpectrum D A B t c := by
  obtain ⟨_,h,_⟩ := peak_jump hd A B 0
  obtain ⟨t,c,opt⟩ := exists_best hd ⟨le_rfl,zero_le_one⟩ h
  obtain ⟨d,hm,hn,he,hq,ha⟩ := exact_direction opt
  obtain ⟨low,high⟩ := extreme_modes hp opt.2.1 hm hn ha
  refine ⟨t,c,optimum_interior opt,low,high,maximin_identity opt,⟨d,hm,hn,he,hq⟩,?_⟩
  intro s
  obtain ⟨r,top,hb⟩ := peak_spectrum hd hp A B s
  exact ⟨r,top,relative_gap opt hb⟩

theorem strict_spectral_loss (o : OptimalSpectrum D A B t c) (hs : s ≠ t)
    (h : TopMode D A B s r) : c < r := by
  obtain ⟨b,top,hb⟩ := o.2.2.2.2.2 s
  have hr := top.unique h
  have hp : 0 < c := zero_lt_one.trans_le (o.2.1.2 o.2.2.1.1)
  have hg := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs)) (mul_pos o.1.1 (sub_pos.mpr o.1.2))
  rw [← hr]
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right hp (lt_add_of_pos_right _ hg)) hb

/-- A trial upper bound and one test jump confine the unknown optimum. -/
theorem inverse_test (hd : D ≠ ⊥) (hp : D ≠ ⊤) (o : OptimalSpectrum D A B t c)
    (h : JumpBound D A B s r) {d : X} (hm : d ∈ D) (hn : d ≠ 0) :
    directional A B d * (s-t)^2 ≤ (r-directional A B d)*t*(1-t) := by
  obtain ⟨b,top,hb⟩ := o.2.2.2.2.2 s
  have lo := o.2.2.2.1.2 (show directional A B d ∈ directional A B '' {x | x ∈ D ∧ x ≠ 0}
    from ⟨d,⟨hm,hn⟩,rfl⟩)
  have ub := (spectrum_iff_jumps hd hp).mpr h _ top.1
  have hpos := mul_pos o.1.1 (sub_pos.mpr o.1.2)
  have hle := (mul_le_mul_of_nonneg_right lo (add_nonneg zero_le_one
    (div_nonneg (sq_nonneg (s-t)) hpos.le))).trans (hb.trans ub)
  rw [mul_add,mul_one,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ hpos] at hle
  rwa [mul_assoc (r-directional A B d)]

theorem optimal_grid {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a b : Material n) :
    ∃ t c, OptimalSpectrum (interiorEdge n) (traceEnergy a) (traceEnergy b) t c :=
  spectral_saddle (active_edge hn) (proper_edge n) _ _

end ScalarChoice

section Network

/-- A grounded three-coordinate network. The last coordinate is primal. -/
abbrev Node := ℝ × ℝ × ℝ

structure Wire where
  weight : ℝ
  lo : 0 ≤ weight
  hi : weight ≤ 4

def disconnected : Wire := ⟨0,le_rfl,by norm_num⟩
def connected : Wire := ⟨4,by norm_num,le_rfl⟩

def freePair : Submodule ℝ Node := LinearMap.ker
  ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem in_free (x y : ℝ) : (x,y,0) ∈ freePair := rfl

theorem free_active : freePair ≠ ⊥ := by
  intro e
  have h := in_free 1 0
  simp [e] at h

theorem free_proper : freePair ≠ ⊤ := by
  intro e
  have h : ((0,0,1) : Node) ∈ freePair := by rw [e]; trivial
  exact one_ne_zero (show (1:ℝ) = 0 from h)

def network (w : Wire) : Energy Node where
  form := LinearMap.mk₂ ℝ (fun a b =>
    4*a.1*b.1 + 4*a.2.1*b.2.1 + 5*a.2.2*b.2.2 - w.weight*(a.1*b.2.2+a.2.2*b.1))
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,y,z⟩ hn
    simp only [LinearMap.mk₂_apply]
    by_contra! h
    have h1 := mul_nonneg w.lo (sq_nonneg (x-z))
    have h2 := mul_nonneg (sub_nonneg.mpr w.hi) (sq_nonneg x)
    have h3 := mul_nonneg (sub_nonneg.mpr w.hi) (sq_nonneg z)
    have hz : z = 0 := sq_eq_zero_iff.mp
      (by linarith only [h,h1,h2,h3,sq_nonneg y,sq_nonneg z])
    subst z
    have hx : x = 0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x,sq_nonneg y])
    have hy : y = 0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x,sq_nonneg y])
    exact hn (by rw [hx,hy]; rfl)

def ground : Energy Node where
  form := LinearMap.mk₂ ℝ (fun a b => 4*a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,y,z⟩ hn
    simp only [LinearMap.mk₂_apply]
    by_contra! h
    have hx : x = 0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x,sq_nonneg y,sq_nonneg z])
    have hy : y = 0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x,sq_nonneg y,sq_nonneg z])
    have hz : z = 0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x,sq_nonneg y,sq_nonneg z])
    exact hn (by rw [hx,hy,hz]; rfl)

def restriction (A : Energy Node) := A.form.comp freePair.subtype freePair.subtype

theorem hidden_wire (w v : Wire) : restriction (network w) = restriction (network v) := by
  apply LinearMap.ext
  rintro ⟨⟨x,y,z⟩,hz⟩
  apply LinearMap.ext
  rintro ⟨⟨a,b,c⟩,hc⟩
  change z = 0 at hz
  change c = 0 at hc
  subst z
  subst c
  change 4*x*a + 4*y*b + 5*0*0 - w.weight*(x*0+0*a) =
    4*x*a + 4*y*b + 5*0*0 - v.weight*(x*0+0*a)
  ring

theorem wire_den (w : Wire) : 0 < 48 - w.weight^2 := by
  nlinarith [w.lo,w.hi]

theorem wire_split (w : Wire) (x y : ℝ) :
    splitTrace (network w) ground (x,y,0) =
      (24*x/(48-w.weight^2),y/5,4*w.weight*x/(48-w.weight^2)) := by
  apply form_unique (combined (network w) ground)
  rintro ⟨a,b,c⟩
  refine (split_test _ _ _ _).trans ?_
  simp only [ground,combined,network,LinearMap.mk₂_apply,LinearMap.add_apply]
  have hn := (wire_den w).ne'
  field_simp
  ring

def parallelEntry (w : Wire) := 4*(24-w.weight^2)/(48-w.weight^2)

theorem wire_parallel (w : Wire) (x y : ℝ) :
    parallelValue (network w) ground (x,y,0) = parallelEntry w*x^2 + 4/5*y^2 := by
  unfold parallelValue
  rw [wire_split]
  simp only [network, ground, LinearMap.mk₂_apply, Prod.fst_sub, Prod.snd_sub, parallelEntry]
  have hn := (wire_den w).ne'
  field_simp
  ring

theorem entry_bounds (w : Wire) : 1 ≤ parallelEntry w ∧ parallelEntry w ≤ 2 := by
  unfold parallelEntry
  rw [le_div_iff₀ (wire_den w),div_le_iff₀ (wire_den w)]
  constructor <;> nlinarith [w.lo,w.hi]

end Network

section NetworkCosts

def channelOne (t : ℝ) := 2 * (t^2+(1-t)^2)
def channelTwo (t : ℝ) := 5/4 * t^2 + 5 * (1-t)^2
def WireBound (w : Wire) (t c : ℝ) := JumpBound freePair (network w) ground t c

theorem wire_criterion (w : Wire) (t c : ℝ) :
    WireBound w t c ↔ 2 * channelOne t ≤ c * parallelEntry w ∧ channelTwo t ≤ c := by
  have eq (x y : ℝ) : jumpCost (network w) ground (x,y,0) t =
      2 * channelOne t * x^2 + 4/5 * channelTwo t * y^2 := by
    simp only [jumpCost,network,ground,LinearMap.mk₂_apply,channelOne,channelTwo]
    ring
  constructor
  · intro h
    have h1 := h _ (in_free 1 0)
    have h2 := h _ (in_free 0 1)
    rw [eq,wire_parallel] at h1 h2
    constructor <;> linarith only [h1,h2]
  · rintro ⟨h1,h2⟩ ⟨x,y,z⟩ hz
    change z = 0 at hz
    subst z
    rw [eq,wire_parallel]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg y)]

theorem channel_floor (s : ℝ) : 1 ≤ channelOne s := by
  unfold channelOne
  linarith only [sq_nonneg (2*s-1)]

theorem wire_floor {w : Wire} {t c : ℝ} (h : WireBound w t c) :
    10/9 ≤ c ∧ 2 ≤ c * parallelEntry w := by
  have hc := jump_floor free_active h
  obtain ⟨h1,h2⟩ := (wire_criterion w t c).mp h
  refine ⟨?_,by linarith only [channel_floor t,h1]⟩
  have hu := mul_le_mul_of_nonneg_left (entry_bounds w).2 (zero_le_one.trans hc)
  unfold channelOne at h1
  unfold channelTwo at h2
  linarith only [h1,h2,hu,sq_nonneg (3*t-2)]

theorem disconnected_best : Best freePair (network disconnected) ground (2/3) (10/9) := by
  refine ⟨⟨by norm_num,by norm_num⟩, (wire_criterion _ _ _).mpr ?_,fun _ _ _ h => (wire_floor h).1⟩
  norm_num [channelOne,channelTwo,parallelEntry,disconnected]

theorem connected_best : Best freePair (network connected) ground (1/2) 2 := by
  refine ⟨⟨by norm_num,by norm_num⟩,(wire_criterion _ _ _).mpr ?_,?_⟩
  · norm_num [channelOne,channelTwo,parallelEntry,connected]
  · intro s _ b h
    have he : parallelEntry connected = 1 := by norm_num [parallelEntry,connected]
    simpa only [he,mul_one] using (wire_floor h).2

theorem no_restricted_rule :
    ¬ ∃ f : LinearMap.BilinForm ℝ freePair → LinearMap.BilinForm ℝ freePair → ℝ,
      ∀ w : Wire, ∃ c, Best freePair (network w) ground
        (f (restriction (network w)) (restriction ground)) c := by
  rintro ⟨f,h⟩
  obtain ⟨_,h1⟩ := h disconnected
  obtain ⟨_,h2⟩ := h connected
  rw [hidden_wire connected disconnected] at h2
  linarith only [(optimum_unique disconnected_best h1).1,(optimum_unique connected_best h2).1]

/-- One scalar, chosen without the wire conductance, competes with every informed weight. -/
def Competitive (s k : ℝ) : Prop :=
  ∀ (w : Wire) (t c : ℝ), WireBound w t c → WireBound w s (k*c)

def penalty (s : ℝ) := max (channelOne s) (9/10*channelTwo s)

theorem competitive_iff (s k : ℝ) : Competitive s k ↔ penalty s ≤ k := by
  unfold penalty
  rw [max_le_iff]
  constructor
  · intro h
    have h1 := ((wire_criterion _ _ _).mp (h connected _ _ connected_best.2.1)).1
    have h2 := ((wire_criterion _ _ _).mp (h disconnected _ _ disconnected_best.2.1)).2
    rw [show parallelEntry connected = 1 by norm_num [parallelEntry,connected]] at h1
    constructor <;> linarith only [h1,h2]
  · rintro ⟨hu,hv⟩ w t c h
    have hk := zero_le_one.trans ((channel_floor s).trans hu)
    obtain ⟨h1,h2⟩ := wire_floor h
    rw [wire_criterion]
    constructor
    · linarith only [hu,mul_le_mul_of_nonneg_left h2 hk]
    · linarith only [hv,mul_le_mul_of_nonneg_left h1 hk]

end NetworkCosts

section CompetitiveOptimum

def compromise : ℝ := 1 / (1 + Real.sqrt (7/20))

theorem compromise_interval : 1/2 < compromise ∧ compromise < 2/3 := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/20)
  have hp := Real.sqrt_nonneg (7/20)
  have hd : 0 < 1 + Real.sqrt (7/20) := by linarith
  unfold compromise
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> nlinarith

theorem compromise_match : channelOne compromise = 9/10*channelTwo compromise := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/20)
  have hd : 0 < 1 + Real.sqrt (7/20) := by linarith [Real.sqrt_nonneg (7/20)]
  unfold channelOne channelTwo compromise
  field_simp
  linarith only [he]

theorem unavoidable : 1 < channelOne compromise := by
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr compromise_interval.1.ne')
  unfold channelOne
  linarith only [hs]

theorem penalty_minimum (s : ℝ) (hs : s ≠ compromise) : channelOne compromise < penalty s := by
  obtain ⟨hl,hr⟩ := compromise_interval
  rcases hs.lt_or_gt with h|h
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    rw [compromise_match]
    unfold channelTwo
    have h1 : 0 < 8-5*(s+compromise) := by linarith
    linarith only [mul_pos (sub_pos.mpr h) h1]
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    unfold channelOne
    have h2 : 0 < s+compromise-1 := by linarith
    linarith only [mul_pos (sub_pos.mpr h) h2]

theorem sharp_penalty (s : ℝ) : Competitive s (channelOne compromise) ↔ s = compromise := by
  rw [competitive_iff]
  constructor
  · intro h
    exact Classical.byContradiction fun hs => (penalty_minimum s hs).not_ge h
  · rintro rfl
    exact max_le le_rfl compromise_match.ge

theorem restriction_price (s k : ℝ) :
    (∀ (w : Wire) (t c : ℝ), TopMode freePair (network w) ground t c →
      ∀ μ, End.HasEigenvalue (bddc freePair (network w) ground s) μ → μ ≤ k*c) ↔
    penalty s ≤ k := by
  rw [← competitive_iff]
  constructor
  · intro h w t c hb
    obtain ⟨r,top,hr⟩ := peak_spectrum free_active free_proper (network w) ground t
    have hc := (spectrum_iff_jumps free_active free_proper).mpr hb _ top.1
    have hb' := (spectrum_iff_jumps free_active free_proper).mp (h w t r top)
    have hk : 0 ≤ k := nonneg_of_mul_nonneg_left (zero_le_one.trans (jump_floor free_active hb'))
      (zero_lt_one.trans_le (jump_floor free_active hr))
    apply (spectrum_iff_jumps free_active free_proper).mp
    exact fun μ he => (h w t r top μ he).trans (mul_le_mul_of_nonneg_left hc hk)
  · intro h w t c top
    exact (spectrum_iff_jumps free_active free_proper).mpr (h w t c
      ((spectrum_iff_jumps free_active free_proper).mp (fun _ he => top.2 he)))

end CompetitiveOptimum

section Branches

abbrev Branch := ℝ × ℝ

structure ContrastRatio where
  p : ℝ
  one : 1 ≤ p

theorem ratio_pos (a : ContrastRatio) : 0 < a.p := zero_lt_one.trans_le a.one

def shunt (a : ContrastRatio) := 1/(2*(a.p+1))

theorem shunt_pos (a : ContrastRatio) : 0 < shunt a :=
  one_div_pos.mpr (mul_pos (by norm_num) (add_pos (ratio_pos a) zero_lt_one))

/-- Conductance p goes either to ground or to the primal vertex. -/
def stiff (a : ContrastRatio) (i : Bool) : Energy Branch where
  form := LinearMap.mk₂ ℝ (fun x y =>
    a.p*x.1*y.1 + (a.p+shunt a)*x.2*y.2 -
      (if i then a.p else 0)*(x.1*y.2+x.2*y.1))
    (by intros; cases i <;> simp <;> ring) (by intros; cases i <;> simp <;> ring)
    (by intros; cases i <;> simp <;> ring) (by intros; cases i <;> simp <;> ring)
  sym := by intros; cases i <;> simp <;> ring
  pos := by
    rintro ⟨x,z⟩ hn
    simp only [LinearMap.mk₂_apply]
    have h := ratio_pos a
    by_cases hz : z = 0
    · subst z
      have hx : x ≠ 0 := fun he => hn (by rw [he]; rfl)
      linarith only [mul_pos h (sq_pos_of_ne_zero hx)]
    have hp := mul_pos (shunt_pos a) (sq_pos_of_ne_zero hz)
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith only [hp,mul_nonneg h.le (sq_nonneg x),mul_nonneg h.le (sq_nonneg z)]
    · linarith only [hp,mul_nonneg h.le (sq_nonneg (x-z))]

def soft (a : ContrastRatio) : Energy Branch where
  form := LinearMap.mk₂ ℝ (fun x y => x.1*y.1 + shunt a*x.2*y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,z⟩ hn
    simp only [LinearMap.mk₂_apply]
    by_cases hz : z = 0
    · subst z
      have hx : x ≠ 0 := fun he => hn (by rw [he]; rfl)
      linarith only [sq_pos_of_ne_zero hx]
    linarith only [sq_nonneg x,mul_pos (shunt_pos a) (sq_pos_of_ne_zero hz)]

def branchSplit (a : ContrastRatio) (i : Bool) (x : ℝ) : Branch :=
  if i then ((a.p^2+a.p+1)*x/(a.p+1)^2, a.p*x/(a.p+1))
  else (x/(a.p+1),0)

theorem branch_solution (a : ContrastRatio) (i : Bool) (x : ℝ) :
    splitTrace (stiff a i) (soft a) (x,0) = branchSplit a i x := by
  apply form_unique (combined (stiff a i) (soft a))
  rintro ⟨y,z⟩
  refine (split_test _ _ _ _).trans ?_
  have hp := add_pos (ratio_pos a) zero_lt_one
  cases i <;> simp only [combined,stiff,soft,LinearMap.mk₂_apply,LinearMap.add_apply,
    Bool.false_eq_true, ↓reduceIte, branchSplit,shunt] <;> field_simp <;> ring

def mass (a : ContrastRatio) (i : Bool) :=
  if i then a.p/(a.p+1)^2 else a.p/(a.p+1)

theorem branch_parallel (a : ContrastRatio) (i : Bool) (x : ℝ) :
    parallelValue (stiff a i) (soft a) (x,0) = mass a i*x^2 := by
  unfold parallelValue
  rw [branch_solution]
  have hp := add_pos (ratio_pos a) zero_lt_one
  cases i <;> simp only [stiff,soft,LinearMap.mk₂_apply,Prod.fst_sub,Prod.snd_sub,
    Bool.false_eq_true, ↓reduceIte, branchSplit,shunt,mass] <;> field_simp <;> ring

end Branches

section Twin

abbrev Twin := Branch × Branch

def directPair (A B : Energy Branch) : Energy Twin where
  form := LinearMap.mk₂ ℝ (fun x y => A.form x.1 y.1 + B.form x.2 y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intro x y; exact congrArg₂ (· + ·) (A.sym _ _) (B.sym _ _)
  pos := by
    rintro ⟨x,y⟩ hn
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun h => hn (by rw [hx,h]; rfl)
      exact add_pos_of_nonneg_of_pos (form_nonneg A x) (B.pos y hy)
    exact add_pos_of_pos_of_nonneg (A.pos x hx) (form_nonneg B y)

theorem direct_parallel (A B C F : Energy Branch) (x y : Branch) :
    parallelValue (directPair A B) (directPair C F) (x,y) =
      parallelValue A C x + parallelValue B F y := by
  let u := splitTrace A C x
  let v := splitTrace B F y
  have he : splitTrace (directPair A B) (directPair C F) (x,y) = (u,v) := by
    apply form_unique (combined (directPair A B) (directPair C F))
    rintro ⟨z,w⟩
    refine (split_test _ _ _ _).trans ?_
    change C.form x z + F.form y w = A.form u z + B.form v w + (C.form u z + F.form v w)
    rw [← split_test A C x z,← split_test B F y w]
    unfold u v
    ring
  unfold parallelValue
  rw [he]
  change A.form u u+B.form v v+(C.form (u-x) (u-x)+F.form (v-y) (v-y)) =
    A.form u u+C.form (u-x) (u-x)+(B.form v v+F.form (v-y) (v-y))
  ring

theorem branch_exchange (A B : Energy Branch) (d : Branch) :
    parallelValue A B d = parallelValue B A d := by
  have half (U V : Energy Branch) : parallelValue U V d ≤ parallelValue V U d := by
    let v := splitTrace V U d
    have h := parallel_min U V (-(v-d)) (-v)
    rw [show -(v-d)- -v = d by abel] at h
    simp only [map_neg,LinearMap.neg_apply,neg_neg] at h
    exact h.trans (add_comm _ _).le
  exact le_antisymm (half A B) (half B A)

def leftTwin (a : ContrastRatio) (i : Bool) := directPair (stiff a i) (soft a)
def rightTwin (a : ContrastRatio) (i : Bool) := directPair (soft a) (stiff a (!i))

def twinJump : Submodule ℝ Twin where
  carrier := {x | x.1.2 = 0 ∧ x.2.2 = 0}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(congrArg₂ (· + ·) hx.1 hy.1).trans (zero_add _),
      (congrArg₂ (· + ·) hx.2 hy.2).trans (zero_add _)⟩
  smul_mem' := by
    intro r x hx
    exact ⟨(congrArg (r * ·) hx.1).trans (mul_zero _),
      (congrArg (r * ·) hx.2).trans (mul_zero _)⟩

def dualAxis (x y : ℝ) : Twin := ((x,0),(y,0))
def primalAxis (x y : ℝ) : Twin := ((0,x),(0,y))

theorem twin_member (x y : ℝ) : dualAxis x y ∈ twinJump := ⟨rfl,rfl⟩

theorem twin_active : twinJump ≠ ⊥ := by
  intro h
  have e := twin_member 1 0
  simp [h,dualAxis] at e

theorem twin_proper : twinJump ≠ ⊤ := by
  intro h
  have e : primalAxis 1 0 ∈ twinJump := by rw [h]; trivial
  exact one_ne_zero (show (1:ℝ) = 0 from e.1)

def blocks (A : Energy Twin) :=
  ((fun x y u v => A.form (dualAxis x y) (dualAxis u v)),
   (fun x y u v => A.form (primalAxis x y) (primalAxis u v)))

theorem same_blocks (a : ContrastRatio) (i j : Bool) :
    (blocks (leftTwin a i),blocks (rightTwin a i)) =
    (blocks (leftTwin a j),blocks (rightTwin a j)) := by
  simp [blocks,leftTwin,rightTwin,dualAxis,primalAxis,directPair,stiff,soft]

theorem twin_parallel (a : ContrastRatio) (i : Bool) (x y : ℝ) :
    parallelValue (leftTwin a i) (rightTwin a i) (dualAxis x y) =
      mass a i*x^2 + mass a (!i)*y^2 := by
  unfold leftTwin rightTwin dualAxis
  rw [direct_parallel,branch_exchange (soft a),branch_parallel,branch_parallel]

end Twin

section TwinSpectra

def branchGain (a : ContrastRatio) (i : Bool) (t : ℝ) :=
  (if i then a.p+1 else 1) * gain a.p 1 t

def twinPeak (a : ContrastRatio) (i : Bool) (t : ℝ) :=
  max (branchGain a i t) (branchGain a (!i) (1-t))

theorem mass_pos (a : ContrastRatio) (i : Bool) : 0 < mass a i := by
  have hp := ratio_pos a
  cases i <;> simp only [mass,Bool.false_eq_true, ↓reduceIte] <;> positivity

theorem mass_gain (a : ContrastRatio) (i : Bool) (t : ℝ) :
    mass a i * branchGain a i t = a.p*(1-t)^2 + t^2 := by
  have hp := ratio_pos a
  have hq := add_pos hp zero_lt_one
  cases i <;> simp only [mass,branchGain,gain,Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring

theorem twin_cost (a : ContrastRatio) (i : Bool) (t x y : ℝ) :
    jumpCost (leftTwin a i) (rightTwin a i) (dualAxis x y) t =
      mass a i * branchGain a i t * x^2 + mass a (!i) * branchGain a (!i) (1-t) * y^2 := by
  rw [mass_gain,mass_gain]
  simp [jumpCost,leftTwin,rightTwin,dualAxis,directPair,stiff,soft]
  ring

theorem twin_criterion (a : ContrastRatio) (i : Bool) (t c : ℝ) :
    JumpBound twinJump (leftTwin a i) (rightTwin a i) t c ↔ twinPeak a i t ≤ c := by
  unfold twinPeak
  rw [max_le_iff]
  constructor
  · intro h
    have h1 := h _ (twin_member 1 0)
    have h2 := h _ (twin_member 0 1)
    rw [twin_cost,twin_parallel] at h1 h2
    exact ⟨le_of_mul_le_mul_left (by linarith only [h1]) (mass_pos a i),
      le_of_mul_le_mul_left (by linarith only [h2]) (mass_pos a (!i))⟩
  · rintro ⟨h1,h2⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩ ⟨hz,hw⟩
    change z = 0 at hz
    change w = 0 at hw
    subst z
    subst w
    change jumpCost _ _ (dualAxis x y) _ ≤ c * parallelValue _ _ (dualAxis x y)
    rw [twin_cost,twin_parallel]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg (mass_pos a i).le (sq_nonneg x)),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (mass_pos a (!i)).le (sq_nonneg y))]

theorem twin_spectrum (a : ContrastRatio) (i : Bool) (t : ℝ) :
    IsLeast {μ | End.HasEigenvalue (bddc twinJump (leftTwin a i) (rightTwin a i) t) μ} 1 ∧
      TopMode twinJump (leftTwin a i) (rightTwin a i) t (twinPeak a i t) := by
  obtain ⟨r,h,d,hm,hn,he⟩ := peak_jump twin_active (leftTwin a i) (rightTwin a i) t
  obtain ⟨low,top⟩ := extreme_modes twin_proper h hm hn he
  have h1 := (twin_criterion a i t r).mp h
  have h2 := (spectrum_iff_jumps twin_active twin_proper).mpr
    ((twin_criterion a i t _).mpr le_rfl) r top.1
  exact ⟨low,(le_antisymm h2 h1) ▸ top⟩

def informed (a : ContrastRatio) (i : Bool) :=
  if i then a.p/(a.p+1) else 1-a.p/(a.p+1)

theorem reverse_gain (a : ContrastRatio) : gain a.p 1 (1-a.p/(a.p+1)) ≤ a.p+1 := by
  have hp := ratio_pos a
  have hq := add_pos hp zero_lt_one
  rw [gain_excess hp zero_lt_one]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr a.one) (sq_nonneg (a.p+1))]

theorem informed_optimum (a : ContrastRatio) (i : Bool) :
    IsLeast (Set.range (twinPeak a i)) (a.p+1) := by
  have h := (exact_weight (ratio_pos a) zero_lt_one _).mpr rfl
  constructor
  · refine ⟨informed a i,?_⟩
    cases i <;> simp only [twinPeak,branchGain,informed,Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, sub_sub_cancel, h, mul_one, one_mul]
    · exact max_eq_right (reverse_gain a)
    · exact max_eq_left (reverse_gain a)
  · rintro _ ⟨t,rfl⟩
    have hg (s : ℝ) : a.p+1 ≤ (a.p+1)*gain a.p 1 s :=
      le_mul_of_one_le_right (add_pos (ratio_pos a) zero_lt_one).le
        (gain_ge (ratio_pos a) zero_lt_one s)
    cases i
    · exact le_max_of_le_right (hg _)
    · exact le_max_of_le_left (hg _)

end TwinSpectra

section BlockInformation

def blindFactor (a : ContrastRatio) (t : ℝ) :=
  max (gain a.p 1 t) (gain a.p 1 (1-t))

def price (a : ContrastRatio) := (a.p+1)^2 / (4*a.p)

theorem common_factor (a : ContrastRatio) (t k : ℝ) :
    (∀ i : Bool, twinPeak a i t ≤ k*(a.p+1)) ↔ blindFactor a t ≤ k := by
  have hp := add_pos (ratio_pos a) zero_lt_one
  rw [blindFactor,max_le_iff]
  constructor
  · intro h
    have h1 : (a.p+1)*gain a.p 1 t ≤ k*(a.p+1) := (le_max_left _ _).trans (h true)
    have h2 : (a.p+1)*gain a.p 1 (1-t) ≤ k*(a.p+1) := (le_max_right _ _).trans (h false)
    rw [mul_comm k] at h1 h2
    exact ⟨le_of_mul_le_mul_left h1 hp,le_of_mul_le_mul_left h2 hp⟩
  · rintro ⟨h1,h2⟩ i
    rw [mul_comm k]
    have hk := zero_le_one.trans ((gain_ge (ratio_pos a) zero_lt_one t).trans h1)
    have hs : k ≤ (a.p+1)*k := le_mul_of_one_le_left hk (by linarith [ratio_pos a])
    have aux (b : Bool) (x : ℝ) (h : gain a.p 1 x ≤ k) : branchGain a b x ≤ (a.p+1)*k := by
      cases b
      · simpa [branchGain] using h.trans hs
      · exact mul_le_mul_of_nonneg_left h hp.le
    exact max_le (aux _ _ h1) (aux _ _ h2)

theorem price_identity (a : ContrastRatio) (t : ℝ) :
    gain a.p 1 t + gain a.p 1 (1-t) = 2*price a*(1+(2*t-1)^2) := by
  have hp := ratio_pos a
  unfold gain price
  field_simp
  ring

theorem price_pos (a : ContrastRatio) : 0 < price a := by
  have hp := ratio_pos a
  unfold price
  positivity

theorem price_lower (a : ContrastRatio) (t : ℝ) :
    price a * (1+(2*t-1)^2) ≤ blindFactor a t := by
  have h1 : gain a.p 1 t ≤ blindFactor a t := le_max_left _ _
  have h2 : gain a.p 1 (1-t) ≤ blindFactor a t := le_max_right _ _
  linarith only [price_identity a t,h1,h2]

theorem sharp_block_price (a : ContrastRatio) (t : ℝ) :
    (∀ i : Bool, twinPeak a i t ≤ price a * (a.p+1)) ↔ t = 1/2 := by
  rw [common_factor]
  constructor
  · intro h
    have hs := le_of_mul_le_mul_left (show price a*(1+(2*t-1)^2) ≤ price a*1 by
      rw [mul_one]; exact (price_lower a t).trans h) (price_pos a)
    have he : 2*t-1 = 0 := sq_eq_zero_iff.mp (by linarith only [hs,sq_nonneg (2*t-1)])
    linarith
  · rintro rfl
    have he := price_identity a (1/2)
    rw [blindFactor,show (1:ℝ)-1/2 = 1/2 by norm_num,max_self]
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he
    linarith only [he]

abbrev BlockData := (ℝ → ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ → ℝ)

def observed (a : ContrastRatio) (i : Bool) : BlockData × BlockData :=
  (blocks (leftTwin a i),blocks (rightTwin a i))

/-- Even an arbitrary nonlinear selector of a scalar from the four diagonal blocks
cannot have a contrast-independent approximation ratio on this family. -/
theorem unbounded_price (rule : BlockData × BlockData → ℝ) (K : ℝ) :
    ∃ (a : ContrastRatio) (i : Bool),
      IsLeast (Set.range (twinPeak a i)) (a.p+1) ∧
      K*(a.p+1) < twinPeak a i (rule (observed a i)) := by
  let a : ContrastRatio := ⟨max 1 (4*K),le_max_left _ _⟩
  have hp := ratio_pos a
  have hb : 4*K ≤ a.p := le_max_right _ _
  have hprice : K < price a := by
    apply (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) hp)).mpr
    linarith only [hp,mul_le_mul_of_nonneg_right hb hp.le]
  let t := rule (observed a true)
  have hn : ¬ ∀ i : Bool, twinPeak a i t ≤ K*(a.p+1) := by
    rw [common_factor]
    exact (lt_of_lt_of_le hprice ((le_mul_of_one_le_right (price_pos a).le
      (le_add_of_nonneg_right (sq_nonneg (2*t-1)))).trans (price_lower a t))).not_ge
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨a,i,informed_optimum a i,?_⟩
  rw [show observed a i = observed a true from same_blocks a i true]
  exact hi

def attainable (a : ContrastRatio) (i : Bool) :=
  {c | ∃ t, TopMode twinJump (leftTwin a i) (rightTwin a i) t c}

theorem optimal_twin_value (a : ContrastRatio) (i : Bool) :
    IsLeast (attainable a i) (a.p+1) := by
  obtain ⟨⟨s,hs⟩,hmin⟩ := informed_optimum a i
  refine ⟨⟨s,hs ▸ (twin_spectrum a i s).2⟩,?_⟩
  rintro c ⟨t,ht⟩
  exact hmin (show c ∈ Set.range (twinPeak a i) from
    ⟨t,((twin_spectrum a i t).2).unique ht⟩)

theorem spectral_obstruction (rule : BlockData × BlockData → ℝ) (K : ℝ) :
    ∃ (a : ContrastRatio) (i : Bool) (c : ℝ),
      observed a false = observed a true ∧ IsLeast (attainable a i) (a.p+1) ∧
      IsLeast {μ | End.HasEigenvalue (bddc twinJump (leftTwin a i) (rightTwin a i)
        (rule (observed a i))) μ} 1 ∧
      TopMode twinJump (leftTwin a i) (rightTwin a i) (rule (observed a i)) c ∧ K*(a.p+1) < c := by
  obtain ⟨a,i,_,hi⟩ := unbounded_price rule K
  obtain ⟨h1,h2⟩ := twin_spectrum a i (rule (observed a i))
  exact ⟨a,i,_,same_blocks a false true,optimal_twin_value a i,h1,h2,hi⟩

end BlockInformation

section Completion

variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- The comparison is imposed only on jumps. Couplings with other traces are unrestricted. -/
def ComparableOn (a : ContrastRatio) (D : Submodule ℝ X) (A B : Energy X) : Prop :=
  ∀ d ∈ D, B.form d d ≤ a.p*A.form d d ∧ A.form d d ≤ a.p*B.form d d

theorem half_cost (a : ContrastRatio) (A B : Energy X) (s : ℝ) {d : X}
    (h : B.form d d ≤ a.p*A.form d d ∧ A.form d d ≤ a.p*B.form d d) :
    jumpCost A B d (1/2) ≤ price a * jumpCost A B d s := by
  by_cases hz : d = 0
  · simp [hz,jumpCost]
  have hs := add_pos (A.pos d hz) (B.pos d hz)
  have hv := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
  have hw : A.form d d * B.form d d ≤
      (A.form d d+B.form d d) * jumpCost A B d s := by
    rw [direction_square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_left hw (sq_nonneg (a.p+1))
  have he : jumpCost A B d (1/2) = (A.form d d+B.form d d)/4 := by
    unfold jumpCost
    ring
  rw [he,price,div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) (ratio_pos a))).mpr
  apply le_of_mul_le_mul_left _ hs
  linarith only [hv,hu]

variable [FiniteDimensional ℝ X]
  {a : ContrastRatio} {D : Submodule ℝ X} {A B : Energy X} {s c : ℝ}

theorem half_bound (h : ComparableOn a D A B) (hb : JumpBound D A B s c) :
    JumpBound D A B (1/2) (price a*c) := by
  intro d hd
  rw [mul_assoc]
  exact (half_cost a A B s (h d hd)).trans
    (mul_le_mul_of_nonneg_left (hb d hd) (price_pos a).le)

/-- A relative bound in any finite dimension, against every informed scalar choice. -/
theorem half_spectrum (hd : D ≠ ⊥) (hp : D ≠ ⊤)
    (h : ComparableOn a D A B) (hc : TopMode D A B s c) :
    ∀ μ, End.HasEigenvalue (bddc D A B (1/2)) μ → μ ≤ price a*c := by
  apply (spectrum_iff_jumps hd hp).mpr
  apply half_bound h (s := s)
  exact (spectrum_iff_jumps hd hp).mp (fun _ he => hc.2 he)

theorem twin_comparable (a : ContrastRatio) (i : Bool) :
    ComparableOn a twinJump (leftTwin a i) (rightTwin a i) := by
  rintro ⟨⟨x,z⟩,⟨y,w⟩⟩ ⟨hz,hw⟩
  change z = 0 at hz
  change w = 0 at hw
  subst z
  subst w
  have h2 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) a.one
  have hx := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
  simp [leftTwin,rightTwin,directPair,stiff,soft]
  constructor <;> linarith only [hx,hy]

/-- One rule must compete with each informed weight on every admissible completion. -/
def Guarantees (a : ContrastRatio) (rule : BlockData × BlockData → ℝ) (k : ℝ) : Prop :=
  ∀ A B : Energy Twin, ComparableOn a twinJump A B →
    ∀ s c, TopMode twinJump A B s c →
      ∀ μ, End.HasEigenvalue (bddc twinJump A B (rule (blocks A,blocks B))) μ → μ ≤ k*c

theorem guarantee_on_twins {rule : BlockData × BlockData → ℝ} {k : ℝ}
    (h : Guarantees a rule k) :
    ∀ i : Bool, twinPeak a i (rule (observed a true)) ≤ k*(a.p+1) := by
  intro i
  obtain ⟨s,hs⟩ := (optimal_twin_value a i).1
  rw [show observed a true = observed a i from same_blocks a true i]
  exact h _ _ (twin_comparable a i) s _ hs _ (twin_spectrum a i _).2.1

theorem forced_half {rule : BlockData × BlockData → ℝ}
    (h : Guarantees a rule (price a)) : rule (observed a true) = 1/2 :=
  (sharp_block_price a _).mp (guarantee_on_twins h)

/-- Exact minimax factor, with an explicit attaining rule and a matching pair. -/
theorem minimax_completions (a : ContrastRatio) :
    Guarantees a (fun _ => 1/2) (price a) ∧
    IsLeast {k | ∃ rule, Guarantees a rule k} (price a) := by
  have hu : Guarantees a (fun _ => 1/2) (price a) := by
    intro A B h s c hc
    exact half_spectrum twin_active twin_proper h hc
  refine ⟨hu,⟨_,hu⟩,?_⟩
  rintro k ⟨rule,h⟩
  have hl := (common_factor a _ k).mp (guarantee_on_twins h)
  exact (le_mul_of_one_le_right (price_pos a).le
    (le_add_of_nonneg_right (sq_nonneg _))).trans ((price_lower a _).trans hl)

end Completion

section MatrixAverage

variable {X : Type} [AddCommGroup X] [Module ℝ X]

def onJump (D : Submodule ℝ X) (A : Energy X) : Energy D :=
  pullEnergy A D.subtype D.subtype_injective

def jumpVector (D : Submodule ℝ X) : paired D →ₗ[ℝ] D :=
  (jumpMap D).codRestrict D (jump_in D)

def faceAverage (D : Submodule ℝ X) (W : D →ₗ[ℝ] D) : paired D →ₗ[ℝ] X :=
  firstTrace D - D.subtype ∘ₗ W ∘ₗ jumpVector D

theorem faceAverage_joint (D : Submodule ℝ X) (W : D →ₗ[ℝ] D) :
    Function.LeftInverse (faceAverage D W) (joint D) := by
  intro z
  have h : jumpVector D (joint D z) = 0 := Subtype.ext (sub_self z)
  change z - D.subtype (W (jumpVector D (joint D z))) = z
  rw [h,map_zero,map_zero,sub_zero]

def faceCost (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D) (d : D) :=
  (onJump D A).form (W d) (W d) + (onJump D B).form (W d - d) (W d - d)

theorem residual_face (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D)
    (v : paired D) :
    let q := v - joint D (faceAverage D W v)
    (partialEnergy D A B).form q q = faceCost D A B W (jumpVector D v) := by
  let d := jumpVector D v
  let q := v - joint D (faceAverage D W v)
  have e : firstTrace D q = D.subtype (W d) := sub_sub_cancel _ _
  have f : secondTrace D q = D.subtype (W d - d) := by
    rw [map_sub]
    change v.val.2 - (v.val.1 - D.subtype (W d)) =
      D.subtype (W d) - (v.val.1 - v.val.2)
    abel
  change A.form (firstTrace D q) (firstTrace D q) +
    B.form (secondTrace D q) (secondTrace D q) = _
  rw [e,f]
  rfl

theorem faceAverage_criterion (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D)
    {c : ℝ} (hc : 1 ≤ c) :
    Stable (combined A B) (partialEnergy D A B) (faceAverage D W) c ↔
    ∀ v : paired D, faceCost D A B W (jumpVector D v) ≤ c * (partialEnergy D A B).form v v := by
  let P := joint D ∘ₗ faceAverage D W
  have equiv := complementary_energy (partialEnergy D A B) P hc (by
    apply LinearMap.ext
    intro x
    change joint D (faceAverage D W (joint D (faceAverage D W x))) = joint D (faceAverage D W x)
    rw [faceAverage_joint D W (faceAverage D W x)])
  constructor
  · intro h v
    rw [← residual_face]
    exact equiv.mp (fun p => h p) v
  · intro h v
    apply equiv.mpr _ v
    intro p
    have hp := h p
    rw [← residual_face] at hp
    exact hp

theorem compare_face_cost (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D)
    {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (cmp : Compared (onJump D A) (onJump D B) l u) (t : ℝ) (d : D) :
    jumpCost A B d.val t ≤ envelope l u t * faceCost D A B W d := by
  let v : paired (⊤ : Submodule ℝ D) := pairOf (W d) (W d-d) Submodule.mem_top
  have h := (jump_criterion ⊤ (onJump D A) (onJump D B) t (envelope_ge hl u t)).mp
    (mean_stable ⊤ _ _ hl hu cmp t) v
  rw [show jumpMap ⊤ v = d from sub_sub_cancel _ _] at h
  exact h

theorem scalar_from_matrix (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D)
    {l u c : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (cmp : Compared (onJump D A) (onJump D B) l u) (t : ℝ) (hc : 1 ≤ c)
    (h : Stable (combined A B) (partialEnergy D A B) (faceAverage D W) c) :
    Stable (combined A B) (partialEnergy D A B) (meanMap D t) (envelope l u t * c) := by
  have he := envelope_ge hl u t
  apply (jump_criterion D A B t (one_le_mul_of_one_le_of_one_le he hc)).mpr
  intro v
  rw [mul_assoc]
  exact (compare_face_cost D A B W hl hu cmp t (jumpVector D v)).trans
    (mul_le_mul_of_nonneg_left ((faceAverage_criterion D A B W hc).mp h v)
      (zero_le_one.trans he))

variable [FiniteDimensional ℝ X]

/-- Correction on the first trace. This convention returns x - W (x-y). -/
def deluxe (D : Submodule ℝ X) (A B : Energy X) : D →ₗ[ℝ] D :=
  solveEnergy (combined (onJump D A) (onJump D B)) ∘ₗ (onJump D B).form

theorem deluxe_identity (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D) (d : D) :
    let H := combined (onJump D A) (onJump D B)
    let z := W d - deluxe D A B d
    faceCost D A B W d = faceCost D A B (deluxe D A B) d + H.form z z := by
  have e := parallel_identity (onJump D A) (onJump D B) (W d) (W d-d)
  rw [sub_sub_cancel] at e
  exact e

theorem deluxe_stable (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D)
    {c : ℝ} (hc : 1 ≤ c)
    (h : Stable (combined A B) (partialEnergy D A B) (faceAverage D W) c) :
    Stable (combined A B) (partialEnergy D A B) (faceAverage D (deluxe D A B)) c := by
  apply (faceAverage_criterion D A B _ hc).mpr
  intro v
  have e := (faceAverage_criterion D A B W hc).mp h v
  rw [deluxe_identity] at e
  exact (le_add_of_nonneg_right (form_nonneg _ _)).trans e

end MatrixAverage

section MatrixSpectrum

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] in
theorem stable_peak (S : Energy X) (H : Energy Y) (L : Y →ₗ[ℝ] X)
    {v : Y} (hv : L v ≠ 0) :
    ∃ c, End.HasEigenvalue (action S H L) c ∧ Stable S H L c := by
  let Z := Fin (finrank ℝ Y) → ℝ
  let e : Z ≃ₗ[ℝ] Y := (finBasis ℝ Y).equivFun.symm
  let T := e.toLinearMap
  let K := Metric.sphere (0:Z) 1
  let f := fun z => S.form (L (T z)) (L (T z)) / H.form (T z) (T z)
  have nz : ∀ z ∈ K, T z ≠ 0 := by
    intro z hz he
    have hez := e.map_eq_zero_iff.mp he
    simp [hez,K] at hz
  have hf : ContinuousOn f K :=
    (chart_energy S (L ∘ₗ T)).continuousOn.div (chart_energy H T).continuousOn
      (fun z hz => (H.pos _ (nz z hz)).ne')
  have normed (x : Y) (hn : x ≠ 0) : ∃ z ∈ K, ∃ a : ℝ, a ≠ 0 ∧ T z = a • x := by
    obtain ⟨z,hz⟩ := e.surjective x
    have he : T z = x := hz
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr (by intro hez; apply hn; rw [← he,hez,map_zero])
    refine ⟨‖z‖⁻¹ • z,?_,‖z‖⁻¹, (inv_pos.mpr hp).ne',by rw [map_smul, he]⟩
    unfold K
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have vn : v ≠ 0 := by rintro rfl; exact hv (map_zero _)
  obtain ⟨z,hz,_⟩ := normed v vn
  obtain ⟨y,hy,hmax⟩ := (isCompact_sphere (0:Z) 1).exists_isMaxOn ⟨z,hz⟩ hf
  have hs : Stable S H L (f y) := by
    intro x
    by_cases hn : x = 0
    · simp [hn]
    obtain ⟨u,hu,a,ha,he⟩ := normed x hn
    have g := (div_le_iff₀ (H.pos _ (nz u hu))).mp (hmax hu)
    rw [he,map_smul,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at g
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ha)
    linarith only [g]
  have hc : 0 < f y := pos_of_mul_pos_left ((S.pos _ hv).trans_le (hs v)) (H.pos v vn).le
  have he : S.form (L (T y)) (L (T y)) = f y * H.form (T y) (T y) :=
    (div_eq_iff (H.pos _ (nz y hy)).ne').mp rfl
  have hn : L (T y) ≠ 0 := by
    have h := mul_pos hc (H.pos _ (nz y hy))
    rw [← he] at h
    intro hz'
    simp [hz'] at h
  exact ⟨_,sharp_mode S H L hc hs hn he,hs⟩

def faceAction (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D) :=
  action (combined A B) (partialEnergy D A B) (faceAverage D W)

def FaceTop (D : Submodule ℝ X) (A B : Energy X) (W : D →ₗ[ℝ] D) (c : ℝ) : Prop :=
  IsGreatest {μ | End.HasEigenvalue (faceAction D A B W) μ} c

theorem face_unit (D : Submodule ℝ X) (hp : D ≠ ⊤)
    (A B : Energy X) (W : D →ₗ[ℝ] D) : End.HasEigenvalue (faceAction D A B W) 1 := by
  let P := auxiliary (combined A B) (partialEnergy D A B) (faceAverage D W)
  obtain ⟨z,hn,hj⟩ := jump_kernel D hp P
  have h := joint_of_no_jump D (P z) hj
  have eq : firstTrace D (P z) = z := by
    apply form_unique (combined A B)
    intro v
    rw [← joint_energy D A B, ← h]
    exact (aux_test (combined A B) (partialEnergy D A B) (faceAverage D W) z (joint D v)).trans
      (congrArg ((combined A B).form z) (faceAverage_joint D W v))
  apply mode_of_eq _ hn
  change faceAverage D W (P z) = (1:ℝ) • z
  rw [one_smul,h,faceAverage_joint D W,eq]

variable {D : Submodule ℝ X} {A B : Energy X} {W : D →ₗ[ℝ] D} {c : ℝ}

theorem face_peak (hd : D ≠ ⊥) (hp : D ≠ ⊤) (A B : Energy X) (W : D →ₗ[ℝ] D) :
    IsLeast {μ | End.HasEigenvalue (faceAction D A B W) μ} 1 ∧
    ∃ c, FaceTop D A B W c ∧ Stable (combined A B) (partialEnergy D A B) (faceAverage D W) c := by
  obtain ⟨d,_,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  have hv : faceAverage D W (joint D d) ≠ 0 := by rw [faceAverage_joint D W]; exact hn
  obtain ⟨c,he,hs⟩ := stable_peak (combined A B) (partialEnergy D A B) _ hv
  have hk := hs (joint D d)
  rw [faceAverage_joint D W,joint_energy] at hk
  have hc : 0 < c := pos_of_mul_pos_left (((combined A B).pos d hn).trans_le hk)
    (form_nonneg _ _)
  have h := fun {μ} (hμ : End.HasEigenvalue (faceAction D A B W) μ) =>
    mode_bounds _ _ _ (joint D) (faceAverage_joint D W) (fun z => joint_energy D A B z z) hc hs hμ
  exact ⟨⟨face_unit D hp A B W,fun _ hm => (h hm).1⟩,c,⟨he,fun _ hm => (h hm).2⟩,hs⟩

theorem face_top_stable (hd : D ≠ ⊥) (hp : D ≠ ⊤) (h : FaceTop D A B W c) :
    1 ≤ c ∧ Stable (combined A B) (partialEnergy D A B) (faceAverage D W) c := by
  obtain ⟨lo,_,hi,hs⟩ := face_peak hd hp A B W
  exact ⟨lo.2 h.1,hi.unique h ▸ hs⟩

theorem deluxe_minimum (hd : D ≠ ⊥) (hp : D ≠ ⊤) (A B : Energy X) :
    ∃ c, FaceTop D A B (deluxe D A B) c ∧
      IsLeast {r | ∃ W, FaceTop D A B W r} c := by
  obtain ⟨_,c,hc,_⟩ := face_peak hd hp A B (deluxe D A B)
  refine ⟨c,hc,⟨_,hc⟩,?_⟩
  rintro r ⟨W,hW⟩
  obtain ⟨hr,hs⟩ := face_top_stable hd hp hW
  exact (mode_bounds _ _ _ (joint D) (faceAverage_joint D (deluxe D A B))
    (fun z => joint_energy D A B z z) (zero_lt_one.trans_le hr) (deluxe_stable D A B W hr hs) hc.1).2

theorem scalar_to_matrix_ratio (hd : D ≠ ⊥) (hp : D ≠ ⊤)
    {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (cmp : Compared (onJump D A) (onJump D B) l u) (t : ℝ) (h : FaceTop D A B W c) :
    ∀ μ, End.HasEigenvalue (bddc D A B t) μ → μ ≤ envelope l u t*c := by
  obtain ⟨hc,hs⟩ := face_top_stable hd hp h
  have he := zero_lt_one.trans_le (envelope_ge hl u t)
  intro μ hμ
  exact (mode_bounds _ _ _ (joint D) (joint_mean D t) (fun z => joint_energy D A B z z)
    (mul_pos he (zero_lt_one.trans_le hc)) (scalar_from_matrix D A B W hl hu cmp t hc hs) hμ).2

end MatrixSpectrum

section MatrixBenchmark

variable {X : Type} [AddCommGroup X] [Module ℝ X]

theorem scalar_as_face (D : Submodule ℝ X) (s : ℝ) :
    faceAverage D ((1-s) • LinearMap.id) = meanMap D s := by
  ext v
  change v.val.1 - (1-s) • (v.val.1 - v.val.2) =
    s • v.val.1 + (1-s) • v.val.2
  rw [smul_sub,sub_smul,one_smul]
  abel

theorem price_envelope (a : ContrastRatio) :
    envelope (1/a.p) a.p (1/2) = price a := by
  have hp := ratio_pos a
  have f : gain (1/a.p) 1 (1/2) = price a := by unfold gain price; field_simp; ring
  have g : gain a.p 1 (1/2) = price a := by unfold gain price; field_simp; ring
  rw [envelope,f,g,max_self]

variable [FiniteDimensional ℝ X] {D : Submodule ℝ X} {A B : Energy X} {W : D →ₗ[ℝ] D}
  {a : ContrastRatio} {c : ℝ}

theorem half_against_matrix (hd : D ≠ ⊥) (hp : D ≠ ⊤)
    (h : ComparableOn a D A B) (hc : FaceTop D A B W c) :
    ∀ μ, End.HasEigenvalue (bddc D A B (1/2)) μ → μ ≤ price a*c := by
  have h1 : 1/a.p ≤ a.p :=
    ((div_le_self zero_le_one a.one).trans a.one)
  have cmp : Compared (onJump D A) (onJump D B) (1/a.p) a.p := by
    intro d
    obtain ⟨h2,h3⟩ := h d d.property
    refine ⟨?_,h3⟩
    rw [one_div,inv_mul_le_iff₀ (ratio_pos a)]
    exact h2
  rw [← price_envelope]
  exact scalar_to_matrix_ratio hd hp (one_div_pos.mpr (ratio_pos a)) h1 cmp _ hc

def AgainstMatrices (a : ContrastRatio) (rule : BlockData × BlockData → ℝ) (k : ℝ) : Prop :=
  ∀ A B : Energy Twin, ComparableOn a twinJump A B →
    ∀ W c, FaceTop twinJump A B W c →
      ∀ μ, End.HasEigenvalue (bddc twinJump A B (rule (blocks A,blocks B))) μ → μ ≤ k*c

theorem against_scalars {rule : BlockData × BlockData → ℝ} {k : ℝ}
    (h : AgainstMatrices a rule k) : Guarantees a rule k := by
  intro A B cmp s c hc
  apply h A B cmp ((1-s) • LinearMap.id) c
  rw [FaceTop,faceAction,scalar_as_face]
  exact hc

/-- The same exact worst-case price even when the informed competitor can use
an arbitrary linear matrix correction preserving the primal values. -/
theorem minimax_matrices (a : ContrastRatio) :
    AgainstMatrices a (fun _ => 1/2) (price a) ∧
    IsLeast {k | ∃ rule, AgainstMatrices a rule k} (price a) := by
  have hu : AgainstMatrices a (fun _ => 1/2) (price a) := by
    intro A B h W c hc
    exact half_against_matrix twin_active twin_proper h hc
  refine ⟨hu,⟨_,hu⟩,?_⟩
  rintro k ⟨rule,h⟩
  exact (minimax_completions a).2.2 ⟨rule,against_scalars h⟩

end MatrixBenchmark

section TwinDeluxe

theorem twin_equal_value (a : ContrastRatio) (i : Bool) :
    twinPeak a i (1/2) = price a * (a.p+1) := by
  have h := price_identity a (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  have e : gain a.p 1 (1/2) = price a := by linarith only [h]
  have g : price a ≤ (a.p+1)*price a :=
    le_mul_of_one_le_left (price_pos a).le (le_add_of_nonneg_left (ratio_pos a).le)
  rw [mul_comm]
  cases i <;> simp only [twinPeak,branchGain,Bool.false_eq_true, ↓reduceIte,
    Bool.not_false,Bool.not_true,show (1:ℝ)-1/2 = 1/2 by norm_num,e,one_mul]
  · exact max_eq_right g
  · exact max_eq_left g

theorem twin_deluxe (a : ContrastRatio) (i : Bool) :
    FaceTop twinJump (leftTwin a i) (rightTwin a i)
      (deluxe twinJump (leftTwin a i) (rightTwin a i)) (a.p+1) := by
  obtain ⟨c,hc,least⟩ := deluxe_minimum twin_active twin_proper (leftTwin a i) (rightTwin a i)
  have hl := half_against_matrix twin_active twin_proper (twin_comparable a i) hc _
    (twin_spectrum a i (1/2)).2.1
  rw [twin_equal_value] at hl
  have hu : c ≤ a.p+1 := by
    obtain ⟨s,hs⟩ := (optimal_twin_value a i).1
    apply least.2
    refine ⟨(1-s) • LinearMap.id,?_⟩
    rw [FaceTop,faceAction,scalar_as_face]
    exact hs
  exact (le_antisymm hu (le_of_mul_le_mul_left hl (price_pos a))) ▸ hc

theorem twin_common_deluxe (a : ContrastRatio) (i j : Bool) :
    deluxe twinJump (leftTwin a i) (rightTwin a i) =
    deluxe twinJump (leftTwin a j) (rightTwin a j) := by
  have eq (A B : Energy Twin) (e : (blocks A).1 = (blocks B).1) :
      onJump twinJump A = onJump twinJump B := by
    have ef : (onJump twinJump A).form = (onJump twinJump B).form := by
      apply LinearMap.ext
      rintro ⟨⟨⟨x,z⟩,⟨y,w⟩⟩,hz,hw⟩
      apply LinearMap.ext
      rintro ⟨⟨⟨u,r⟩,⟨v,s⟩⟩,hr,hs⟩
      change z = 0 at hz
      change w = 0 at hw
      change r = 0 at hr
      change s = 0 at hs
      subst z w r s
      exact congrFun (congrFun (congrFun (congrFun e x) y) u) v
    exact (show ∀ C F : Energy twinJump, C.form = F.form → C = F from by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
      cases h
      rfl) _ _ ef
  have e := same_blocks a i j
  unfold deluxe
  rw [eq _ _ (congrArg (fun x => x.1.1) e),eq _ _ (congrArg (fun x => x.2.1) e)]

end TwinDeluxe

section Reciprocal

variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- Any upper bound on the complementary energy is at least one. -/
theorem residual_floor {D : Submodule ℝ X} (hd : D ≠ ⊥)
    (A B : Energy X) (W : D →ₗ[ℝ] D) {c : ℝ}
    (h : ∀ v : paired D, faceCost D A B W (jumpVector D v) ≤ c * (partialEnergy D A B).form v v) :
    1 ≤ c := by
  obtain ⟨d,hm,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  let v : paired D := pairOf d 0 (by simpa using hm)
  let p := v - joint D (faceAverage D W v)
  have hj : jumpMap D p = d := by
    change (d - faceAverage D W v) - (0 - faceAverage D W v) = d
    abel
  have hp : p ≠ 0 := by
    intro e
    rw [e,map_zero] at hj
    exact hn hj.symm
  have hz : faceAverage D W p = 0 := by
    unfold p
    rw [map_sub,faceAverage_joint D W,sub_self]
  have he := h p
  rw [← residual_face,hz,map_zero,sub_zero] at he
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact he) ((partialEnergy D A B).pos p hp)

variable [FiniteDimensional ℝ X] {D : Submodule ℝ X} {A B : Energy X}
  {W V : D →ₗ[ℝ] D} {c r k : ℝ}

theorem residual_minimum (hd : D ≠ ⊥) (hp : D ≠ ⊤) (hc : FaceTop D A B W c) :
    IsLeast {s | ∀ v : paired D, faceCost D A B W (jumpVector D v) ≤
      s*(partialEnergy D A B).form v v} c := by
  obtain ⟨hc1,hst⟩ := face_top_stable hd hp hc
  refine ⟨(faceAverage_criterion D A B W hc1).mp hst,?_⟩
  intro s h
  have hs := residual_floor hd A B W h
  exact (mode_bounds _ _ _ (joint D) (faceAverage_joint D W)
    (fun z => joint_energy D A B z z) (zero_lt_one.trans_le hs)
    ((faceAverage_criterion D A B W hs).mpr h) hc.1).2

theorem proportional_spectra (hd : D ≠ ⊥) (hp : D ≠ ⊤)
    (hc : FaceTop D A B W c) (hr : FaceTop D A B V r)
    (hk : 0 < k) (e : ∀ d : D, faceCost D A B W d = k * faceCost D A B V d) :
    c = k*r := by
  have h1 := residual_minimum hd hp hc
  have h2 := residual_minimum hd hp hr
  apply le_antisymm
  · apply h1.2
    intro v
    rw [e,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.1 v) hk.le
  · rw [mul_comm,← le_div_iff₀ hk]
    apply h2.2
    intro v
    rw [div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm,← e]
    exact h1.1 v

def ReciprocalModes (a : ContrastRatio) (D : Submodule ℝ X) (A B : Energy X) : Prop :=
  ∀ d : D, (a.p+1)^2 • deluxe D A B (d - deluxe D A B d) = a.p • d

theorem deluxe_mass (D : Submodule ℝ X) (A B : Energy X) (d : D) :
    let W := deluxe D A B
    let H := combined (onJump D A) (onJump D B)
    faceCost D A B W d = H.form (W (d-W d)) d := by
  let W := deluxe D A B
  let a := onJump D A
  let b := onJump D B
  have hs : a.form (W d) (W d) + b.form (W d) (W d) = b.form d (W d) :=
    split_test a b d (W d)
  have he : (combined a b).form (W (d-W d)) d = b.form (d-W d) d :=
    split_test a b (d-W d) d
  change a.form (W d) (W d) + b.form (W d-d) (W d-d) = (combined a b).form (W (d-W d)) d
  rw [he]
  simp only [map_sub,LinearMap.sub_apply,b.sym (W d) d]
  linarith only [hs]

theorem reciprocal_cost {a : ContrastRatio} (h : ReciprocalModes a D A B) (d : D) :
    faceCost D A B ((1-(1:ℝ)/2) • LinearMap.id) d =
      price a * faceCost D A B (deluxe D A B) d := by
  let H := combined (onJump D A) (onJump D B)
  have he := congrArg (fun y => H.form y d) (h d)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at he
  have hf : faceCost D A B ((1-(1:ℝ)/2) • LinearMap.id) d = H.form d d / 4 := by
    change (onJump D A).form ((1-(1:ℝ)/2) • d) ((1-(1:ℝ)/2) • d) +
      (onJump D B).form ((1-(1:ℝ)/2) • d-d) ((1-(1:ℝ)/2) • d-d) =
      ((onJump D A).form d d + (onJump D B).form d d) / 4
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_sub,LinearMap.sub_apply]
    ring
  rw [hf, deluxe_mass,price,div_mul_eq_mul_div,he]
  have hp := ratio_pos a
  field_simp

end Reciprocal

section FixedBlocks

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {a : ContrastRatio} {D : Submodule ℝ X} {A B : Energy X}

/-- The same multiplicative identity for every SPD completion of the two restrictions. -/
theorem reciprocal_spectrum (hd : D ≠ ⊥) (hp : D ≠ ⊤)
    (h : ReciprocalModes a D A B) :
    ∃ c, FaceTop D A B (deluxe D A B) c ∧ TopMode D A B (1/2) (price a*c) := by
  obtain ⟨c,hc,_⟩ := deluxe_minimum hd hp A B
  obtain ⟨s,hs,_⟩ := peak_spectrum hd hp A B (1/2)
  have he : FaceTop D A B ((1-(1:ℝ)/2) • LinearMap.id) s := by
    rw [FaceTop,faceAction,scalar_as_face]
    exact hs
  have e := proportional_spectra hd hp he hc (price_pos a) (reciprocal_cost h)
  exact ⟨c,hc,e ▸ hs⟩

def CrossedBlocks (a : ContrastRatio) (A B : Energy Twin) : Prop :=
  ∀ x y u v : ℝ, A.form (dualAxis x y) (dualAxis u v) = a.p*x*u + y*v ∧
    B.form (dualAxis x y) (dualAxis u v) = x*u + a.p*y*v

def channel (x y : ℝ) : twinJump := ⟨dualAxis x y,twin_member x y⟩

theorem crossed_deluxe {A B : Energy Twin} (h : CrossedBlocks a A B) (x y : ℝ) :
    deluxe twinJump A B (channel x y) = channel (x/(a.p+1)) (a.p*y/(a.p+1)) := by
  apply form_unique (combined (onJump twinJump A) (onJump twinJump B))
  rintro ⟨⟨⟨u,z⟩,⟨v,w⟩⟩,hz,hw⟩
  change z = 0 at hz
  change w = 0 at hw
  subst z w
  refine (solve_test _ _ (channel u v)).trans ?_
  change B.form (dualAxis x y) (dualAxis u v) =
    A.form (dualAxis (x/(a.p+1)) (a.p*y/(a.p+1))) (dualAxis u v) +
    B.form (dualAxis (x/(a.p+1)) (a.p*y/(a.p+1))) (dualAxis u v)
  rw [(h _ _ _ _).2,(h _ _ _ _).1,(h _ _ _ _).2]
  have hp := add_pos (ratio_pos a) zero_lt_one
  field_simp
  ring

theorem crossed_reciprocal {A B : Energy Twin} (h : CrossedBlocks a A B) :
    ReciprocalModes a twinJump A B := by
  rintro ⟨⟨⟨x,z⟩,⟨y,w⟩⟩,hz,hw⟩
  change z = 0 at hz
  change w = 0 at hw
  subst z w
  change (a.p+1)^2 • deluxe twinJump A B
    (channel x y - deluxe twinJump A B (channel x y)) = a.p • channel x y
  rw [crossed_deluxe h, map_sub, crossed_deluxe h, crossed_deluxe h]
  have hp := add_pos (ratio_pos a) zero_lt_one
  apply Subtype.ext
  change (a.p+1)^2 • (dualAxis _ _ - dualAxis _ _) = a.p • dualAxis x y
  ext <;> simp [dualAxis] <;> field_simp <;> ring

theorem completion_invariant {A B : Energy Twin} (h : CrossedBlocks a A B) :
    ∃ c, FaceTop twinJump A B (deluxe twinJump A B) c ∧
      TopMode twinJump A B (1/2) (price a*c) :=
  reciprocal_spectrum twin_active twin_proper (crossed_reciprocal h)

end FixedBlocks

section IndependentLinks

structure Link (a : ContrastRatio) where
  q : ℝ
  lo : 0 ≤ q
  hi : q ≤ a.p

variable {a : ContrastRatio}

def loaded (s : Link a) : Energy Branch where
  form := LinearMap.mk₂ ℝ (fun x y =>
    a.p*x.1*y.1 + (a.p+shunt a)*x.2*y.2 - s.q*(x.1*y.2+x.2*y.1))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,z⟩ hn
    simp only [LinearMap.mk₂_apply]
    by_cases hz : z = 0
    · subst z
      have hx : x ≠ 0 := fun he => hn (by rw [he]; rfl)
      linarith only [mul_pos (ratio_pos a) (sq_pos_of_ne_zero hx)]
    have hs := mul_nonneg (sub_nonneg.mpr s.hi) (add_nonneg (sq_nonneg x) (sq_nonneg z))
    linarith only [hs,mul_pos (shunt_pos a) (sq_pos_of_ne_zero hz),
      mul_nonneg s.lo (sq_nonneg (x-z))]

def jointPivot (a : ContrastRatio) := a.p+2*shunt a

theorem pivot_pos (a : ContrastRatio) : 0 < jointPivot a := by
  unfold jointPivot
  linarith only [ratio_pos a,shunt_pos a]

def reducedLink (s : Link a) := a.p-s.q^2/jointPivot a

theorem reduced_pos (s : Link a) : 0 < reducedLink s := by
  apply sub_pos.mpr
  apply (div_lt_iff₀ (pivot_pos a)).mpr
  unfold jointPivot
  linarith only [mul_self_le_mul_self s.lo s.hi,mul_pos (ratio_pos a) (shunt_pos a)]

def linkSplit (s : Link a) (x : ℝ) : Branch :=
  (x/(reducedLink s+1),s.q*(x/(reducedLink s+1))/jointPivot a)

theorem link_solution (s : Link a) (x : ℝ) :
    splitTrace (loaded s) (soft a) (x,0) = linkSplit s x := by
  apply form_unique (combined (loaded s) (soft a))
  rintro ⟨y,z⟩
  refine (split_test _ _ _ _).trans ?_
  let u := x/(reducedLink s+1)
  let v := s.q*u/jointPivot a
  have hv : jointPivot a*v = s.q*u := mul_div_cancel₀ _ (pivot_pos a).ne'
  have hu : (reducedLink s+1)*u = x := mul_div_cancel₀ _ (add_pos (reduced_pos s) zero_lt_one).ne'
  have hq : s.q^2/jointPivot a*u = s.q*v := by
    unfold v
    ring
  unfold jointPivot at hv
  unfold reducedLink at hu
  change x*y + shunt a*0*z = a.p*u*y + (a.p+shunt a)*v*z - s.q*(u*z+v*y) +
    (u*y + shunt a*v*z)
  have h : (a.p+1)*u - s.q*v = x := by linarith only [hu,hq]
  linarith only [congrArg (fun t => t*y) h,congrArg (fun t => t*z) hv]

theorem parallel_work (A B : Energy Branch) (d : Branch) :
    parallelValue A B d = B.form d (d-splitTrace A B d) := by
  let v := splitTrace A B d
  have h := split_test A B d v
  change A.form v v + B.form (v-d) (v-d) = B.form d (d-v)
  simp only [map_sub, LinearMap.sub_apply, B.sym v d]
  linarith only [h]

def linkMass (s : Link a) := reducedLink s / (reducedLink s+1)

theorem link_mass_pos (s : Link a) : 0 < linkMass s :=
  div_pos (reduced_pos s) (add_pos (reduced_pos s) zero_lt_one)

theorem link_parallel (s : Link a) (x : ℝ) :
    parallelValue (loaded s) (soft a) (x,0) = linkMass s*x^2 := by
  rw [parallel_work,link_solution]
  have hp := add_pos (reduced_pos s) zero_lt_one
  simp [linkSplit,soft,linkMass]
  field_simp
  ring

def height (s : Link a) := a.p / ((a.p+1)*linkMass s)

theorem height_pos (s : Link a) : 0 < height s :=
  div_pos (ratio_pos a) (mul_pos (add_pos (ratio_pos a) zero_lt_one) (link_mass_pos s))

theorem link_gain (s : Link a) (t : ℝ) :
    linkMass s * (height s*gain a.p 1 t) = a.p*(1-t)^2+t^2 := by
  have hp := ratio_pos a
  have hq := add_pos hp zero_lt_one
  have hm := link_mass_pos s
  unfold height gain
  field_simp
  ring

end IndependentLinks

section LinkSpectrum

variable {a : ContrastRatio}

def leftLinks (s : Link a) := directPair (loaded s) (soft a)
def rightLinks (r : Link a) := directPair (soft a) (loaded r)

theorem link_blocks (s r : Link a) :
    CrossedBlocks a (leftLinks s) (rightLinks r) := by
  intro x y u v
  simp [dualAxis,leftLinks,rightLinks,directPair,loaded,soft]

theorem fixed_observation (s r u v : Link a) :
    (blocks (leftLinks s), blocks (rightLinks r)) =
    (blocks (leftLinks u), blocks (rightLinks v)) := by
  simp [blocks,dualAxis,primalAxis,leftLinks,rightLinks,directPair,loaded,soft]

theorem link_denominator (s r : Link a) (x y : ℝ) :
    parallelValue (leftLinks s) (rightLinks r) (dualAxis x y) =
      linkMass s*x^2 + linkMass r*y^2 := by
  rw [leftLinks,rightLinks,dualAxis,direct_parallel,branch_exchange (soft a),link_parallel,
    link_parallel]

def linkPeak (s r : Link a) (t : ℝ) := max (height s*gain a.p 1 t) (height r*gain a.p 1 (1-t))

theorem link_numerator (s r : Link a) (t x y : ℝ) :
    jumpCost (leftLinks s) (rightLinks r) (dualAxis x y) t =
      linkMass s*(height s*gain a.p 1 t)*x^2 +
      linkMass r*(height r*gain a.p 1 (1-t))*y^2 := by
  rw [jumpCost,(link_blocks s r x y x y).1,(link_blocks s r x y x y).2,link_gain,link_gain]
  ring

theorem link_criterion (s r : Link a) (t c : ℝ) :
    JumpBound twinJump (leftLinks s) (rightLinks r) t c ↔ linkPeak s r t ≤ c := by
  rw [linkPeak,max_le_iff]
  constructor
  · intro h
    have h1 := h _ (twin_member 1 0)
    have h2 := h _ (twin_member 0 1)
    rw [link_numerator,link_denominator] at h1 h2
    exact ⟨le_of_mul_le_mul_left (by linarith only [h1]) (link_mass_pos s),
      le_of_mul_le_mul_left (by linarith only [h2]) (link_mass_pos r)⟩
  · rintro ⟨h1,h2⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩ ⟨hz,hw⟩
    change z = 0 at hz
    change w = 0 at hw
    subst z w
    change jumpCost _ _ (dualAxis x y) _ ≤ c * parallelValue _ _ (dualAxis x y)
    rw [link_numerator,link_denominator]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg (link_mass_pos s).le (sq_nonneg x)),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (link_mass_pos r).le (sq_nonneg y))]

theorem link_spectrum (s r : Link a) (t : ℝ) :
    TopMode twinJump (leftLinks s) (rightLinks r) t (linkPeak s r t) := by
  obtain ⟨c,top,h⟩ := peak_spectrum twin_active twin_proper (leftLinks s) (rightLinks r) t
  have h1 := (link_criterion s r t c).mp h
  have h2 := (spectrum_iff_jumps twin_active twin_proper).mpr
    ((link_criterion s r t _).mpr le_rfl) c top.1
  exact (le_antisymm h2 h1) ▸ top

theorem half_peak (s r : Link a) :
    linkPeak s r (1/2) = price a * max (height s) (height r) := by
  have h := price_identity a (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  have e : gain a.p 1 (1/2) = price a := by linarith only [h]
  rw [linkPeak, show (1:ℝ)-1/2 = 1/2 by norm_num,e,mul_comm (height s),mul_comm (height r)]
  exact (mul_max_of_nonneg _ _ (price_pos a).le).symm

theorem link_deluxe (s r : Link a) :
    FaceTop twinJump (leftLinks s) (rightLinks r)
      (deluxe twinJump (leftLinks s) (rightLinks r)) (max (height s) (height r)) := by
  obtain ⟨c,hc,he⟩ := completion_invariant (link_blocks s r)
  have h := he.unique (link_spectrum s r (1/2))
  rw [half_peak] at h
  exact (mul_left_cancel₀ (price_pos a).ne' h) ▸ hc

theorem equal_link_minimum (s : Link a) :
    IsLeast {c | ∃ t, TopMode twinJump (leftLinks s) (rightLinks s) t c}
      (price a*height s) := by
  have h := link_spectrum s s (1/2)
  rw [half_peak,max_self] at h
  refine ⟨⟨_,h⟩,?_⟩
  rintro c ⟨t,ht⟩
  rw [← (link_spectrum s s t).unique ht,linkPeak,mul_comm,← mul_max_of_nonneg _ _ (height_pos s).le]
  apply mul_le_mul_of_nonneg_left _ (height_pos s).le
  exact (le_mul_of_one_le_right (price_pos a).le
    (le_add_of_nonneg_right (sq_nonneg (2*t-1)))).trans (price_lower a t)

theorem equal_link_gap (s : Link a) :
    FaceTop twinJump (leftLinks s) (rightLinks s)
      (deluxe twinJump (leftLinks s) (rightLinks s)) (height s) ∧
    IsLeast {c | ∃ t, TopMode twinJump (leftLinks s) (rightLinks s) t c}
      (price a*height s) :=
  ⟨by simpa only [max_self] using link_deluxe s s,equal_link_minimum s⟩

def middle : Link ⟨4,by norm_num⟩ := ⟨2,by norm_num,by norm_num⟩

theorem middle_example :
    FaceTop twinJump (leftLinks middle) (rightLinks middle)
      (deluxe twinJump (leftLinks middle) (rightLinks middle)) (17/16) ∧
    IsLeast {c | ∃ t, TopMode twinJump (leftLinks middle) (rightLinks middle) t c}
      (425/256) := by
  have h := equal_link_gap middle
  rw [show height middle = 17/16 by norm_num [height,linkMass,reducedLink,jointPivot,shunt,middle],
    show price ⟨4,by norm_num⟩ * (17/16) = 425/256 by norm_num [price]] at h
  exact h

end LinkSpectrum

section LinkChoice

variable {a : ContrastRatio}

def imbalance (s r : Link a) := a.p*height s - height r

def isolated (a : ContrastRatio) := a.p/(a.p+1)

def crossing (s r : Link a) :=
  let z := Real.sqrt (imbalance s r / imbalance r s)
  z/(1+z)

def linkChoice (s r : Link a) :=
  if a.p^2*imbalance r s ≤ imbalance s r then isolated a
  else if a.p^2*imbalance s r ≤ imbalance r s then 1-isolated a
  else crossing s r

theorem cost_difference (s r : Link a) (t : ℝ) :
    a.p*(height s*gain a.p 1 t - height r*gain a.p 1 (1-t)) =
    (a.p+1)*(imbalance s r*(1-t)^2 - imbalance r s*t^2) := by
  have hp := ratio_pos a
  unfold gain imbalance
  field_simp
  ring

theorem isolated_cost (s r : Link a) (h : a.p^2*imbalance r s ≤ imbalance s r) :
    linkPeak s r (isolated a) = height s := by
  have hp := ratio_pos a
  have hq := add_pos hp zero_lt_one
  have hm : imbalance r s*(isolated a)^2 ≤ imbalance s r*(1-isolated a)^2 := by
    unfold isolated
    field_simp
    linarith only [h]
  have hg : height r*gain a.p 1 (1-isolated a) ≤ height s*gain a.p 1 (isolated a) := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hp
    rw [cost_difference]
    exact mul_nonneg hq.le (sub_nonneg.mpr hm)
  rw [linkPeak,max_eq_left hg,isolated,(exact_weight hp zero_lt_one _).mpr rfl,mul_one]

theorem isolated_min (s r : Link a) (h : a.p^2*imbalance r s ≤ imbalance s r)
    (t : ℝ) (ht : t ≠ isolated a) : linkPeak s r (isolated a) < linkPeak s r t := by
  rw [isolated_cost s r h]
  have hne : gain a.p 1 t ≠ 1 := fun e => ht ((exact_weight (ratio_pos a) zero_lt_one t).mp e)
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (height_pos s)
    (lt_of_le_of_ne (gain_ge (ratio_pos a) zero_lt_one t) (Ne.symm hne))) (le_max_left _ _)

theorem imbalance_pos (s r : Link a) (h : imbalance r s < a.p^2*imbalance s r) :
    0 < imbalance s r := by
  have he : 0 ≤ imbalance s r + imbalance r s := by
    unfold imbalance
    linarith only [mul_nonneg (sub_nonneg.mpr a.one) (add_pos (height_pos s) (height_pos r)).le]
  by_contra! hn
  linarith only [h,he,hn,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a.p) hn]

theorem crossing_data (s r : Link a) (h : imbalance s r < a.p^2*imbalance r s)
    (g : imbalance r s < a.p^2*imbalance s r) :
    (a.p+1)*crossing s r ≤ a.p ∧ (a.p+1)*(1-crossing s r) ≤ a.p ∧
    height s*gain a.p 1 (crossing s r) = height r*gain a.p 1 (1-crossing s r) := by
  let z := Real.sqrt (imbalance s r / imbalance r s)
  have hu := imbalance_pos s r g
  have hv := imbalance_pos r s h
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hu hv)
  have hq : 0 < 1+z := add_pos zero_lt_one hz
  have he : z^2*imbalance r s = imbalance s r :=
    (eq_div_iff hv.ne').mp (Real.sq_sqrt (div_pos hu hv).le)
  have hp := ratio_pos a
  have h1 : z < a.p := by
    have k : z^2 < a.p^2 := lt_of_mul_lt_mul_right (by rw [he]; exact h) hv.le
    nlinarith only [k,hp]
  have h2 : 1 < a.p*z := by
    have k : 1 < (a.p*z)^2 := by
      apply lt_of_mul_lt_mul_right _ hv.le
      rw [one_mul,mul_pow,mul_assoc,he]
      exact g
    nlinarith only [k,mul_pos hp hz]
  change (a.p+1)*(z/(1+z)) ≤ a.p ∧ (a.p+1)*(1-z/(1+z)) ≤ a.p ∧ _
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [h1]
  · field_simp
    linarith only [h2]
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ hp.ne'
    rw [cost_difference,mul_zero]
    apply mul_eq_zero_of_right
    change imbalance s r*(1-z/(1+z))^2 - imbalance r s*(z/(1+z))^2 = 0
    field_simp
    linarith only [he]

end LinkChoice

section LinkOptimum

variable {a : ContrastRatio}

theorem crossing_min (s r : Link a) (h : imbalance s r < a.p^2*imbalance r s)
    (g : imbalance r s < a.p^2*imbalance s r) (t : ℝ) (ht : t ≠ crossing s r) :
    linkPeak s r (crossing s r) < linkPeak s r t := by
  obtain ⟨hl,hr,eq⟩ := crossing_data s r h g
  rcases lt_or_gt_of_ne ht with h1|h1
  · rw [linkPeak,← eq,max_self]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (gain_fall (ratio_pos a) hl h1)
      (height_pos s)) (le_max_left _ _)
  · rw [linkPeak,eq,max_self]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (gain_fall (ratio_pos a) hr (sub_lt_sub_left h1 1)) (height_pos r)) (le_max_right _ _)

theorem reflect_peak (s r : Link a) (t : ℝ) : linkPeak s r t = linkPeak r s (1-t) := by
  rw [linkPeak,linkPeak,sub_sub_cancel,max_comm]

theorem unique_link_choice (s r : Link a) (t : ℝ) (ht : t ≠ linkChoice s r) :
    linkPeak s r (linkChoice s r) < linkPeak s r t := by
  by_cases h : a.p^2*imbalance r s ≤ imbalance s r
  · rw [linkChoice,ite_eq_left h] at ht ⊢
    exact isolated_min s r h t ht
  by_cases g : a.p^2*imbalance s r ≤ imbalance r s
  · rw [linkChoice,ite_eq_right h,ite_eq_left g] at ht ⊢
    rw [reflect_peak,sub_sub_cancel,reflect_peak s r t]
    exact isolated_min r s g (1-t) (by intro he; apply ht; linarith only [he])
  · rw [linkChoice,ite_eq_right h,ite_eq_right g] at ht ⊢
    exact crossing_min s r (lt_of_not_ge h) (lt_of_not_ge g) t ht

/-- The piecewise formula uniquely minimizes the condition number over all real weights. -/
theorem optimal_links (s r : Link a) :
    ∃ c, TopMode twinJump (leftLinks s) (rightLinks r) (linkChoice s r) c ∧
    ∀ t b, TopMode twinJump (leftLinks s) (rightLinks r) t b →
      c ≤ b ∧ (c = b ↔ t = linkChoice s r) := by
  refine ⟨_,link_spectrum s r (linkChoice s r),?_⟩
  intro t b hb
  rw [← (link_spectrum s r t).unique hb]
  by_cases h : t = linkChoice s r
  · subst t
    simp
  · have hlt := unique_link_choice s r t h
    exact ⟨hlt.le,iff_of_false hlt.ne h⟩

end LinkOptimum

section TwoWeights

def partA (x y z : ℝ) :=
  (x^2+y^2)/2 - x*y/2 - 2*z*(x+y) + 14*z^2

def partB (x y z : ℝ) :=
  (x^2+y^2)/2 + x*y/2 + 2*z*(x+y) + 14*z^2

def jointMin (x y : ℝ) := (17*(x^2+y^2)-8*x*y)/112

def diagCost (s t x y : ℝ) :=
  partA (s*x) (t*y) 0 + partB (s*x-x) (t*y-y) 0

theorem parts_definite (x y z : ℝ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < partA x y z ∧ 0 < partB x y z := by
  have hx : 0 < (x+y)^2 + (x-y)^2 + z^2 := by
    rcases h with h|h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg y,sq_nonneg z]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg z]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg y]
  unfold partA partB
  constructor
  · nlinarith [sq_nonneg (2*(x+y)-24*z),sq_nonneg (x-y),sq_nonneg z]
  · nlinarith [sq_nonneg (2*(x+y)+24*z),sq_nonneg (x-y),sq_nonneg z,sq_nonneg (x+y)]

theorem jointMin_pos (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < jointMin x y := by
  unfold jointMin
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (x-y),sq_nonneg y]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (x-y),sq_nonneg x]

theorem jointMin_split (x y u v z : ℝ) :
    partA u v z + partB (u-x) (v-y) z =
    jointMin x y + (u-x/2-y/4)^2 + (v-y/2-x/4)^2 + 28*(z-(x+y)/28)^2 := by
  unfold partA partB jointMin
  ring

theorem jointMin_least (x y : ℝ) :
    IsLeast {c | ∃ u v z, partA u v z + partB (u-x) (v-y) z = c} (jointMin x y) := by
  constructor
  · refine ⟨x/2+y/4,y/2+x/4,(x+y)/28,?_⟩
    rw [jointMin_split]
    ring
  · rintro c ⟨u,v,z,rfl⟩
    rw [jointMin_split]
    nlinarith [sq_nonneg (u-x/2-y/4),sq_nonneg (v-y/2-x/4),sq_nonneg (z-(x+y)/28)]

theorem diagCost_formula (s t x y : ℝ) :
    diagCost s t x y = 3/16*(x^2+y^2) + (s*x-x/2-y/4)^2 + (t*y-y/2-x/4)^2 := by
  unfold diagCost
  rw [jointMin_split]
  unfold jointMin
  ring

def DiagonalBound (s t c : ℝ) : Prop :=
  ∀ x y, diagCost s t x y ≤ c * jointMin x y

def DirectionalBound (c : ℝ) : Prop :=
  ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ s t, c * jointMin x y ≤ diagCost s t x y

theorem all_active (x y : ℝ) :
    diagCost (5/8) (5/8) x y = 7/4 * jointMin x y := by
  rw [diagCost_formula]
  unfold jointMin
  ring

theorem mix_identity (s t : ℝ) :
    3*diagCost s t 1 1 + diagCost s t 1 (-1) =
    60/32 + 4*((s-5/8)^2+(t-5/8)^2) := by
  rw [diagCost_formula,diagCost_formula]
  ring

theorem mix_lower {s t c : ℝ} (h : DiagonalBound s t c) :
    7/4 + 56/15*((s-5/8)^2+(t-5/8)^2) ≤ c := by
  have a := h 1 1
  have b := h 1 (-1)
  unfold jointMin at a b
  linarith [mix_identity s t]

theorem fixed_pair_minimum :
    IsLeast {c | ∃ s t, DiagonalBound s t c} (7/4) ∧
    ∀ s t, DiagonalBound s t (7/4) → s = 5/8 ∧ t = 5/8 := by
  constructor
  · constructor
    · exact ⟨5/8,5/8,fun x y => (all_active x y).le⟩
    · rintro c ⟨s,t,h⟩
      nlinarith [mix_lower h,sq_nonneg (s-5/8),sq_nonneg (t-5/8)]
  · intro s t h
    have m := mix_lower h
    constructor
    · by_contra hs
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs),sq_nonneg (t-5/8)]
    · by_contra ht
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht),sq_nonneg (s-5/8)]

theorem tailor_pair (x y : ℝ) :
    ∃ s t, diagCost s t x y ≤ 28/17 * jointMin x y := by
  by_cases hx : x = 0
  · refine ⟨1/2,1/2,?_⟩
    rw [diagCost_formula,hx]
    unfold jointMin
    exact le_of_eq (by ring)
  by_cases hy : y = 0
  · refine ⟨1/2,1/2,?_⟩
    rw [diagCost_formula,hy]
    unfold jointMin
    exact le_of_eq (by ring)
  refine ⟨(x/2+y/4)/x,(y/2+x/4)/y,?_⟩
  rw [diagCost_formula,div_mul_cancel₀ _ hx,div_mul_cancel₀ _ hy]
  unfold jointMin
  nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

theorem single_test_maximum :
    IsGreatest {c | DirectionalBound c} (28/17) := by
  constructor
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    intro s t
    rw [diagCost_formula]
    unfold jointMin
    nlinarith [sq_nonneg (s-1/2)]
  · rintro c ⟨x,y,h,g⟩
    obtain ⟨s,t,ht⟩ := tailor_pair x y
    exact le_of_mul_le_mul_right ((g s t).trans ht) (jointMin_pos x y h)

theorem two_weight_gap :
    IsLeast {c | ∃ s t, DiagonalBound s t c} (7/4) ∧
    IsGreatest {c | DirectionalBound c} (28/17) ∧
    ∀ c b, DirectionalBound c → (∃ s t, DiagonalBound s t b) → c < b := by
  refine ⟨fixed_pair_minimum.1,single_test_maximum,?_⟩
  intro c b hc hb
  exact lt_of_le_of_lt (single_test_maximum.2 hc)
    (lt_of_lt_of_le (by norm_num) (fixed_pair_minimum.1.2 hb))

/-! Closed intervals for the two diagonal corrections.
    The half-width is h. Multiplying offsets by four gives the radius a = 4h. -/

def inWindow (h s : ℝ) : Prop := 1/2-h ≤ s ∧ s ≤ 1/2+h

def fixedWindow (h c : ℝ) : Prop :=
  ∃ s t, inWindow h s ∧ inWindow h t ∧ DiagonalBound s t c

def windowTest (h c x y : ℝ) : Prop :=
  (x ≠ 0 ∨ y ≠ 0) ∧ ∀ s t, inWindow h s → inWindow h t →
    c * jointMin x y ≤ diagCost s t x y

def fittedWindow (h c : ℝ) : Prop := ∃ x y, windowTest h c x y

theorem window_order {h c b : ℝ} (hc : fittedWindow h c) (hb : fixedWindow h b) :
    c ≤ b := by
  obtain ⟨x,y,hne,hl⟩ := hc
  obtain ⟨s,t,hs,ht,hu⟩ := hb
  exact le_of_mul_le_mul_right ((hl s t hs ht).trans (hu x y)) (jointMin_pos x y hne)

theorem window_mono {h k s : ℝ} (hl : h ≤ k) (hs : inWindow h s) : inWindow k s := by
  unfold inWindow at *
  constructor <;> linarith [hs.1,hs.2]

theorem fixed_window_mono {h k c : ℝ} (hk : h ≤ k) (hc : fixedWindow h c) :
    fixedWindow k c := by
  obtain ⟨s,t,hs,ht,H⟩ := hc
  exact ⟨s,t,window_mono hk hs,window_mono hk ht,H⟩

theorem test_window_antitone {h k c x y : ℝ} (hk : h ≤ k) (H : windowTest k c x y) :
    windowTest h c x y :=
  ⟨H.1,fun s t hs ht => H.2 s t (window_mono hk hs) (window_mono hk ht)⟩

theorem window_iff {h s : ℝ} : inWindow h s ↔ |4*s-2| ≤ 4*h := by
  rw [abs_le]
  unfold inWindow
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

/-- The scalar residual after projection onto a closed symmetric interval. -/
def clipped (a x y : ℝ) : ℝ := max 0 (y-a*x)

theorem clip_lower {a u : ℝ} (hu : |u| ≤ a) (x y : ℝ) :
    clipped a |x| |y| ^ 2 ≤ (u*x-y)^2 := by
  have hl : |u*x| ≤ a*|x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg x)
  have hm := abs_sub_abs_le_abs_sub y (u*x)
  rw [abs_sub_comm y] at hm
  have hn : clipped a |x| |y| ≤ |u*x-y| := max_le (abs_nonneg _) (by linarith)
  exact (sq_le_sq.mpr (by rwa [abs_of_nonneg (show 0 ≤ clipped a |x| |y| from le_max_left _ _)]))

theorem clip_nonnegative {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ u : ℝ, |u| ≤ a ∧ (u*x-y)^2 = clipped a x y ^ 2 := by
  unfold clipped
  rcases le_or_gt (a*x) y with h|h
  · refine ⟨a,by rw [abs_of_nonneg ha],?_⟩
    rw [max_eq_right (sub_nonneg.mpr h)]
    ring
  · have xp : 0 < x := lt_of_le_of_ne hx (by
      rintro rfl
      rw [mul_zero] at h
      exact (not_lt_of_ge hy) h)
    refine ⟨y/x,?_,?_⟩
    · rw [abs_of_nonneg (div_nonneg hy hx)]
      exact (div_le_iff₀ xp).mpr h.le
    · rw [max_eq_left (sub_nonpos.mpr h.le),div_mul_cancel₀ _ xp.ne',sub_self]

theorem clip_attained {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    ∃ u : ℝ, |u| ≤ a ∧ (u*x-y)^2 = clipped a |x| |y| ^ 2 := by
  obtain ⟨u,hu,e⟩ := clip_nonnegative ha (abs_nonneg x) (abs_nonneg y)
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy] at e
    exact ⟨u,hu,by rwa [abs_of_nonneg hx,abs_of_nonneg hy]⟩
  · rw [abs_of_nonneg hx,abs_of_nonpos hy] at e
    refine ⟨-u,by rwa [abs_neg],?_⟩
    rw [abs_of_nonneg hx,abs_of_nonpos hy,← e]
    ring
  · rw [abs_of_nonpos hx,abs_of_nonneg hy] at e
    refine ⟨-u,by rwa [abs_neg],?_⟩
    rw [abs_of_nonpos hx,abs_of_nonneg hy,← e]
    ring
  · rw [abs_of_nonpos hx,abs_of_nonpos hy] at e
    refine ⟨u,hu,?_⟩
    rw [abs_of_nonpos hx,abs_of_nonpos hy,← e]
    ring

def fitEnergy (a x y : ℝ) : ℝ :=
  21*(x^2+y^2)+7*(clipped a x y ^ 2+clipped a y x ^ 2)

def faceDen (x y : ℝ) : ℝ := 17*(x^2+y^2)-8*x*y

theorem scaled_diagonal (s t x y : ℝ) :
    112*diagCost s t x y =
    21*(x^2+y^2)+7*(((4*s-2)*x-y)^2+((4*t-2)*y-x)^2) := by
  rw [diagCost_formula]
  ring

theorem fit_lower {h s t : ℝ} (hs : inWindow h s) (ht : inWindow h t) (x y : ℝ) :
    fitEnergy (4*h) |x| |y| ≤ 112*diagCost s t x y := by
  unfold fitEnergy
  rw [scaled_diagonal,sq_abs,sq_abs]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (clip_lower (window_iff.mp hs) x y)
      (clip_lower (window_iff.mp ht) y x)) (by norm_num))

theorem fit_attained {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) :
    ∃ s t, inWindow h s ∧ inWindow h t ∧
      112*diagCost s t x y = fitEnergy (4*h) |x| |y| := by
  obtain ⟨u,hu,hx⟩ := clip_attained (show 0 ≤ 4*h by linarith) x y
  obtain ⟨v,hv,hy⟩ := clip_attained (show 0 ≤ 4*h by linarith) y x
  refine ⟨(u+2)/4,(v+2)/4,window_iff.mpr ?_,window_iff.mpr ?_,?_⟩
  · rwa [show 4*((u+2)/4)-2 = u by ring]
  · rwa [show 4*((v+2)/4)-2 = v by ring]
  unfold fitEnergy
  rw [scaled_diagonal,sq_abs,sq_abs,show 4*((u+2)/4)-2 = u by ring,
    show 4*((v+2)/4)-2 = v by ring,hx,hy]

theorem test_iff_fit {h c x y : ℝ} (hh : 0 ≤ h) :
    windowTest h c x y ↔ (x ≠ 0 ∨ y ≠ 0) ∧
      c * faceDen x y ≤ fitEnergy (4*h) |x| |y| := by
  have he : faceDen x y = 112*jointMin x y := by unfold faceDen jointMin; ring
  constructor
  · rintro ⟨hn,hl⟩
    obtain ⟨s,t,hs,ht,eq⟩ := fit_attained hh x y
    refine ⟨hn,?_⟩
    rw [he,← eq]
    linarith [hl s t hs ht]
  · rintro ⟨hn,hl⟩
    refine ⟨hn,fun s t hs ht => ?_⟩
    rw [he] at hl
    linarith [fit_lower hs ht x y]

/-- Sort absolute coordinates but retain their relative sign in the denominator. -/
def jumpRatio (x y : ℝ) : ℝ := min |x| |y| / max |x| |y|

theorem jump_scale {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) : 0 < max |x| |y| := by
  rcases hn with hx|hy
  · exact lt_of_lt_of_le (abs_pos.mpr hx) (le_max_left _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr hy) (le_max_right _ _)

theorem jump_range {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) :
    jumpRatio x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := jump_scale hn
  refine ⟨div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hm.le,?_⟩
  unfold jumpRatio
  rw [div_le_iff₀ hm,one_mul]
  exact (min_le_left _ _).trans (le_max_left _ _)

theorem faceDen_positive (r : ℝ) : 0 < faceDen 1 r := by
  unfold faceDen
  nlinarith [sq_nonneg (1-r)]

theorem fit_scale (a x y k : ℝ) (hk : 0 ≤ k) :
    fitEnergy a (k*x) (k*y) = k^2 * fitEnergy a x y := by
  have step (u v : ℝ) : clipped a (k*u) (k*v) = k*clipped a u v := by
    unfold clipped
    rw [mul_max_of_nonneg _ _ hk,mul_zero,show k*v-a*(k*u)=k*(v-a*u) by ring]
  unfold fitEnergy
  rw [step,step]
  ring

theorem fit_sort (a x y : ℝ) :
    fitEnergy a (max x y) (min x y) = fitEnergy a x y ∧
    faceDen (max x y) (min x y) = faceDen x y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    unfold fitEnergy faceDen
    constructor <;> ring
  · rw [max_eq_left h,min_eq_right h]
    exact ⟨rfl,rfl⟩

theorem jump_fold {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) (a : ℝ) :
    fitEnergy a |x| |y| = (max |x| |y|)^2 * fitEnergy a 1 (jumpRatio x y) ∧
    faceDen x y = (max |x| |y|)^2 * faceDen 1 (jumpRatio x y) + 8*(|x*y|-x*y) := by
  have hm := jump_scale hn
  have e : max |x| |y| * jumpRatio x y = min |x| |y| := by
    unfold jumpRatio
    exact mul_div_cancel₀ _ hm.ne'
  have es := fit_sort a |x| |y|
  constructor
  · rw [← fit_scale a 1 _ _ hm.le,mul_one,e,es.1]
  · have hd : (max |x| |y|)^2 * faceDen 1 (jumpRatio x y) =
        faceDen (max |x| |y|) (max |x| |y| * jumpRatio x y) := by unfold faceDen; ring
    rw [hd,e,es.2,abs_mul]
    unfold faceDen
    rw [sq_abs,sq_abs]
    ring

/-- A normalized upper bound and an attaining ratio suffice for all signed jumps. -/
def ratioPeak (a c : ℝ) : Prop :=
  (∀ r ∈ Set.Icc (0 : ℝ) 1, fitEnergy a 1 r ≤ c * faceDen 1 r) ∧
    ∃ r ∈ Set.Icc (0 : ℝ) 1, fitEnergy a 1 r = c * faceDen 1 r

theorem fit_signed {a c x y : ℝ} (hc : 0 < c) (h : ratioPeak a c)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    fitEnergy a |x| |y| ≤ c * faceDen x y := by
  obtain ⟨e,g⟩ := jump_fold hn a
  rw [e,g,mul_add,← mul_assoc c, mul_comm c ((max |x| |y|)^2),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.1 _ (jump_range hn)) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg hc.le (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (le_abs_self _)))))

theorem peak_greatest {h c : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hp : ratioPeak (4*h) c) :
    IsGreatest {b | fittedWindow h b} c := by
  constructor
  · obtain ⟨r,hr,e⟩ := hp.2
    refine ⟨1,r,(test_iff_fit hh).mpr ⟨Or.inl one_ne_zero,?_⟩⟩
    rw [abs_one,abs_of_nonneg hr.1,e]
  · rintro b ⟨x,y,hb⟩
    obtain ⟨hn,hl⟩ := (test_iff_fit hh).mp hb
    have hd : 0 < faceDen x y := by
      rw [show faceDen x y = 112*jointMin x y by unfold faceDen jointMin; ring]
      exact mul_pos (by norm_num) (jointMin_pos x y hn)
    exact le_of_mul_le_mul_right (hl.trans (fit_signed hc hp hn)) hd

theorem peak_directions {h c x y : ℝ} (hh : 0 ≤ h) (hc : 0 < c)
    (hp : ratioPeak (4*h) c) (hn : x ≠ 0 ∨ y ≠ 0) :
    windowTest h c x y ↔ 0 ≤ x*y ∧
      fitEnergy (4*h) 1 (jumpRatio x y) = c*faceDen 1 (jumpRatio x y) := by
  obtain ⟨e,g⟩ := jump_fold hn (4*h)
  have q := sq_pos_of_pos (jump_scale hn)
  rw [test_iff_fit hh,e,g]
  constructor
  · rintro ⟨_,hl⟩
    have hu := mul_le_mul_of_nonneg_left (hp.1 _ (jump_range hn)) q.le
    have hs : 0 ≤ x*y := by
      by_contra! hn'
      have ht : 0 < c*(|x*y|-x*y) :=
        mul_pos hc (sub_pos.mpr (lt_of_lt_of_le hn' (abs_nonneg _)))
      linarith only [hl,hu,ht]
    rw [abs_of_nonneg hs] at hl
    refine ⟨hs,le_antisymm (hp.1 _ (jump_range hn)) ?_⟩
    apply le_of_mul_le_mul_left _ q
    linarith only [hl]
  · rintro ⟨hs,eq⟩
    refine ⟨hn,?_⟩
    rw [abs_of_nonneg hs,eq]
    exact le_of_eq (by ring)

/-- Below the first threshold the optimal fixed pair is controlled by equal jumps. -/
def endValue (a : ℝ) : ℝ := 7*(3+(1-a)^2)/13

def fixedValue (h : ℝ) : ℝ := if h ≤ 1/8 then endValue (4*h) else 7/4

def bestEntry (h : ℝ) : ℝ := 1/2+min h (1/8)

theorem end_slack (a x y : ℝ) :
    endValue a * faceDen x y - 112*diagCost (1/2+a/4) (1/2+a/4) x y =
      14*(8-a)*(1-2*a)/13 * (x-y)^2 := by
  rw [scaled_diagonal]
  unfold endValue faceDen
  ring

theorem endpoint_bound {h : ℝ} (hb : h ≤ 1/8) :
    DiagonalBound (1/2+h) (1/2+h) (endValue (4*h)) := by
  intro x y
  have e := end_slack (4*h) x y
  rw [show 1/2+4*h/4 = 1/2+h by ring] at e
  have g : 0 ≤ 14*(8-4*h)*(1-2*(4*h))/13*(x-y)^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (by linarith)) (by norm_num)
  unfold jointMin
  unfold faceDen at e
  linarith only [e,g]

theorem endpoint_test {h : ℝ} (ha : 0 ≤ h) (hb : h ≤ 1/8) :
    windowTest h (endValue (4*h)) 1 1 := by
  rw [test_iff_fit ha,abs_one]
  refine ⟨Or.inl one_ne_zero,?_⟩
  unfold endValue faceDen fitEnergy clipped
  rw [max_eq_right (show 0 ≤ 1-4*h*1 by linarith)]
  exact le_of_eq (by ring)

theorem endpoint_unique {h s t : ℝ} (hb : h ≤ 1/8)
    (hs : inWindow h s) (ht : inWindow h t) (hu : DiagonalBound s t (endValue (4*h))) :
    s = 1/2+h ∧ t = 1/2+h := by
  have hu' := hu 1 1
  rw [diagCost_formula] at hu'
  unfold jointMin endValue at hu'
  have hs' := mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 3/2-2*(1/2+h) by linarith)
  have ht' := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 3/2-2*(1/2+h) by linarith)
  have g : (s-(1/2+h))^2+(t-(1/2+h))^2 ≤ 0 := by linarith only [hu',hs',ht']
  constructor
  · by_contra e
    linarith only [g,sq_pos_of_ne_zero (sub_ne_zero.mpr e),sq_nonneg (t-(1/2+h))]
  · by_contra e
    linarith only [g,sq_pos_of_ne_zero (sub_ne_zero.mpr e),sq_nonneg (s-(1/2+h))]

theorem box_fixed_optimum {h : ℝ} (hh : 0 ≤ h) :
    IsLeast {b | fixedWindow h b} (fixedValue h) ∧
    inWindow h (bestEntry h) ∧ DiagonalBound (bestEntry h) (bestEntry h) (fixedValue h) ∧
    ∀ s t, inWindow h s → inWindow h t → DiagonalBound s t (fixedValue h) →
      s = bestEntry h ∧ t = bestEntry h := by
  rcases le_or_gt h (1/8) with hl|hl
  · rw [fixedValue,ite_eq_left hl,bestEntry,min_eq_left hl]
    have hin : inWindow h (1/2+h) := ⟨by linarith,le_rfl⟩
    have htest : fittedWindow h (endValue (4*h)) := ⟨1,1,endpoint_test hh hl⟩
    exact ⟨⟨⟨_,_,hin,hin,endpoint_bound hl⟩,fun _ hb => window_order htest hb⟩,
      hin,endpoint_bound hl,fun _ _ hs ht hu => endpoint_unique hl hs ht hu⟩
  · rw [fixedValue,ite_eq_right hl.not_ge,bestEntry,min_eq_right hl.le,show (1:ℝ)/2+1/8=5/8 by norm_num]
    have hin : inWindow h (5/8) := ⟨by linarith,by linarith⟩
    have hw : DiagonalBound (5/8) (5/8) (7/4) := fun x y => (all_active x y).le
    refine ⟨⟨⟨_,_,hin,hin,hw⟩,?_⟩,hin,hw,fun s t _ _ hu => fixed_pair_minimum.2 s t hu⟩
    rintro b ⟨s,t,_,_,hu⟩
    exact fixed_pair_minimum.1.2 ⟨s,t,hu⟩

theorem end_positive (a : ℝ) : 0 < endValue a := by
  unfold endValue
  nlinarith [sq_nonneg (1-a)]

theorem first_window_peak {h : ℝ} (hh : 0 ≤ h) (hb : h ≤ 1/8) :
    ratioPeak (4*h) (endValue (4*h)) := by
  have hin : inWindow h (1/2+h) := ⟨by linarith,le_rfl⟩
  have ub (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      fitEnergy (4*h) 1 r ≤ endValue (4*h)*faceDen 1 r := by
    have t := fit_lower hin hin 1 r
    rw [abs_one,abs_of_nonneg hr.1] at t
    have v := endpoint_bound hb 1 r
    unfold jointMin at v
    unfold faceDen
    linarith only [t,v]
  have low := ((test_iff_fit hh).mp (endpoint_test hh hb)).2
  rw [abs_one] at low
  exact ⟨ub,1,⟨zero_le_one,le_rfl⟩,le_antisymm (ub 1 ⟨zero_le_one,le_rfl⟩) low⟩

theorem first_unique_ratio {h r : ℝ} (hh : 0 ≤ h) (hb : h < 1/8)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    fitEnergy (4*h) 1 r = endValue (4*h)*faceDen 1 r ↔ r = 1 := by
  constructor
  · intro he
    by_contra hne
    have hin : inWindow h (1/2+h) := ⟨by linarith,le_rfl⟩
    have hl := fit_lower hin hin 1 r
    rw [abs_one,abs_of_nonneg hr.1,he] at hl
    have hv := end_slack (4*h) 1 r
    rw [show 1/2+4*h/4 = 1/2+h by ring] at hv
    have hp : 0 < 14*(8-4*h)*(1-2*(4*h))/13 := by
      exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by norm_num)
    linarith only [hl,hv,mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))]
  · rintro rfl
    have low := ((test_iff_fit hh).mp (endpoint_test hh hb.le)).2
    rw [abs_one] at low
    exact le_antisymm ((first_window_peak hh hb.le).1 _ hr) low

def innerArc (a r : ℝ) : ℝ := 7*(4-2*a*r+(3+a^2)*r^2)

def outerArc (a r : ℝ) : ℝ := innerArc a r + 7*(r-a)^2

theorem fit_two_arcs {a r : ℝ} (ha : a ≤ 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (r ≤ a → fitEnergy a 1 r = innerArc a r) ∧
    (a ≤ r → fitEnergy a 1 r = outerArc a r) := by
  have hp : 0 ≤ 1-a*r :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right ha hr.1).trans (by simpa using hr.2))
  unfold fitEnergy clipped
  rw [max_eq_right hp,mul_one]
  constructor
  · intro h
    rw [max_eq_left (sub_nonpos.mpr h)]
    unfold innerArc
    ring
  · intro h
    rw [max_eq_right (sub_nonneg.mpr h)]
    unfold outerArc innerArc
    ring

theorem arc_comparison (a r : ℝ) :
    outerArc a r * faceDen 1 a - outerArc a a * faceDen 1 r =
      28*(a-8)*(2*a-1)*(r-a)*(1-a*r) := by
  unfold outerArc innerArc faceDen
  ring

theorem outer_below {a r z : ℝ} (ha : 1/2 < a) (hb : a < 1)
    (hr : a < r) (hu : r ≤ 1) (hz : innerArc a a ≤ z*faceDen 1 a) :
    outerArc a r < z*faceDen 1 r := by
  have hp : 0 < 1-a*r := by
    have t := mul_le_mul_of_nonneg_left hu (show 0 ≤ a by linarith)
    linarith
  have ee := arc_comparison a r
  have eq : outerArc a a = innerArc a a := by unfold outerArc; ring
  rw [eq] at ee
  have hm : 28*(a-8)*(2*a-1)*(r-a)*(1-a*r) < 0 := by
    apply mul_neg_of_neg_of_pos _ hp
    apply mul_neg_of_neg_of_pos _ (sub_pos.mpr hr)
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  apply lt_of_mul_lt_mul_right _ (faceDen_positive a).le
  linarith only [ee,hm,mul_le_mul_of_nonneg_right hz (faceDen_positive r).le]

theorem tied_ratios {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    fitEnergy (4*(1/8)) 1 r = 7/4 * faceDen 1 r ↔ 1/2 ≤ r := by
  rw [show (4:ℝ)*(1/8) = 1/2 by norm_num]
  have he : outerArc (1/2) r = 7/4 * faceDen 1 r := by
    unfold outerArc innerArc faceDen
    ring
  have hg := fit_two_arcs (show (1:ℝ)/2 ≤ 1 by norm_num) hr
  rcases le_or_gt (1/2) r with h|h
  · exact iff_of_true ((hg.2 h).trans he) h
  · rw [hg.1 h.le]
    unfold outerArc at he
    exact iff_of_false (by
      intro hf
      linarith only [hf,he,sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)]) h.not_ge

theorem fit_antitone {a b : ℝ} (hab : a ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fitEnergy b x y ≤ fitEnergy a x y := by
  have step (u v : ℝ) (hu : 0 ≤ u) : clipped b u v ^ 2 ≤ clipped a u v ^ 2 := by
    have hl : clipped b u v ≤ clipped a u v :=
      max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right hab hu) v)
    exact pow_le_pow_left₀ (show 0 ≤ clipped b u v from le_max_left _ _) hl 2
  unfold fitEnergy
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (step x y hx) (step y x hy)) (by norm_num))

theorem zero_ratio {a : ℝ} (ha : 0 ≤ a) :
    fitEnergy a 1 0 = 28/17*faceDen 1 0 := by
  unfold fitEnergy clipped faceDen
  rw [mul_one,mul_zero,sub_zero,max_eq_left (sub_nonpos.mpr ha),
    max_eq_right (show (0:ℝ) ≤ 1 by norm_num)]
  norm_num

theorem axis_strict {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    fitEnergy (16/17) 1 r < 28/17 * faceDen 1 r := by
  have he (x : ℝ) (hx : 0 < x) : innerArc (16/17) x < 28/17 * faceDen 1 x := by
    unfold innerArc faceDen
    linarith only [sq_pos_of_pos hx]
  have e := fit_two_arcs (show (16:ℝ)/17 ≤ 1 by norm_num) (show r ∈ Set.Icc (0:ℝ) 1 from ⟨hr.le,hu⟩)
  rcases le_or_gt r (16/17) with h|h
  · rw [e.1 h]
    exact he r hr
  · rw [e.2 h.le]
    exact outer_below (by norm_num) (by norm_num) h hu (he _ (by norm_num)).le

theorem plateau_peak {a : ℝ} (ha : 16/17 ≤ a) :
    ratioPeak a (28/17) ∧
    ∀ r ∈ Set.Icc (0:ℝ) 1, fitEnergy a 1 r = 28/17 * faceDen 1 r ↔ r = 0 := by
  have ez := zero_ratio (show 0 ≤ a by linarith)
  have hs (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
      fitEnergy a 1 r < 28/17 * faceDen 1 r :=
    lt_of_le_of_lt (fit_antitone ha zero_le_one hr.le) (axis_strict hr hu)
  refine ⟨⟨?_,0,⟨le_rfl,zero_le_one⟩,ez⟩,?_⟩
  · intro r hr
    rcases hr.1.eq_or_lt with e|e
    · rw [← e,ez]
    exact (hs _ e hr.2).le
  · intro r hr
    constructor
    · intro he
      exact (hr.1.eq_or_lt.resolve_right fun h => (hs _ h hr.2).ne he).symm
    · rintro rfl
      exact ez

/-! A double root on the first arc. The contact equations distinguish the top
    generalized eigenvalue without differentiating a maximum. -/

def contactPolynomial (a r : ℝ) : ℝ :=
  (4-17*r)*(28-7*a*r)+((21+7*a^2)*r-7*a)*(17-4*r)

def curvature (a z : ℝ) : ℝ := 17*z-21-7*a^2

def touches (a z r : ℝ) : Prop :=
  0 < r ∧ r < a ∧ 0 < curvature a z ∧
    17*z-28 = (4*z-7*a)*r ∧ curvature a z * r = 4*z-7*a

def traceCoeff (a : ℝ) : ℝ := 119+17*a^2-8*a

def topArc (a : ℝ) : ℝ :=
  (traceCoeff a + Real.sqrt (traceCoeff a ^ 2 - 156*(84+21*a^2))) / 78

def peakComponent (a : ℝ) : ℝ := (4*topArc a-7*a)/curvature a (topArc a)

theorem contact_root {a : ℝ} (ha : 1/2 < a) (hb : a < 16/17) :
    ∃ r ∈ Set.Ioo (0 : ℝ) a, contactPolynomial a r = 0 := by
  have lo : 0 < contactPolynomial a 0 := by unfold contactPolynomial; linarith
  have hi : contactPolynomial a a < 0 := by
    rw [show contactPolynomial a a = -14*(8-a)*(1-a)*(a+1)*(2*a-1) by
      unfold contactPolynomial; ring]
    apply mul_neg_of_neg_of_pos _ (by linarith)
    apply mul_neg_of_neg_of_pos _ (by linarith)
    apply mul_neg_of_neg_of_pos _ (by linarith)
    linarith
  have hcont : Continuous (contactPolynomial a) := by unfold contactPolynomial; fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' (show 0 ≤ a by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (contactPolynomial a a) (contactPolynomial a 0)
      from ⟨hi.le,lo.le⟩)
  refine ⟨r,⟨?_,?_⟩,e⟩
  · exact hr.1.lt_of_ne (fun eq => lo.ne' (eq.symm ▸ e))
  · exact hr.2.lt_of_ne (fun eq => hi.ne (eq ▸ e))

theorem contact_exists {a : ℝ} (ha : 1/2 < a) (hb : a < 16/17) :
    ∃ z r, touches a z r := by
  obtain ⟨r,⟨hl,hu⟩,ep⟩ := contact_root ha hb
  have hd : 0 < 17-4*r := by linarith
  let z := (28-7*a*r)/(17-4*r)
  have ez : z*(17-4*r) = 28-7*a*r := div_mul_cancel₀ _ hd.ne'
  have es : curvature a z * r = 4*z-7*a := by
    apply mul_right_cancel₀ hd.ne'
    unfold contactPolynomial at ep
    unfold curvature
    linarith only [ep,congrArg (fun u : ℝ => (4-17*r)*u) ez]
  have he : 0 < 4*z-7*a := by
    apply pos_of_mul_pos_left _ hd.le
    linarith only [ez,hb]
  exact ⟨z,r,hl,hu,pos_of_mul_pos_left (es.symm ▸ he) hl.le,by linarith only [ez],es⟩

theorem contact_square {a z r : ℝ} (hc : touches a z r) (u : ℝ) :
    z*faceDen 1 u - innerArc a u = curvature a z * (u-r)^2 := by
  obtain ⟨_,_,_,h,g⟩ := hc
  unfold faceDen innerArc
  calc
    _ = (17*z-28)-2*u*(4*z-7*a)+curvature a z*u^2 := by unfold curvature; ring
    _ = _ := by rw [h,← g]; ring

theorem contact_equation {a z r : ℝ} (hc : touches a z r) :
    39*z^2 - traceCoeff a*z + 84+21*a^2 = 0 := by
  obtain ⟨_,_,_,h,g⟩ := hc
  have he : (17*z-28)*curvature a z - (4*z-7*a)^2 = 0 := by rw [h,← g]; ring
  unfold traceCoeff
  unfold curvature at he
  linarith only [he]

theorem contact_larger_root {a z r : ℝ} (hc : touches a z r) :
    z = topArc a ∧ r = peakComponent a ∧ 0 < curvature a (topArc a) ∧
      0 < traceCoeff a ^ 2 - 156*(84+21*a^2) := by
  have heq := contact_equation hc
  obtain ⟨_,_,hp,h,g⟩ := hc
  have he : 7*(78*z-traceCoeff a) = curvature a z * faceDen 1 r := by
    calc
      _ = 17*(17*z-28)+17*curvature a z-8*(4*z-7*a) := by
        unfold curvature traceCoeff
        ring
      _ = _ := by rw [h,← g]; unfold faceDen; ring
  have hz : 0 < 78*z-traceCoeff a := by linarith only [he,mul_pos hp (faceDen_positive r)]
  have ed : traceCoeff a ^ 2 - 156*(84+21*a^2) = (78*z-traceCoeff a)^2 := by
    linarith only [heq]
  have eq : z = topArc a := by
    unfold topArc
    rw [ed,Real.sqrt_sq hz.le]
    ring
  refine ⟨eq,?_,eq ▸ hp,ed.symm ▸ sq_pos_of_pos hz⟩
  unfold peakComponent
  rw [← eq,← g,mul_div_cancel_left₀ _ hp.ne']

theorem interior_contact {a : ℝ} (ha : 1/2 < a) (hb : a < 16/17) :
    touches a (topArc a) (peakComponent a) := by
  obtain ⟨z,r,h⟩ := contact_exists ha hb
  obtain ⟨e,f,_⟩ := contact_larger_root h
  rwa [← f,← e]

theorem contact_bounds {a z r : ℝ} (hb : a < 16/17) (ha : 1/2 < a) (hc : touches a z r) :
    28/17 < z ∧ z < 7/4 := by
  obtain ⟨hr,hu,hp,_⟩ := show touches a z r from hc
  constructor
  · have h0 := contact_square hc 0
    unfold innerArc faceDen at h0
    linarith only [h0,mul_pos hp (sq_pos_of_ne_zero (show (0:ℝ)-r ≠ 0 by linarith only [hr]))]
  · have hn : 0 < 1-a*r := by
      linarith [mul_lt_mul_of_pos_left (show r < 1 by linarith) (show 0 < a by linarith)]
    have hl : (1-a*r)^2 < (1-1/2*r)^2 :=
      pow_lt_pow_left₀ (sub_lt_sub_left (mul_lt_mul_of_pos_right ha hr) 1) hn.le (by norm_num)
    have he : z*faceDen 1 r = innerArc a r := by
      have g := contact_square hc r
      rw [sub_self,sq,zero_mul,mul_zero] at g
      exact sub_eq_zero.mp g
    apply lt_of_mul_lt_mul_right _ (faceDen_positive r).le
    rw [he]
    unfold innerArc faceDen
    linarith only [hl,sq_nonneg (r-1/2)]

theorem interior_peak {a : ℝ} (ha : 1/2 < a) (hb : a < 16/17) :
    ratioPeak a (topArc a) ∧
    ∀ r ∈ Set.Icc (0:ℝ) 1, fitEnergy a 1 r = topArc a*faceDen 1 r ↔ r = peakComponent a := by
  have hc := interior_contact ha hb
  have h1 : a < 1 := by linarith
  have hp := hc.2.2.1
  have hx := hc.2.1
  have hv : peakComponent a ∈ Set.Icc (0:ℝ) 1 := ⟨hc.1.le,(hx.trans h1).le⟩
  have inner (r : ℝ) : innerArc a r ≤ topArc a * faceDen 1 r :=
    sub_nonneg.mp ((contact_square hc r).symm ▸ mul_nonneg hp.le (sq_nonneg _))
  have strict (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hne : r ≠ peakComponent a) :
      fitEnergy a 1 r < topArc a * faceDen 1 r := by
    obtain ⟨i,j⟩ := fit_two_arcs h1.le hr
    rcases le_or_gt r a with g|g
    · rw [i g]
      exact sub_pos.mp ((contact_square hc r).symm ▸
        mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    · rw [j g.le]
      exact outer_below ha h1 g hr.2 (inner a)
  have found : fitEnergy a 1 (peakComponent a) = topArc a*faceDen 1 (peakComponent a) := by
    rw [(fit_two_arcs h1.le hv).1 hx.le]
    have e := contact_square hc (peakComponent a)
    rw [sub_self,sq,zero_mul,mul_zero] at e
    exact (sub_eq_zero.mp e).symm
  refine ⟨⟨?_,_,hv,found⟩,?_⟩
  · intro r hr
    by_cases h : r = peakComponent a
    · rw [h,found]
    exact (strict _ hr h).le
  · intro r hr
    exact ⟨fun he => by_contra fun h => (strict _ hr h).ne he,fun h => h.symm ▸ found⟩

/-- Worst fitted value, with the upper endpoint, an oblique direction and an axis
    as successive witnesses. -/
def fittedValue (h : ℝ) : ℝ :=
  if h ≤ 1/8 then endValue (4*h)
  else if h < 4/17 then topArc (4*h) else 28/17

def peakRange (h r : ℝ) : Prop :=
  if h < 1/8 then r = 1
  else if h = 1/8 then 1/2 ≤ r
  else if h < 4/17 then r = peakComponent (4*h) else r = 0

theorem fitted_peak {h : ℝ} (hh : 0 ≤ h) :
    ratioPeak (4*h) (fittedValue h) ∧ 0 < fittedValue h ∧
    ∀ r ∈ Set.Icc (0:ℝ) 1, fitEnergy (4*h) 1 r = fittedValue h*faceDen 1 r ↔ peakRange h r := by
  rcases lt_trichotomy h (1/8) with hl|e|hl
  · rw [fittedValue,ite_eq_left hl.le]
    refine ⟨first_window_peak hh hl.le,end_positive _,?_⟩
    intro r hr
    rw [peakRange,ite_eq_left hl]
    exact first_unique_ratio hh hl hr
  · subst h
    have ee : endValue (4*(1/8)) = 7/4 := by norm_num [endValue]
    rw [fittedValue,ite_eq_left (le_refl _)]
    refine ⟨first_window_peak hh le_rfl,end_positive _,?_⟩
    intro r hr
    rw [peakRange,ite_eq_right (lt_irrefl _),ite_eq_left rfl,ee]
    exact tied_ratios hr
  · rw [fittedValue,ite_eq_right hl.not_ge]
    rcases lt_or_ge h (4/17) with hb|hb
    · rw [ite_eq_left hb]
      have ha' : 1/2 < 4*h := by linarith
      have hb' : 4*h < 16/17 := by linarith
      obtain ⟨hp,eq⟩ := interior_peak ha' hb'
      have hz := contact_bounds hb' ha' (interior_contact ha' hb')
      refine ⟨hp,lt_trans (by norm_num) hz.1,?_⟩
      intro r hr
      rw [peakRange,ite_eq_right hl.not_gt,ite_eq_right hl.ne',ite_eq_left hb]
      exact eq r hr
    · rw [ite_eq_right hb.not_gt]
      obtain ⟨hp,eq⟩ := plateau_peak (show 16/17 ≤ 4*h by linarith)
      refine ⟨hp,by norm_num,?_⟩
      intro r hr
      rw [peakRange,ite_eq_right hl.not_gt,ite_eq_right hl.ne',ite_eq_right hb.not_gt]
      exact eq r hr

theorem box_fitted_optimum {h : ℝ} (hh : 0 ≤ h) :
    IsGreatest {b | fittedWindow h b} (fittedValue h) :=
  peak_greatest hh (fitted_peak hh).2.1 (fitted_peak hh).1

theorem all_peak_directions {h x y : ℝ} (hh : 0 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) :
    windowTest h (fittedValue h) x y ↔ 0 ≤ x*y ∧ peakRange h (jumpRatio x y) := by
  obtain ⟨hp,hc,eq⟩ := fitted_peak hh
  rw [peak_directions hh hc hp hn,eq _ (jump_range hn)]

theorem middle_strict {h : ℝ} (hl : 1/8 < h) (hu : h < 4/17) :
    28/17 < fittedValue h ∧ fittedValue h < 7/4 := by
  rw [fittedValue,ite_eq_right hl.not_ge,ite_eq_left hu]
  have l : 1/2 < 4*h := by linarith
  have u : 4*h < 16/17 := by linarith
  exact contact_bounds u l (interior_contact l u)

theorem opening_threshold {h : ℝ} :
    (fittedValue h = fixedValue h ↔ h ≤ 1/8) ∧
    (fittedValue h < fixedValue h ↔ 1/8 < h) := by
  rcases le_or_gt h (1/8) with hl|hl
  · rw [fittedValue,fixedValue,ite_eq_left hl,ite_eq_left hl]
    exact ⟨iff_of_true rfl hl,iff_of_false (lt_irrefl _) hl.not_gt⟩
  · have g : fittedValue h < fixedValue h := by
      rw [fixedValue,ite_eq_right hl.not_ge]
      rcases lt_or_ge h (4/17) with hu|hu
      · exact (middle_strict hl hu).2
      rw [fittedValue,ite_eq_right hl.not_ge,ite_eq_right hu.not_gt]
      norm_num
    exact ⟨iff_of_false g.ne hl.not_ge,iff_of_true g hl⟩

theorem fixed_threshold {h : ℝ} :
    fixedValue h = 7/4 ↔ 1/8 ≤ h := by
  rcases lt_trichotomy h (1/8) with hl|hl|hl
  · rw [fixedValue,ite_eq_left hl.le]
    have hp : 0 < (1/2-4*h)*(3/2-4*h) := mul_pos (by linarith) (by linarith)
    unfold endValue
    exact iff_of_false (by intro e; linarith) hl.not_ge
  · subst h
    norm_num [fixedValue,endValue]
  · rw [fixedValue,ite_eq_right hl.not_ge]
    exact iff_of_true rfl hl.le

theorem saturation_threshold {h : ℝ} (hh : 0 ≤ h) :
    (fittedValue h = 28/17 ↔ 4/17 ≤ h) ∧
    (28/17 < fittedValue h ↔ h < 4/17) := by
  rcases lt_or_ge h (4/17) with hu|hu
  · have g : 28/17 < fittedValue h := by
      rcases le_or_gt h (1/8) with hl|hl
      · rw [(opening_threshold (h := h)).1.mpr hl]
        have lo := fixed_pair_minimum.1.2
        obtain ⟨s,t,_,_,e⟩ := (box_fixed_optimum hh).1.1
        exact lt_of_lt_of_le (by norm_num) (lo ⟨s,t,e⟩)
      · exact (middle_strict hl hu).1
    exact ⟨iff_of_false g.ne' hu.not_ge,iff_of_true g hu⟩
  · rw [fittedValue,ite_eq_right (show ¬ h ≤ 1/8 by linarith),ite_eq_right hu.not_gt]
    exact ⟨iff_of_true rfl hu,iff_of_false (lt_irrefl _) hu.not_gt⟩

theorem gap_saturates {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ fixedValue h - fittedValue h ∧
      fixedValue h - fittedValue h ≤ 7/68 ∧
      (fixedValue h - fittedValue h = 7/68 ↔ 4/17 ≤ h) := by
  have hl := window_order (box_fitted_optimum hh).1 (box_fixed_optimum hh).1.1
  refine ⟨sub_nonneg.mpr hl,?_⟩
  rcases le_or_gt h (1/8) with h1|h1
  · rw [(opening_threshold (h := h)).1.mpr h1]
    exact ⟨by linarith,iff_of_false (by linarith) (by linarith)⟩
  rw [fixed_threshold.mpr h1.le]
  obtain ⟨e,f⟩ := saturation_threshold hh
  rcases lt_or_ge h (4/17) with h2|h2
  · have := f.mpr h2
    exact ⟨by linarith,iff_of_false (by linarith) h2.not_ge⟩
  rw [e.mpr h2]
  exact ⟨by norm_num,iff_of_true (by norm_num) h2⟩

/-- The thresholds stated in terms of actual feasible witnesses and bounds. -/
theorem bounded_thresholds {h : ℝ} (hh : 0 ≤ h) :
    IsLeast {c | fixedWindow h c} (fixedValue h) ∧
    IsGreatest {c | fittedWindow h c} (fittedValue h) ∧
    ((∃ c, fittedWindow h c ∧ fixedWindow h c) ↔ h ≤ 1/8) ∧
    (fixedWindow h (7/4) ↔ 1/8 ≤ h) ∧
    ((∀ c, fittedWindow h c → c ≤ 28/17) ↔ 4/17 ≤ h) := by
  have f := (box_fixed_optimum hh).1
  have g := box_fitted_optimum hh
  have hle := window_order g.1 f.1
  refine ⟨f,g,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨c,hl,hu⟩
    exact (opening_threshold (h := h)).1.mp (le_antisymm hle ((f.2 hu).trans (g.2 hl)))
  · intro h1
    exact ⟨_,g.1,((opening_threshold (h := h)).1.mpr h1).symm ▸ f.1⟩
  · intro hu
    obtain ⟨s,t,_,_,h0⟩ := f.1
    exact fixed_threshold.mp (le_antisymm (f.2 hu) (fixed_pair_minimum.1.2 ⟨s,t,h0⟩))
  · intro h1
    exact fixed_threshold.mpr h1 ▸ f.1
  · intro hu
    exact le_of_not_gt (fun h2 => ((saturation_threshold hh).2.mpr h2).not_ge (hu _ g.1))
  · intro h2 c hc
    exact (g.2 hc).trans_eq ((saturation_threshold hh).1.mpr h2)

/-- The quotient is used only for a nonzero jump. -/
def windowRatio (s t x y : ℝ) : ℝ := diagCost s t x y / jointMin x y

def rayMinimum (h x y : ℝ) : ℝ :=
  fitEnergy (4*h) |x| |y| / faceDen x y

theorem printed_denominator (x y : ℝ) : faceDen x y = 112 * jointMin x y := by
  unfold faceDen jointMin
  ring

theorem ray_value {h x y : ℝ} (hh : 0 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) :
    IsLeast {c | ∃ s t, inWindow h s ∧ inWindow h t ∧ c = windowRatio s t x y}
      (rayMinimum h x y) := by
  have hg := jointMin_pos x y hn
  have hd : 0 < faceDen x y := by rw [printed_denominator]; exact mul_pos (by norm_num) hg
  constructor
  · obtain ⟨s,t,hs,ht,he⟩ := fit_attained hh x y
    refine ⟨s,t,hs,ht,?_⟩
    unfold rayMinimum windowRatio
    rw [← he,printed_denominator,mul_div_mul_left _ _ (by norm_num : (112:ℝ) ≠ 0)]
  · rintro c ⟨s,t,hs,ht,rfl⟩
    unfold rayMinimum windowRatio
    rw [div_le_div_iff₀ hd hg,printed_denominator]
    linarith only [mul_le_mul_of_nonneg_right (fit_lower hs ht x y) hg.le]

theorem ray_test_iff {h c x y : ℝ} (hh : 0 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) :
    windowTest h c x y ↔ c ≤ rayMinimum h x y := by
  have hd : 0 < faceDen x y := by
    rw [printed_denominator]
    exact mul_pos (by norm_num) (jointMin_pos x y hn)
  rw [test_iff_fit hh,rayMinimum,le_div_iff₀ hd,and_iff_right hn]

theorem max_of_ray_minima {h : ℝ} (hh : 0 ≤ h) :
    IsGreatest {c | ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ c = rayMinimum h x y} (fittedValue h) := by
  have opt := box_fitted_optimum hh
  have ub (x y : ℝ) (hn : x ≠ 0 ∨ y ≠ 0) : rayMinimum h x y ≤ fittedValue h :=
    opt.2 ⟨x,y,(ray_test_iff hh hn).mpr le_rfl⟩
  constructor
  · obtain ⟨x,y,ht⟩ := opt.1
    exact ⟨x,y,ht.1,le_antisymm ((ray_test_iff hh ht.1).mp ht) (ub _ _ ht.1)⟩
  · rintro c ⟨x,y,hn,rfl⟩
    exact ub _ _ hn

theorem fixed_attains (h : ℝ) :
    windowRatio (bestEntry h) (bestEntry h) 1 1 = fixedValue h := by
  unfold windowRatio
  rw [div_eq_iff (jointMin_pos 1 1 (Or.inl one_ne_zero)).ne']
  rcases le_or_gt h (1/8) with hl|hl
  · rw [bestEntry,min_eq_left hl,fixedValue,ite_eq_left hl,diagCost_formula]
    unfold jointMin endValue
    ring
  · rw [bestEntry,min_eq_right hl.le,show (1:ℝ)/2+1/8=5/8 by norm_num,
      fixedValue,ite_eq_right hl.not_ge,all_active]

theorem fixed_upper_iff {b s t : ℝ} :
    DiagonalBound s t b ↔ ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → windowRatio s t x y ≤ b := by
  constructor
  · intro H x y hn
    exact (div_le_iff₀ (jointMin_pos _ _ hn)).mpr (H _ _)
  · intro H x y
    by_cases hn : x ≠ 0 ∨ y ≠ 0
    · exact (div_le_iff₀ (jointMin_pos _ _ hn)).mp (H _ _ hn)
    push Not at hn
    rw [hn.1,hn.2,diagCost_formula]
    simp [jointMin]

def fixedMaxima (h : ℝ) : Set ℝ :=
  {b | ∃ s t, inWindow h s ∧ inWindow h t ∧
    IsGreatest {c | ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ c = windowRatio s t x y} b}

theorem min_of_fixed_maxima {h : ℝ} (hh : 0 ≤ h) :
    IsLeast (fixedMaxima h) (fixedValue h) := by
  obtain ⟨hf,hi,hu,_⟩ := box_fixed_optimum hh
  constructor
  · refine ⟨_,_,hi,hi,⟨1,1,Or.inl one_ne_zero,(fixed_attains h).symm⟩,?_⟩
    rintro c ⟨x,y,hn,rfl⟩
    exact fixed_upper_iff.mp hu x y hn
  · rintro b ⟨s,t,hs,ht,hb⟩
    exact hf.2 ⟨s,t,hs,ht,fixed_upper_iff.mpr fun x y hn => hb.2 ⟨x,y,hn,rfl⟩⟩

theorem active_ratio_iff {h x y : ℝ} (hh : 0 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) :
    rayMinimum h x y = fittedValue h ↔ 0 ≤ x*y ∧ peakRange h (jumpRatio x y) := by
  have hu : rayMinimum h x y ≤ fittedValue h := (max_of_ray_minima hh).2 ⟨x,y,hn,rfl⟩
  rw [← all_peak_directions hh hn,ray_test_iff hh hn]
  exact ⟨fun he => he.ge,fun he => le_antisymm hu he⟩

theorem first_threshold_ties {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) :
    rayMinimum (1/8) x y = 7/4 ↔ 0 ≤ x*y ∧ 1/2 ≤ jumpRatio x y := by
  have h := active_ratio_iff (show (0:ℝ) ≤ 1/8 by norm_num) hn
  norm_num [fittedValue,endValue,peakRange] at h
  exact h

theorem plateau_directions {h x y : ℝ} (hh : 4/17 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) :
    rayMinimum h x y = 28/17 ↔ x = 0 ∨ y = 0 := by
  have h0 : 0 ≤ h := by linarith
  rw [← (saturation_threshold h0).1.mpr hh,active_ratio_iff h0 hn,peakRange,
    ite_eq_right (show ¬ h < 1/8 by linarith),ite_eq_right (show h ≠ 1/8 by linarith),
    ite_eq_right hh.not_gt,jumpRatio,div_eq_zero_iff]
  constructor
  · rintro ⟨_,he|he⟩
    · rcases le_total |x| |y| with e|e
      · rw [min_eq_left e,abs_eq_zero] at he
        exact Or.inl he
      · rw [min_eq_right e,abs_eq_zero] at he
        exact Or.inr he
    · exact False.elim ((jump_scale hn).ne' he)
  · rintro (rfl|rfl) <;> simp

/-! Assemble the original partially constrained BDDC operator. Both trace spaces
    have two independent dual entries and a single common primal coordinate. -/

def windowA : Energy Node where
  form := LinearMap.mk₂ ℝ (fun a b =>
    (a.1*b.1+a.2.1*b.2.1)/2 - (a.1*b.2.1+a.2.1*b.1)/4 -
    a.2.2*(b.1+b.2.1) - (a.1+a.2.1)*b.2.2 + 14*a.2.2*b.2.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,y,z⟩ hn
    have e := (parts_definite x y z (by
      by_contra! h
      exact hn (by rw [h.1,h.2.1,h.2.2]; rfl))).1
    simp only [LinearMap.mk₂_apply]
    unfold partA at e
    linarith only [e]

def windowB : Energy Node where
  form := LinearMap.mk₂ ℝ (fun a b =>
    (a.1*b.1+a.2.1*b.2.1)/2 + (a.1*b.2.1+a.2.1*b.1)/4 +
    a.2.2*(b.1+b.2.1) + (a.1+a.2.1)*b.2.2 + 14*a.2.2*b.2.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,y,z⟩ hn
    have e := (parts_definite x y z (by
      by_contra! h
      exact hn (by rw [h.1,h.2.1,h.2.2]; rfl))).2
    simp only [LinearMap.mk₂_apply]
    unfold partB at e
    linarith only [e]

theorem window_forms (x y z : ℝ) :
    windowA.form (x,y,z) (x,y,z) = partA x y z ∧
    windowB.form (x,y,z) (x,y,z) = partB x y z := by
  simp only [windowA,windowB,LinearMap.mk₂_apply,partA,partB]
  constructor <;> ring

def diagonalMap (s t : ℝ) : freePair →ₗ[ℝ] freePair where
  toFun d := ⟨(s*d.val.1,t*d.val.2.1,0),in_free _ _⟩
  map_add' := by
    intro p q
    apply Subtype.ext
    change (s*(p.val.1+q.val.1),t*(p.val.2.1+q.val.2.1),0) =
      (s*p.val.1+s*q.val.1,t*p.val.2.1+t*q.val.2.1,(0:ℝ)+0)
    simp [mul_add]
  map_smul' := by
    intro r p
    apply Subtype.ext
    change (s*(r*p.val.1),t*(r*p.val.2.1),0) =
      (r*(s*p.val.1),r*(t*p.val.2.1),r*0)
    simp [mul_left_comm]

def windowPair (x y u v z : ℝ) : paired freePair :=
  pairOf (u,v,z) (u-x,v-y,z) (show z-z = 0 from sub_self z)

theorem window_pair_surjective (p : paired freePair) :
    ∃ x y u v z, p = windowPair x y u v z := by
  obtain ⟨⟨⟨u,v,z⟩,⟨a,b,c⟩⟩,hp⟩ := p
  change z-c = 0 at hp
  have he := sub_eq_zero.mp hp
  subst c
  refine ⟨u-a,v-b,u,v,z,?_⟩
  apply Subtype.ext
  change ((u,v,z),(a,b,z)) = ((u,v,z),(u-(u-a),v-(v-b),z))
  simp

theorem window_input (x y u v z : ℝ) :
    (partialEnergy freePair windowA windowB).form
      (windowPair x y u v z) (windowPair x y u v z) =
    partA u v z + partB (u-x) (v-y) z := by
  exact congrArg₂ (· + ·) (window_forms u v z).1 (window_forms (u-x) (v-y) z).2

theorem window_output (s t x y u v z : ℝ) :
    faceCost freePair windowA windowB (diagonalMap s t)
      (jumpVector freePair (windowPair x y u v z)) = diagCost s t x y := by
  have hv : jumpVector freePair (windowPair x y u v z) =
      (⟨(x,y,0),in_free x y⟩ : freePair) := by
    apply Subtype.ext
    change (u-(u-x),v-(v-y),z-z) = (x,y,0)
    simp
  rw [hv]
  change windowA.form (s*x,t*y,0) (s*x,t*y,0) +
    windowB.form (s*x-x,t*y-y,0-0) (s*x-x,t*y-y,0-0) = _
  rw [sub_zero,(window_forms _ _ _).1,(window_forms _ _ _).2]
  rfl

theorem diagonal_floor {s t c : ℝ} (hu : DiagonalBound s t c) : 1 ≤ c := by
  have hl : jointMin 1 0 ≤ diagCost s t 1 0 :=
    (jointMin_least 1 0).2 ⟨s*1,t*0,0,rfl⟩
  apply le_of_mul_le_mul_right _ (jointMin_pos 1 0 (Or.inl one_ne_zero))
  rw [one_mul]
  exact hl.trans (hu 1 0)

theorem assembled_criterion (s t c : ℝ) :
    DiagonalBound s t c ↔
    ∀ p : paired freePair, faceCost freePair windowA windowB (diagonalMap s t)
      (jumpVector freePair p) ≤ c*(partialEnergy freePair windowA windowB).form p p := by
  constructor
  · intro hu p
    obtain ⟨x,y,u,v,z,rfl⟩ := window_pair_surjective p
    rw [window_input,window_output]
    exact (hu x y).trans (mul_le_mul_of_nonneg_left
      ((jointMin_least x y).2 ⟨u,v,z,rfl⟩) (zero_le_one.trans (diagonal_floor hu)))
  · intro hu x y
    obtain ⟨u,v,z,hz⟩ := (jointMin_least x y).1
    have he := hu (windowPair x y u v z)
    rw [window_input,window_output] at he
    exact he.trans_eq (congrArg (c * ·) hz)

theorem window_top_iff (s t c : ℝ) :
    FaceTop freePair windowA windowB (diagonalMap s t) c ↔
      IsLeast {b | DiagonalBound s t b} c := by
  have get {z : ℝ} (h : FaceTop freePair windowA windowB (diagonalMap s t) z) :
      IsLeast {b | DiagonalBound s t b} z := by
    have hr := residual_minimum free_active free_proper h
    exact ⟨(assembled_criterion s t z).mpr hr.1,
      fun b hb => hr.2 ((assembled_criterion s t b).mp hb)⟩
  refine ⟨get,?_⟩
  intro hl
  obtain ⟨_,z,hz,_⟩ := face_peak free_active free_proper windowA windowB (diagonalMap s t)
  exact (get hz).unique hl ▸ hz

def cornerSpectrum (s t : ℝ) : Set ℝ :=
  {b | End.HasEigenvalue (faceAction freePair windowA windowB (diagonalMap s t)) b}

theorem corner_extrema (s t : ℝ) :
    IsLeast (cornerSpectrum s t) 1 ∧ ∃ c, IsGreatest (cornerSpectrum s t) c ∧
      IsLeast {b | DiagonalBound s t b} c := by
  obtain ⟨hl,c,hc,_⟩ := face_peak free_active free_proper windowA windowB (diagonalMap s t)
  exact ⟨hl,c,hc,(window_top_iff s t c).mp hc⟩

theorem bounded_bddc {h : ℝ} (hh : 0 ≤ h) :
    IsLeast {c | ∃ s t, inWindow h s ∧ inWindow h t ∧ IsGreatest (cornerSpectrum s t) c}
      (fixedValue h) ∧
    ∀ s t, inWindow h s → inWindow h t →
      (IsGreatest (cornerSpectrum s t) (fixedValue h) ↔
        s = bestEntry h ∧ t = bestEntry h) := by
  obtain ⟨hf,hi,hu,he⟩ := box_fixed_optimum hh
  have att : IsGreatest (cornerSpectrum (bestEntry h) (bestEntry h)) (fixedValue h) :=
    (window_top_iff _ _ _).mpr ⟨hu,fun _ hv => hf.2 ⟨_,_,hi,hi,hv⟩⟩
  refine ⟨⟨⟨_,_,hi,hi,att⟩,?_⟩,?_⟩
  · rintro c ⟨s,t,hs,ht,hc⟩
    exact hf.2 ⟨s,t,hs,ht,((window_top_iff s t c).mp hc).1⟩
  · intro s t hs ht
    refine ⟨fun hc => he _ _ hs ht ((window_top_iff s t _).mp hc).1,?_⟩
    rintro ⟨rfl,rfl⟩
    exact att

theorem ratio_homogeneous (s t x y : ℝ) {k : ℝ} (hk : k ≠ 0) :
    windowRatio s t (k*x) (k*y) = windowRatio s t x y := by
  have he : diagCost s t (k*x) (k*y) = k^2*diagCost s t x y := by
    rw [diagCost_formula,diagCost_formula]
    ring
  have hf : jointMin (k*x) (k*y) = k^2*jointMin x y := by unfold jointMin; ring
  unfold windowRatio
  rw [he,hf,mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

theorem ratio_swap (s t x y : ℝ) :
    windowRatio s t x y = windowRatio t s y x := by
  unfold windowRatio
  congr 1
  · rw [diagCost_formula,diagCost_formula]
    ring
  · unfold jointMin
    ring

theorem ratio_chart_max (s t : ℝ) :
    ∃ r ∈ Set.Icc (-1:ℝ) 1, ∀ x y : ℝ, x ≠ 0 → |y| ≤ |x| →
      windowRatio s t x y ≤ windowRatio s t 1 r := by
  have hc : ContinuousOn (fun r : ℝ => windowRatio s t 1 r) (Set.Icc (-1:ℝ) 1) := by
    have f : Continuous (fun r => diagCost s t 1 r) := by
      unfold diagCost partA partB
      fun_prop
    have g : Continuous (fun r => jointMin 1 r) := by unfold jointMin; fun_prop
    exact f.continuousOn.div g.continuousOn (fun r _ => (jointMin_pos 1 r (Or.inl one_ne_zero)).ne')
  obtain ⟨r,hr,he⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hc
  refine ⟨r,hr,?_⟩
  intro x y hx hxy
  have hint : y/x ∈ Set.Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hx),one_mul]
    exact hxy
  have hv : windowRatio s t x y = windowRatio s t 1 (y/x) := by
    have e := ratio_homogeneous s t 1 (y/x) hx
    rwa [mul_one,mul_div_cancel₀ _ hx] at e
  rw [hv]
  exact he hint

theorem fixed_ratio_max (s t : ℝ) :
    ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ DiagonalBound s t (windowRatio s t x y) := by
  obtain ⟨u,_,hu⟩ := ratio_chart_max s t
  obtain ⟨v,_,hv⟩ := ratio_chart_max t s
  have h (a b : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
      windowRatio s t a b ≤ max (windowRatio s t 1 u) (windowRatio s t v 1) := by
    rcases le_total |b| |a| with ha|hb
    · have hn' : a ≠ 0 := by
        intro e
        rw [e,abs_zero] at ha
        exact hn.elim (· e) (· (abs_eq_zero.mp (le_antisymm ha (abs_nonneg b))))
      exact le_max_of_le_left (hu a b hn' ha)
    · have hn' : b ≠ 0 := by
        intro e
        rw [e,abs_zero] at hb
        exact hn.elim (· (abs_eq_zero.mp (le_antisymm hb (abs_nonneg a)))) (· e)
      apply le_max_of_le_right
      rw [ratio_swap s t a b,ratio_swap s t v 1]
      exact hv b a hn' hb
  have hu' := fixed_upper_iff.mpr h
  rcases le_total (windowRatio s t 1 u) (windowRatio s t v 1) with he|he
  · rw [max_eq_right he] at hu'
    exact ⟨v,1,Or.inr one_ne_zero,hu'⟩
  · rw [max_eq_left he] at hu'
    exact ⟨1,u,Or.inl one_ne_zero,hu'⟩

theorem spectrum_equals_peak (s t : ℝ) :
    IsLeast (cornerSpectrum s t) 1 ∧
    ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧
      IsGreatest (cornerSpectrum s t) (windowRatio s t x y) ∧
      ∀ u v, (u ≠ 0 ∨ v ≠ 0) → windowRatio s t u v ≤ windowRatio s t x y := by
  obtain ⟨x,y,hn,hu⟩ := fixed_ratio_max s t
  exact ⟨(corner_extrema s t).1,x,y,hn,(window_top_iff s t _).mpr
    ⟨hu,fun _ hb => fixed_upper_iff.mp hb _ _ hn⟩,fixed_upper_iff.mp hu⟩

theorem fitting_strict {a b r : ℝ} (hab : a < b) (hb : b < 1)
    (hr : 0 < r) (hu : r ≤ 1) : fitEnergy b 1 r < fitEnergy a 1 r := by
  have ub : b*r < 1 := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right hb hr) (by simpa using hu)
  have h : a*r < b*r := mul_lt_mul_of_pos_right hab hr
  have e : clipped b 1 r ≤ clipped a 1 r := by
    unfold clipped
    rw [mul_one,mul_one]
    exact max_le_max le_rfl (sub_le_sub_left hab.le _)
  have f : clipped b r 1 < clipped a r 1 := by
    unfold clipped
    rw [max_eq_right (sub_nonneg.mpr ub.le),max_eq_right (sub_nonneg.mpr (h.trans ub).le)]
    exact sub_lt_sub_left h _
  unfold fitEnergy
  exact add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt
    (pow_le_pow_left₀ (show 0 ≤ clipped b 1 r from le_max_left _ _) e 2)
    (pow_lt_pow_left₀ f (show 0 ≤ clipped b r 1 from le_max_left _ _) (by norm_num) (n := 2)))
    (by norm_num)) _

theorem fitted_strict_before {h k : ℝ} (hh : 0 ≤ h) (hk : h < k) (hu : k ≤ 4/17) :
    fittedValue k < fittedValue h := by
  have h0 := hh.trans hk.le
  rcases hu.eq_or_lt with e|e
  · rw [(saturation_threshold h0).1.mpr e.ge]
    exact (saturation_threshold hh).2.mpr (hk.trans_le hu)
  have hv := (saturation_threshold h0).2.mpr e
  obtain ⟨r,hr,he⟩ := (fitted_peak h0).1.2
  have hp : 0 < r := by
    rcases hr.1.eq_or_lt with h|h
    · rw [← h,zero_ratio (show 0 ≤ 4*k by linarith)] at he
      exact False.elim ((mul_lt_mul_of_pos_right hv (faceDen_positive 0)).ne he)
    exact h
  apply lt_of_mul_lt_mul_right _ (faceDen_positive r).le
  rw [← he]
  exact lt_of_lt_of_le (fitting_strict (by linarith : 4*h < 4*k) (by linarith) hp hr.2)
    ((fitted_peak hh).1.1 r hr)

theorem fitted_value_drop {h k : ℝ} (hh : 0 ≤ h) (hk : h < k) :
    fittedValue k < fittedValue h ↔ h < 4/17 := by
  have hh' := hh.trans hk.le
  rcases lt_or_ge h (4/17) with h1|h1
  · refine iff_of_true ?_ h1
    rcases le_or_gt k (4/17) with h2|h2
    · exact fitted_strict_before hh hk h2
    rw [(saturation_threshold hh').1.mpr h2.le]
    exact (saturation_threshold hh).2.mpr h1
  rw [(saturation_threshold hh').1.mpr (h1.trans hk.le),(saturation_threshold hh).1.mpr h1]
  exact iff_of_false (lt_irrefl _) h1.not_gt

theorem gap_growth {h k : ℝ} (hh : 1/8 ≤ h) (hk : h < k) :
    fixedValue h - fittedValue h < fixedValue k - fittedValue k ↔ h < 4/17 := by
  rw [fixed_threshold.mpr hh,fixed_threshold.mpr (hh.trans hk.le),
    ← fitted_value_drop (show 0 ≤ h by linarith) hk]
  exact sub_lt_sub_iff_left _

theorem full_interval :
    IsLeast (fixedMaxima (1/2)) (7/4) ∧
    IsGreatest {c | ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ c = rayMinimum (1/2) x y} (28/17) ∧
    fixedValue (1/2) - fittedValue (1/2) = 7/68 := by
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 := min_of_fixed_maxima hh
  have h2 := max_of_ray_minima hh
  rw [fixed_threshold.mpr (by norm_num : (1:ℝ)/8 ≤ 1/2)] at h1
  rw [(saturation_threshold hh).1.mpr (by norm_num)] at h2
  exact ⟨h1,h2,(gap_saturates hh).2.2.mpr (by norm_num)⟩

/-! Retain the order of subtraction and maximization. Interval excess compares
    two fits to the same jump, not their separate worst values. -/

def realMinimum (x y : ℝ) : ℝ :=
  if x*y = 0 then 28/17 else 21*(x^2+y^2)/faceDen x y

def intervalExcess (h x y : ℝ) : ℝ := rayMinimum h x y - realMinimum x y

def excesses (h : ℝ) : Set ℝ :=
  {q | ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ q = intervalExcess h x y}

def distanceCost (a r : ℝ) : ℝ :=
  7*(clipped a 1 r ^ 2 + clipped a r 1 ^ 2)

theorem den_strict {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) : 0 < faceDen x y := by
  rw [printed_denominator]
  exact mul_pos (by norm_num) (jointMin_pos _ _ hn)

theorem axis_unrestricted {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) (he : x*y = 0) (s t : ℝ) :
    28/17 ≤ windowRatio s t x y := by
  rw [windowRatio,le_div_iff₀ (jointMin_pos _ _ hn),diagCost_formula]
  unfold jointMin
  rcases mul_eq_zero.mp he with e|e
  · subst x
    nlinarith only [sq_nonneg (t*y-y/2)]
  · subst y
    nlinarith only [sq_nonneg (s*x-x/2)]

theorem real_ray_value {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) :
    IsLeast {c | ∃ s t, c = windowRatio s t x y} (realMinimum x y) := by
  have hd := den_strict hn
  have hj := jointMin_pos _ _ hn
  unfold realMinimum
  split
  next hz =>
    refine ⟨⟨1/2,1/2,?_⟩,?_⟩
    · rw [windowRatio,eq_div_iff hj.ne',diagCost_formula]
      unfold jointMin
      rcases mul_eq_zero.mp hz with e|e
      · subst x; ring
      · subst y; ring
    · rintro _ ⟨s,t,rfl⟩
      exact axis_unrestricted hn hz _ _
  next hz =>
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
    constructor
    · refine ⟨(x/2+y/4)/x,(y/2+x/4)/y,?_⟩
      rw [windowRatio,div_eq_div_iff hd.ne' hj.ne',printed_denominator,
        diagCost_formula,div_mul_cancel₀ _ hx,div_mul_cancel₀ _ hy]
      ring
    · rintro _ ⟨s,t,rfl⟩
      rw [windowRatio,div_le_div_iff₀ hd hj,printed_denominator,diagCost_formula]
      linarith only [mul_nonneg (sq_nonneg (s*x-x/2-y/4)) hj.le,
        mul_nonneg (sq_nonneg (t*y-y/2-x/4)) hj.le]

theorem excess_nonneg {h x y : ℝ} (hh : 0 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) :
    0 ≤ intervalExcess h x y := by
  obtain ⟨s,t,_,_,e⟩ := (ray_value hh hn).1
  exact sub_nonneg.mpr ((real_ray_value hn).2 ⟨s,t,e⟩)

theorem excess_axis {h x y : ℝ} (hh : 0 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) (hz : x*y = 0) :
    intervalExcess h x y = 0 := by
  apply le_antisymm _ (excess_nonneg hh hn)
  have hm : inWindow h (1/2) := ⟨by linarith, by linarith⟩
  have e : windowRatio (1/2) (1/2) x y = realMinimum x y := by
    rw [realMinimum,ite_eq_left hz,windowRatio,div_eq_iff (jointMin_pos _ _ hn).ne',diagCost_formula]
    unfold jointMin
    rcases mul_eq_zero.mp hz with g|g
    · subst x; ring
    · subst y; ring
  exact sub_nonpos.mpr ((ray_value hh hn).2 ⟨_,_,hm,hm,e.symm⟩)

theorem ratio_positive {x y : ℝ} (hz : x*y ≠ 0) : 0 < jumpRatio x y := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
  exact div_pos (lt_min (abs_pos.mpr hx) (abs_pos.mpr hy)) (jump_scale (Or.inl hx))

theorem excess_scaled {x y : ℝ} (hz : x*y ≠ 0) (h : ℝ) :
    intervalExcess h x y * faceDen x y =
    (max |x| |y|)^2 * distanceCost (4*h) (jumpRatio x y) := by
  have hn : x ≠ 0 ∨ y ≠ 0 := Or.inl (mul_ne_zero_iff.mp hz).1
  have hm : min |x| |y| = max |x| |y| * jumpRatio x y :=
    (mul_div_cancel₀ _ (jump_scale hn).ne').symm
  have es : x^2+y^2 = (max |x| |y|)^2*(1+(jumpRatio x y)^2) := by
    rw [mul_add,mul_one,← mul_pow,← hm]
    rcases le_total |x| |y| with e|e
    · rw [max_eq_right e,min_eq_left e,sq_abs,sq_abs,add_comm]
    · rw [max_eq_left e,min_eq_right e,sq_abs,sq_abs]
  rw [intervalExcess,realMinimum,ite_eq_right hz,rayMinimum,sub_mul,
    div_mul_cancel₀ _ (den_strict hn).ne',div_mul_cancel₀ _ (den_strict hn).ne',
    (jump_fold hn (4*h)).1,es]
  unfold fitEnergy distanceCost
  ring

theorem excess_aligned {r : ℝ} (hr : 0 < r) (h : ℝ) :
    intervalExcess h 1 r * faceDen 1 r = distanceCost (4*h) r := by
  have hd := faceDen_positive r
  rw [intervalExcess,realMinimum,ite_eq_right (mul_ne_zero one_ne_zero hr.ne'),
    rayMinimum,abs_one,abs_of_nonneg hr.le,sub_mul,div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  unfold fitEnergy distanceCost
  ring

theorem excess_comparison {h x y : ℝ} (hh : 0 ≤ h) (hz : x*y ≠ 0) :
    intervalExcess h x y * faceDen 1 (jumpRatio x y) ≤
      distanceCost (4*h) (jumpRatio x y) := by
  have hn : x ≠ 0 ∨ y ≠ 0 := Or.inl (mul_ne_zero_iff.mp hz).1
  have e := excess_scaled hz h
  rw [(jump_fold hn (4*h)).2] at e
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (jump_scale hn))
  linarith only [e,mul_nonneg (excess_nonneg hh hn) (sub_nonneg.mpr (le_abs_self (x*y)))]

/-- Off the axes the exact directional fit first becomes possible at a reciprocal ratio. -/
theorem excess_zero_iff {h x y : ℝ} (hh : 0 ≤ h) (hz : x*y ≠ 0) :
    intervalExcess h x y = 0 ↔ 1 ≤ 4*h * jumpRatio x y := by
  have hn : x ≠ 0 ∨ y ≠ 0 := Or.inl (mul_ne_zero_iff.mp hz).1
  have hu := (jump_range hn).2
  have e := excess_scaled hz h
  constructor
  · intro eq
    rw [eq,zero_mul] at e
    have en := (mul_eq_zero.mp e.symm).resolve_left (sq_pos_of_pos (jump_scale hn)).ne'
    unfold distanceCost at en
    have el : clipped (4*h) (jumpRatio x y) 1 = 0 := by
      by_contra hne
      linarith only [en,sq_pos_of_ne_zero hne,sq_nonneg (clipped (4*h) 1 (jumpRatio x y))]
    exact sub_nonpos.mp ((le_max_right _ _).trans_eq el)
  · intro eq
    have he : jumpRatio x y ≤ 4*h := by
      have := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*h by linarith)
      linarith
    unfold distanceCost clipped at e
    rw [mul_one,max_eq_left (sub_nonpos.mpr eq),max_eq_left (sub_nonpos.mpr he)] at e
    apply (mul_eq_zero.mp _).resolve_right (den_strict hn).ne'
    simpa using e

/-- The second minimax problem takes the supremum after subtracting the
    unrestricted minimum in each direction. -/
def changeRadius : ℝ := (17-Real.sqrt 273)/4
def changeSign (a : ℝ) := 4-34*a+4*a^2
def endExcess (a : ℝ) := 7*(1-a)^2/13
def arcExcess (a : ℝ) := 7*(17-8*a+17*a^2)/273
def arcRatio (a : ℝ) := (4-17*a)/(17-4*a)
def fullDistance (a r : ℝ) := 7*((1-a*r)^2+(r-a)^2)

def worstExcess (h : ℝ) :=
  if 4*h ≤ changeRadius then endExcess (4*h)
  else if h < 1/17 then arcExcess (4*h) else 7/17

theorem change_radius_spec :
    0 < changeRadius ∧ changeRadius < 4/17 ∧ changeSign changeRadius = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 273 by norm_num)
  have p := Real.sqrt_nonneg (273:ℝ)
  have hu : Real.sqrt (273:ℝ) < 17 := by nlinarith
  have hl : 33/2 < Real.sqrt (273:ℝ) := by nlinarith
  unfold changeSign changeRadius
  refine ⟨by linarith,by linarith,?_⟩
  linarith only [h]

theorem change_sign_factor (a : ℝ) :
    changeSign a = (changeRadius-a)*(34-4*(a+changeRadius)) := by
  have e := change_radius_spec.2.2
  unfold changeSign at *
  linarith only [e]

theorem change_before {a : ℝ} (ha : a ≤ changeRadius) : 0 ≤ changeSign a := by
  rw [change_sign_factor]
  exact mul_nonneg (sub_nonneg.mpr ha) (by linarith [change_radius_spec.2.1])

theorem change_after {a : ℝ} (ha : changeRadius < a) (hb : a ≤ 4/17) :
    changeSign a < 0 := by
  rw [change_sign_factor]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (by linarith)

theorem split_distance {a r : ℝ} (ha : a ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (r ≤ a → distanceCost a r = 7*(1-a*r)^2) ∧
    (a ≤ r → distanceCost a r = fullDistance a r) := by
  have e := fit_two_arcs ha hr
  have he : fitEnergy a 1 r = 21*(1+r^2)+distanceCost a r := by
    simp [fitEnergy,distanceCost]
  constructor
  · intro h
    have g := e.1 h
    unfold innerArc at g
    linarith only [g,he]
  · intro h
    have g := e.2 h
    unfold outerArc innerArc at g
    unfold fullDistance
    linarith only [g,he]

theorem early_distance (a r : ℝ) :
    endExcess a*faceDen 1 r - fullDistance a r = 7/13 * changeSign a*(1-r)^2 := by
  unfold endExcess faceDen fullDistance changeSign
  ring

theorem distance_under_full {a r : ℝ} (ha : a ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    distanceCost a r ≤ fullDistance a r := by
  rcases le_total a r with h|h
  · exact ((split_distance ha hr).2 h).le
  rw [(split_distance ha hr).1 h]
  unfold fullDistance
  linarith only [sq_nonneg (r-a)]

theorem early_envelope {a : ℝ} (ha : a ≤ changeRadius) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, distanceCost a r ≤ endExcess a * faceDen 1 r) ∧
    distanceCost a 1 = endExcess a * faceDen 1 1 := by
  have hu : a ≤ 1 := by linarith [change_radius_spec.2.1]
  constructor
  · intro r hr
    apply (distance_under_full hu hr).trans
    rw [← sub_nonneg,early_distance]
    exact mul_nonneg (mul_nonneg (by norm_num) (change_before ha)) (sq_nonneg _)
  · rw [(split_distance hu (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).2 hu]
    unfold fullDistance endExcess faceDen
    ring

theorem distance_square (a r : ℝ) :
    arcExcess a*faceDen 1 r - 7*(1-a*r)^2 =
      7/273 * ((17-4*a)*r-(4-17*a))^2 := by
  unfold arcExcess faceDen
  ring

theorem distance_outer (a r : ℝ) :
    fullDistance a r * faceDen 1 a - fullDistance a a * faceDen 1 r =
      14*changeSign a*(r-a)*(1-a*r) := by
  unfold fullDistance faceDen changeSign
  ring

theorem arc_ratio_lt {a : ℝ} (ha : changeRadius < a) (hb : a ≤ 4/17) :
    0 ≤ arcRatio a ∧ arcRatio a < a := by
  have e := change_after ha hb
  unfold changeSign at e
  have hd : 0 < 17-4*a := by linarith
  refine ⟨div_nonneg (by linarith) hd.le,(div_lt_iff₀ hd).mpr ?_⟩
  linarith

theorem distance_arc_bound {a r : ℝ} (ha : changeRadius < a) (hb : a ≤ 4/17)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    distanceCost a r ≤ arcExcess a * faceDen 1 r ∧
    (distanceCost a r = arcExcess a * faceDen 1 r ↔ r = arcRatio a) := by
  have hd : 0 < 17-4*a := by linarith
  have hu : a ≤ 1 := by linarith
  have hs (x : ℝ) : 7*(1-a*x)^2 ≤ arcExcess a * faceDen 1 x := by
    rw [← sub_nonneg,distance_square]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  rcases le_or_gt r a with h|h
  · rw [(split_distance hu hr).1 h]
    refine ⟨hs r,?_⟩
    rw [eq_comm,← sub_eq_zero,distance_square,mul_eq_zero]
    have hn : (7:ℝ)/273 ≠ 0 := by norm_num
    rw [or_iff_right hn,sq_eq_zero_iff,sub_eq_zero,arcRatio,eq_div_iff hd.ne',mul_comm r]
  · rw [(split_distance hu hr).2 h.le]
    have hp : 0 < 1-a*r := by
      have hg := mul_le_mul_of_nonneg_left hr.2 (change_radius_spec.1.trans ha).le
      linarith
    have hm : 14*changeSign a*(r-a)*(1-a*r) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num) (change_after ha hb)) (sub_pos.mpr h)) hp
    have he : fullDistance a a ≤ arcExcess a * faceDen 1 a := by
      simpa [fullDistance] using hs a
    have hx : fullDistance a r < arcExcess a * faceDen 1 r := by
      apply lt_of_mul_lt_mul_right _ (faceDen_positive a).le
      linarith only [distance_outer a r,hm,mul_le_mul_of_nonneg_right he (faceDen_positive r).le]
    exact ⟨hx.le,iff_of_false hx.ne ((arc_ratio_lt ha hb).2.trans h).ne'⟩

theorem distance_antitone {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    distanceCost b r ≤ distanceCost a r := by
  have h := fit_antitone hab zero_le_one hr
  unfold fitEnergy at h
  unfold distanceCost
  exact le_of_add_le_add_left h

theorem strict_ceiling {a r : ℝ} (ha : 4/17 ≤ a) (hr : 0 < r) (hu : r ≤ 1) :
    distanceCost a r < 7/17 * faceDen 1 r := by
  have e := distance_arc_bound change_radius_spec.2.1 le_rfl
    (show r ∈ Set.Icc (0:ℝ) 1 from ⟨hr.le,hu⟩)
  rw [show arcExcess (4/17) = 7/17 by norm_num [arcExcess],
    show arcRatio (4/17) = 0 by norm_num [arcRatio]] at e
  exact (distance_antitone ha hr.le).trans_lt (lt_of_le_of_ne e.1 (mt e.2.mp hr.ne'))

theorem early_distance_eq {a r : ℝ} (ha : a ≤ changeRadius) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    distanceCost a r = endExcess a*faceDen 1 r ↔ a ≤ r ∧ (a = changeRadius ∨ r = 1) := by
  have hu : a ≤ 1 := by linarith [change_radius_spec.2.1]
  have he : fullDistance a r ≤ endExcess a*faceDen 1 r := by
    rw [← sub_nonneg,early_distance]
    exact mul_nonneg (mul_nonneg (by norm_num) (change_before ha)) (sq_nonneg _)
  constructor
  · intro e
    have hr' : a ≤ r := by
      by_contra! h
      rw [(split_distance hu hr).1 h.le] at e
      unfold fullDistance at he
      linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne),he,e]
    refine ⟨hr',?_⟩
    rw [(split_distance hu hr).2 hr'] at e
    rcases ha.eq_or_lt with eq|lt
    · exact Or.inl eq
    right
    by_contra hne
    have hs : 0 < changeSign a := by
      rw [change_sign_factor]
      exact mul_pos (sub_pos.mpr lt) (by linarith [change_radius_spec.2.1])
    have hp : 0 < 7/13 * changeSign a * (1-r)^2 :=
      mul_pos (mul_pos (by norm_num) hs) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
    linarith only [hp,early_distance a r,e]
  · rintro ⟨ha',e|e⟩
    · rw [(split_distance hu hr).2 ha']
      have h := early_distance a r
      rw [e,change_radius_spec.2.2] at h
      rw [e]
      linarith
    rw [e]
    exact (early_envelope ha).2

theorem arc_excess_margin (a : ℝ) :
    arcExcess a - 7/17 = 7*(4-17*a)^2/(273*17) := by
  unfold arcExcess
  ring

theorem excess_threshold {h : ℝ} :
    (worstExcess h = 7/17 ↔ 1/17 ≤ h) ∧
    (7/17 < worstExcess h ↔ h < 1/17) := by
  have hm := change_radius_spec.2.1
  rcases lt_or_ge h (1/17) with hh|hh
  · have he : 7/17 < worstExcess h := by
      rw [worstExcess]
      split
      next hx =>
        have hc : changeRadius < 1/8 := by
          have el := change_radius_spec.2.2
          unfold changeSign at el
          nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) (show 0 ≤ changeRadius by
            exact change_radius_spec.1.le)]
        unfold endExcess
        nlinarith [sq_nonneg (4*h-1/8)]
      next _ =>
        rw [← sub_pos,arc_excess_margin]
        exact div_pos (mul_pos (by norm_num)
          (sq_pos_of_ne_zero (by linarith))) (by norm_num)
    exact ⟨iff_of_false he.ne' hh.not_ge,iff_of_true he hh⟩
  · rw [worstExcess,ite_eq_right (show ¬ 4*h ≤ changeRadius by linarith),ite_eq_right hh.not_gt]
    exact ⟨iff_of_true rfl hh,iff_of_false (lt_irrefl _) hh.not_gt⟩

theorem excess_ceiling {h x y : ℝ} (hh : 1/17 ≤ h) (hn : x ≠ 0 ∨ y ≠ 0) :
    intervalExcess h x y < 7/17 := by
  have h0 : 0 ≤ h := by linarith
  by_cases e : x*y = 0
  · rw [excess_axis h0 hn e]
    norm_num
  apply lt_of_mul_lt_mul_right _ (faceDen_positive (jumpRatio x y)).le
  exact lt_of_le_of_lt (excess_comparison h0 e) (strict_ceiling (by linarith)
    (ratio_positive e) (jump_range hn).2)

theorem excess_approach {h : ℝ} (hh : 0 ≤ h) {b : ℝ} (hb : b < 7/17) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ b < intervalExcess h 1 r := by
  have hn := lt_min (show (0:ℝ) < 1/4 by norm_num)
    (div_pos (sub_pos.mpr hb) (show 0 < 1+4*h by linarith))
  obtain ⟨r,hr,hm⟩ := exists_between hn
  have hr1 := lt_min_iff.mp hm
  have hk := (lt_div_iff₀ (by linarith : 0 < 1+4*h)).mp hr1.2
  refine ⟨r,hr,by linarith [hr1.1],?_⟩
  have hd : faceDen 1 r ≤ 17 := by
    unfold faceDen
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1.1.le) hr.le]
  have hp : 7*(1-2*(4*h*r)) ≤ distanceCost (4*h) r := by
    by_cases hz : 0 ≤ 1-4*h*r
    · unfold distanceCost
      have e : clipped (4*h) r 1 = 1-4*h*r := max_eq_right hz
      rw [e]
      linarith only [sq_nonneg (4*h*r),sq_nonneg (clipped (4*h) 1 r)]
    · unfold distanceCost
      linarith only [not_le.mp hz,sq_nonneg (clipped (4*h) 1 r),sq_nonneg (clipped (4*h) r 1)]
  have ht := mul_le_mul_of_nonneg_left hd (excess_nonneg hh (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ r ≠ 0))
  rw [excess_aligned hr] at ht
  linarith only [ht,hp,hk,hr,mul_nonneg hh hr.le]

def excessRange (h r : ℝ) : Prop :=
  if 4*h ≤ changeRadius then 4*h ≤ r ∧ (4*h = changeRadius ∨ r = 1)
  else r = arcRatio (4*h)

theorem excess_before {h : ℝ} (hu : h < 1/17) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, distanceCost (4*h) r ≤ worstExcess h*faceDen 1 r ∧
      (distanceCost (4*h) r = worstExcess h*faceDen 1 r ↔ excessRange h r)) ∧
    ∃ r ∈ Set.Ioc (0:ℝ) 1, distanceCost (4*h) r = worstExcess h*faceDen 1 r := by
  rcases le_or_gt (4*h) changeRadius with he|he
  · rw [worstExcess,ite_eq_left he]
    refine ⟨?_,1,⟨zero_lt_one,le_rfl⟩,(early_envelope he).2⟩
    intro r hr
    rw [excessRange,ite_eq_left he]
    exact ⟨(early_envelope he).1 r hr,early_distance_eq he hr⟩
  · rw [worstExcess,ite_eq_right he.not_ge,ite_eq_left hu]
    have ha : 4*h < 4/17 := by linarith
    have hv : 0 < arcRatio (4*h) := div_pos (by linarith) (by linarith)
    have hs := (arc_ratio_lt he ha.le).2.trans (show 4*h < 1 by linarith)
    refine ⟨?_,_,⟨hv,hs.le⟩,?_⟩
    · intro r hr
      rw [excessRange,ite_eq_right he.not_ge]
      exact distance_arc_bound he ha.le hr
    · exact ((distance_arc_bound he ha.le ⟨hv.le,hs.le⟩).2).mpr rfl

theorem sharp_excess {h : ℝ} (hh : 0 ≤ h) :
    IsLUB (excesses h) (worstExcess h) ∧
      (worstExcess h ∈ excesses h ↔ h < 1/17) := by
  rcases lt_or_ge h (1/17) with hu|hu
  · obtain ⟨hbound,r,hr,he⟩ := excess_before hu
    have ht : worstExcess h ∈ excesses h := by
      refine ⟨1,r,Or.inl one_ne_zero,?_⟩
      apply mul_right_cancel₀ (faceDen_positive r).ne'
      rw [excess_aligned hr.1,he]
    refine ⟨⟨?_,fun _ hb => hb ht⟩,iff_of_true ht hu⟩
    rintro _ ⟨x,y,hn,rfl⟩
    by_cases hz : x*y = 0
    · rw [excess_axis hh hn hz]
      exact le_trans (by norm_num) ((excess_threshold).2.mpr hu).le
    apply le_of_mul_le_mul_right _ (faceDen_positive (jumpRatio x y))
    exact (excess_comparison hh hz).trans (hbound _ (jump_range hn)).1
  rw [(excess_threshold).1.mpr hu]
  refine ⟨⟨?_,?_⟩,iff_of_false ?_ hu.not_gt⟩
  · rintro _ ⟨x,y,hn,rfl⟩
    exact (excess_ceiling hu hn).le
  · intro b hb
    apply le_of_not_gt
    intro ht
    obtain ⟨r,_,_,hr⟩ := excess_approach hh ht
    exact hr.not_ge (hb ⟨1,r,Or.inl one_ne_zero,rfl⟩)
  · rintro ⟨x,y,hn,he⟩
    exact (excess_ceiling hu hn).ne he.symm

theorem excess_active_iff {h x y : ℝ} (hh : 0 ≤ h) (hu : h < 1/17) (hn : x ≠ 0 ∨ y ≠ 0) :
    intervalExcess h x y = worstExcess h ↔ 0 < x*y ∧ excessRange h (jumpRatio x y) := by
  have hw : 0 < worstExcess h := lt_trans (by norm_num) (excess_threshold.2.mpr hu)
  by_cases hz : x*y = 0
  · rw [excess_axis hh hn hz,hz]
    exact iff_of_false hw.ne (fun he => lt_irrefl _ he.1)
  have e := excess_scaled hz h
  rw [(jump_fold hn (4*h)).2] at e
  have he := (excess_before hu).1 _ (jump_range hn)
  have hp := sq_pos_of_pos (jump_scale hn)
  constructor
  · intro eq
    rw [eq] at e
    have ha : 0 < x*y := by
      by_contra! hle
      have hx := hle.lt_of_ne hz
      rw [abs_of_neg hx] at e
      linarith only [e,mul_neg_of_pos_of_neg hw hx,mul_le_mul_of_nonneg_left he.1 hp.le]
    rw [abs_of_pos ha,sub_self,mul_zero,add_zero] at e
    refine ⟨ha,he.2.mp ?_⟩
    apply mul_left_cancel₀ hp.ne'
    linarith only [e]
  · rintro ⟨ha,hb⟩
    rw [he.2.mpr hb,← (jump_fold hn (4*h)).2] at e
    apply mul_right_cancel₀ (den_strict hn).ne'
    rw [e,(jump_fold hn (4*h)).2,abs_of_pos ha]
    ring

theorem pointwise_exact {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ h ≥ H, intervalExcess h x y = 0 := by
  by_cases hz : x*y = 0
  · exact ⟨0,le_rfl,fun _ hh => excess_axis hh hn hz⟩
  have hp : 0 < 4 * jumpRatio x y := mul_pos (by norm_num) (ratio_positive hz)
  have h0 := (div_pos zero_lt_one hp).le
  refine ⟨1/(4*jumpRatio x y),h0,?_⟩
  intro h hh
  apply (excess_zero_iff (h0.trans hh) hz).mpr
  linarith only [(div_le_iff₀ hp).mp hh]

/-- Eventual equality on every ray, with a fixed obstruction on the unit max-norm sphere. -/
theorem not_uniform :
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → ∃ H : ℝ, 0 ≤ H ∧ ∀ h ≥ H, intervalExcess h x y = 0) ∧
    ∀ h : ℝ, 0 ≤ h → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1/3 < intervalExcess h 1 r :=
  ⟨fun _ _ hn => pointwise_exact hn,fun _ hh => excess_approach hh (by norm_num)⟩

open Filter Topology in
theorem excess_limit {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun r => intervalExcess h 1 r) (𝓝[>] (0:ℝ)) (𝓝 (7/17)) ∧
      intervalExcess h 1 0 = 0 := by
  refine ⟨?_,excess_axis hh (Or.inl one_ne_zero) (mul_zero 1)⟩
  have hc : ContinuousAt (fun r => distanceCost (4*h) r / faceDen 1 r) (0:ℝ) := by
    apply ContinuousAt.div _ _ (faceDen_positive 0).ne'
    · unfold distanceCost clipped
      fun_prop
    · unfold faceDen
      fun_prop
  have hz : distanceCost (4*h) 0 / faceDen 1 0 = 7/17 := by
    unfold distanceCost clipped faceDen
    rw [mul_one,max_eq_left (show 0-4*h ≤ 0 by linarith)]
    norm_num
  rw [← hz]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ((eq_div_iff (faceDen_positive r).ne').mpr (excess_aligned hr h)).symm

/-! Cones away from the axes and the directions approaching an axis. -/

def coneExcesses (h d : ℝ) : Set ℝ :=
  {v | ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ d ≤ jumpRatio x y ∧ v = intervalExcess h x y}

theorem distance_tail {a r : ℝ} (ha : 1 ≤ a) (hr : r ≤ 1) :
    distanceCost a r = 7*(max 0 (1-a*r))^2 := by
  unfold distanceCost clipped
  rw [mul_one,max_eq_left (sub_nonpos.mpr (hr.trans ha))]
  ring

theorem cone_identity (a d r : ℝ) :
    faceDen 1 r * (1-a*d)^2 - faceDen 1 d * (1-a*r)^2 =
    (r-d) * ((34*a-8)*(1-a*d)*(1-a*r) + faceDen a 1 * ((r-d)+2*d*(1-a*r))) := by
  unfold faceDen
  ring

theorem distance_order {a d r : ℝ} (ha : 1 ≤ a) (hd : 0 < d)
    (hr : r ∈ Set.Icc d 1) :
    distanceCost a r * faceDen 1 d ≤ distanceCost a d * faceDen 1 r := by
  rw [distance_tail ha hr.2,distance_tail ha (hr.1.trans hr.2)]
  by_cases hv : 0 ≤ 1-a*r
  · have hu : 0 ≤ 1-a*d := by
      linarith only [hv,mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ a by linarith)]
    rw [max_eq_right hu,max_eq_right hv]
    have hp := den_strict (Or.inr one_ne_zero : a ≠ 0 ∨ (1:ℝ) ≠ 0)
    have hq : 0 ≤ 34*a-8 := by linarith
    have ht : 0 ≤ r-d := sub_nonneg.mpr hr.1
    have hn := mul_nonneg ht (add_nonneg (mul_nonneg (mul_nonneg hq hu) hv)
      (mul_nonneg hp.le (add_nonneg ht (mul_nonneg (by positivity : 0 ≤ 2*d) hv))))
    linarith only [hn,cone_identity a d r]
  · rw [max_eq_left (not_le.mp hv).le]
    have := faceDen_positive r
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 7)
      (sq_nonneg (max 0 (1-a*d)))) this.le

theorem cone_maximum {h d : ℝ} (hh : 1/4 ≤ h) (hd : 0 < d) (hd1 : d ≤ 1) :
    IsGreatest (coneExcesses h d) (intervalExcess h 1 d) ∧
      intervalExcess h 1 d = 7*(max 0 (1-4*h*d))^2 / faceDen 1 d ∧
      (intervalExcess h 1 d = 0 ↔ 1 ≤ 4*h*d) := by
  have ha : 1 ≤ 4*h := by linarith
  have h0 : 0 ≤ h := by linarith
  have he : jumpRatio 1 d = d := by
    rw [jumpRatio,abs_one,abs_of_pos hd,min_eq_right hd1,max_eq_left hd1,div_one]
  refine ⟨⟨⟨1,d,Or.inl one_ne_zero,he.ge,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨x,y,hn,hr,rfl⟩
    by_cases hz : x*y = 0
    · rw [excess_axis h0 hn hz]
      exact excess_nonneg h0 (Or.inl one_ne_zero)
    have hu := distance_order ha hd (show jumpRatio x y ∈ Set.Icc d 1 from ⟨hr,(jump_range hn).2⟩)
    apply le_of_mul_le_mul_right _ (faceDen_positive (jumpRatio x y))
    apply le_of_mul_le_mul_right _ (faceDen_positive d)
    have hl := mul_le_mul_of_nonneg_right (excess_comparison h0 hz) (faceDen_positive d).le
    rw [← excess_aligned hd h] at hu
    linarith only [hu,hl]
  · exact (eq_div_iff (faceDen_positive d).ne').mpr ((excess_aligned hd h).trans
      (distance_tail ha hd1))
  · rw [excess_zero_iff h0 (mul_ne_zero one_ne_zero hd.ne'),he]

def scaledExcess (h t : ℝ) := intervalExcess h 1 (t/(4*h))
def profile (t : ℝ) := if t = 0 then 0 else 7*(1-t)^2/17
def correction (t : ℝ) := 14*t*(1-t)^2/289

theorem scaled_identity {h t : ℝ} (hh : 1/4 ≤ h) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    scaledExcess h t = 7*(1-t)^2 / faceDen 1 (t/(4*h)) := by
  have hp : 0 < 4*h := by linarith
  have hu := (div_le_iff₀ hp).mpr (show t ≤ 1*(4*h) by linarith [ht.2])
  rw [scaledExcess,(cone_maximum hh (div_pos ht.1 hp) hu).2.1,
    mul_div_cancel₀ t hp.ne',max_eq_right (sub_nonneg.mpr ht.2)]

theorem profile_identity {h t r : ℝ} (hh : 1/4 ≤ h) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (hr : r = t/(4*h)) :
    h*(scaledExcess h t - profile t) * (68*faceDen 1 r) = 7*t*(1-t)^2*(8-17*r) := by
  have hp : 0 < 4*h := by linarith
  have eq := (eq_div_iff hp.ne').mp hr
  have hd := faceDen_positive r
  have ev := (eq_div_iff hd.ne').mp (show scaledExcess h t = _ by
    rw [scaled_identity hh ht,← hr])
  rw [profile,ite_eq_right ht.1.ne']
  unfold faceDen at ev ⊢
  linear_combination 68*h*ev + 7*(1-t)^2*(8-17*r)*eq

def scaledDifference (h t : ℝ) := h*(scaledExcess h t - profile t)

theorem profile_all {h t : ℝ} (hh : 1/4 ≤ h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    scaledDifference h t * (68*faceDen 1 (t/(4*h))) =
      7*t*(1-t)^2*(8-17*(t/(4*h))) := by
  rcases ht.1.eq_or_lt with eq|hp
  · rw [← eq,scaledDifference,scaledExcess,zero_div,
      excess_axis (show 0 ≤ h by linarith) (Or.inl one_ne_zero) (mul_zero _),profile]
    norm_num
  exact profile_identity hh ⟨hp,ht.2⟩ rfl

/-- The finite profile lies above its limit on the entire interval exactly from 17/32. -/
theorem profile_side {h : ℝ} (hh : 1/4 ≤ h) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, profile t ≤ scaledExcess h t) ↔ 17/32 ≤ h := by
  have hp : 0 < 4*h := by linarith
  have h0 : 0 < h := by linarith
  constructor
  · intro he
    by_contra! hlt
    obtain ⟨t,hm,hu⟩ := exists_between (show 32*h/17 < 1 by linarith)
    have ht : 0 < t := by linarith
    have hn : (8:ℝ)/17 < t/(4*h) := (lt_div_iff₀ hp).mpr (by linarith)
    have hv := mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr (he t ⟨ht.le,hu.le⟩)))
      (mul_pos (by norm_num : (0:ℝ) < 68) (faceDen_positive (t/(4*h)))).le
    rw [← scaledDifference,profile_all hh ⟨ht.le,hu.le⟩] at hv
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < 7*t*(1-t)^2)
      (show 8-17*(t/(4*h)) < 0 by linarith)).not_ge hv
  · intro he t ht
    have hn : t/(4*h) ≤ 8/17 := (div_le_iff₀ hp).mpr (by linarith [ht.2])
    have hv := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 7) ht.1)
      (sq_nonneg (1-t))) (show 0 ≤ 8-17*(t/(4*h)) by linarith)
    rw [← profile_all hh ht] at hv
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left hv (mul_pos (by norm_num) (faceDen_positive _))) h0)

theorem correction_identity {h t : ℝ} (hh : 1/4 ≤ h) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : r = t/(4*h)) :
    (correction t - scaledDifference h t)*(1156*faceDen 1 r) =
      7*t*(1-t)^2*r*(225+136*r) := by
  have eq := profile_all hh ht
  rw [← hr] at eq
  unfold correction faceDen
  unfold faceDen at eq
  linear_combination -17*eq

theorem correction_peak {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    correction t ≤ 56/7803 ∧ (correction t = 56/7803 ↔ t = 1/3) := by
  have he : 56/7803 - correction t = 14/7803*(4-3*t)*(3*t-1)^2 := by
    unfold correction
    ring
  have hp : 0 < 14/7803*(4-3*t) := mul_pos (by norm_num) (by linarith [ht.2])
  refine ⟨sub_nonneg.mp (he.ge.trans' (mul_nonneg hp.le (sq_nonneg _))),?_⟩
  rw [← sub_eq_zero,← neg_eq_zero,neg_sub,he,mul_eq_zero,or_iff_right hp.ne',sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- Uniform first-order expansion, including the isolated value at the origin. -/
theorem correction_uniform {h t : ℝ} (hh : 1 ≤ h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ scaledDifference h t ∧ scaledDifference h t ≤ correction t ∧
      correction t - scaledDifference h t ≤ 1/(500*h) := by
  have hp : 0 < 4*h := by linarith
  have h0 : 0 < h := by linarith
  have hh' : 1/4 ≤ h := by linarith
  let r := t/(4*h)
  have hr : 0 ≤ r := div_nonneg ht.1 hp.le
  have hr1 : r ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith [ht.2])
  have he : 4*h*r = t := mul_div_cancel₀ t hp.ne'
  have eq := correction_identity hh' ht (r := r) rfl
  have hd : 16 ≤ faceDen 1 r := by
    unfold faceDen
    nlinarith [sq_nonneg (17*r-4)]
  have hv : 0 ≤ 7*t*(1-t)^2 := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sq_nonneg _)
  have hf : 0 < 1156*faceDen 1 r := by linarith
  refine ⟨mul_nonneg h0.le (sub_nonneg.mpr ((profile_side hh').mpr (by linarith) t ht)),
    sub_nonneg.mp (nonneg_of_mul_nonneg_left (eq.ge.trans'
      (mul_nonneg (mul_nonneg hv hr) (by linarith))) hf),?_⟩
  apply (le_div_iff₀ (by positivity : 0 < 500*h)).mpr
  apply le_of_mul_le_mul_right _ hf
  have hu : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hm : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have hs := mul_le_mul (mul_self_le_mul_self hu hm) (show 225+136*r ≤ 259 by linarith)
    (show 0 ≤ 225+136*r by linarith) (by norm_num)
  calc
    _ = 875*(t*(1-t)*(t*(1-t))*(225+136*r)) := by
      linear_combination 500*h*eq + 875*t*(1-t)^2*(225+136*r)*he
    _ ≤ _ := by linarith only [hs,hd]

def scaledDiscrepancies (h : ℝ) : Set ℝ :=
  {z | ∃ t ∈ Set.Icc (0:ℝ) 1, z = h*|scaledExcess h t - profile t|}

theorem scaled_absolute {h t : ℝ} (hh : 1 ≤ h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    h*|scaledExcess h t - profile t| = scaledDifference h t := by
  rw [abs_of_nonneg (sub_nonneg.mpr ((profile_side (by linarith : 1/4 ≤ h)).mpr
    (by linarith) t ht))]
  rfl

theorem profile_uniform {h t : ℝ} (hh : 1 ≤ h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |scaledExcess h t - profile t| ≤ (56/7803)/h ∧
    |scaledExcess h t - profile t - correction t/h| ≤ 1/(500*h^2) := by
  have hp : 0 < h := by linarith
  obtain ⟨_,he,hu⟩ := correction_uniform hh ht
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [mul_comm,scaled_absolute hh ht]
    exact he.trans (correction_peak ht).1
  · apply le_of_mul_le_mul_right _ hp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne',
      mul_comm _ h,← scaledDifference,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact hu.trans_eq (by field_simp)

theorem sharp_profile_bracket {h : ℝ} (hh : 1 ≤ h) :
    56/7803 - 1/(500*h) ≤ sSup (scaledDiscrepancies h) ∧
      sSup (scaledDiscrepancies h) ≤ 56/7803 := by
  have hu : 56/7803 ∈ upperBounds (scaledDiscrepancies h) := by
    rintro _ ⟨t,ht,rfl⟩
    rw [scaled_absolute hh ht]
    exact (correction_uniform hh ht).2.1.trans (correction_peak ht).1
  have ht : (1:ℝ)/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hm : scaledDifference h (1/3) ∈ scaledDiscrepancies h :=
    ⟨_,ht,(scaled_absolute hh ht).symm⟩
  have hs := le_csSup (show BddAbove (scaledDiscrepancies h) from ⟨_,hu⟩) hm
  exact ⟨by linarith only [hs,(correction_peak ht).2.mpr rfl,(correction_uniform hh ht).2.2],
    csSup_le ⟨_,hm⟩ fun _ hz => hu hz⟩

open Filter Topology in
theorem sharp_profile_limit :
    Tendsto (fun h => sSup (scaledDiscrepancies h)) atTop (𝓝 (56/7803)) ∧
    Tendsto (fun h => scaledDifference h (1/3)) atTop (𝓝 (56/7803)) := by
  have hz : Tendsto (fun h : ℝ => 1/(500*h)) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_comm, one_div] using
      (tendsto_inv_atTop_zero.comp
        ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const
          (by norm_num : (0:ℝ) < 500)))
  have hd : Tendsto (fun h : ℝ => 56/7803 - 1/(500*h)) atTop (𝓝 (56/7803)) := by
    simpa using (tendsto_const_nhds (x := (56:ℝ)/7803)).sub hz
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with h hh using (sharp_profile_bracket hh).1
    · filter_upwards [eventually_ge_atTop 1] with h hh using (sharp_profile_bracket hh).2
  · have ht : (1:ℝ)/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
    have he := (correction_peak ht).2.mpr rfl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with h hh
      linarith only [he,(correction_uniform hh ht).2.2]
    · filter_upwards [eventually_ge_atTop 1] with h hh using (correction_uniform hh ht).2.1.trans_eq he

/-! Comparison with the scalar filter of Dittmer et al., Theorem 4.2 (4.22).
    This uses the filter formula only, with a positive regularization parameter. -/

def softFilter (α σ : ℝ) :=
  if 2*Real.sqrt α ≤ σ then 1 else σ/(2*Real.sqrt α)

theorem soft_residual {h : ℝ} (hh : 0 < h) (σ : ℝ) :
    1 - softFilter (1/(64*h^2)) σ = max 0 (1-4*h*σ) := by
  have he : 2*Real.sqrt (1/(64*h^2)) = 1/(4*h) := by
    rw [show 1/(64*h^2) = (1/(8*h))^2 by ring,Real.sqrt_sq (by positivity)]
    ring
  rw [softFilter,he]
  split
  next hx =>
    rw [max_eq_left (sub_nonpos.mpr (by
      linarith only [(div_le_iff₀ (by positivity : 0 < 4*h)).mp hx]))]
    ring
  next hx =>
    rw [max_eq_right (sub_nonneg.mpr (by
      linarith only [(lt_div_iff₀ (by positivity : 0 < 4*h)).mp (not_le.mp hx)]))]
    rw [div_div_eq_mul_div,div_one]
    ring

theorem filter_identity {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    let F := softFilter (1/(64*h^2))
    intervalExcess h 1 r * faceDen 1 r =
      7*(r^2*(1-F (1/r))^2 + (1-F r)^2) := by
  dsimp only
  have he : r * max 0 (1-4*h*(1/r)) = max 0 (r-4*h) := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero,mul_sub,mul_one,
      mul_left_comm r (4*h),mul_div_cancel₀ _ hr.ne',mul_one]
  rw [excess_aligned hr,soft_residual hh,soft_residual hh,← mul_pow,he]
  simp [distanceCost,clipped]

/-- The fixed optimizer has a flat quotient at and beyond the opening threshold. -/
theorem fixed_active_iff {h x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) :
    windowRatio (bestEntry h) (bestEntry h) x y = fixedValue h ↔
      1/8 ≤ h ∨ x = y := by
  have hp := jointMin_pos x y hn
  rw [windowRatio,div_eq_iff hp.ne']
  rcases le_or_gt (1/8) h with ht|ht
  · rw [fixed_threshold.mpr ht,bestEntry,min_eq_right ht]
    apply iff_of_true _ (Or.inl ht)
    have he := end_slack (1/2) x y
    rw [printed_denominator] at he
    norm_num [endValue] at he
    linarith only [he]
  · rw [or_iff_right ht.not_ge,bestEntry,min_eq_left ht.le,fixedValue,ite_eq_left ht.le]
    have he := end_slack (4*h) x y
    rw [printed_denominator,show 1/2+4*h/4 = 1/2+h by ring] at he
    have hu : 0 < 14*(8-4*h)*(1-2*(4*h))/13 :=
      div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by norm_num)
    constructor
    · intro eq
      by_contra hne
      linarith only [he,eq,mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
    · intro eq
      rw [eq,sub_self] at he
      rw [eq]
      linarith only [he]

/-! Location of the peak at finite width. The parameter k is 1/(4h). -/

def peakNumerator (k t : ℝ) := t*(1-t)^2*(8-17*(k*t))
def profileSlopeCost (r : ℝ) := 225+272*r-289*r^2
def profileStationary (k t : ℝ) :=
  (1-3*t)*(8-17*(k*t))*faceDen 1 (k*t) - k*t*(1-t)*profileSlopeCost (k*t)

theorem small_ratio_bounds {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/4)) :
    3 ≤ 8-17*r ∧ 16 ≤ faceDen 1 r ∧ 0 < profileSlopeCost r ∧ profileSlopeCost r ≤ 293 := by
  unfold faceDen profileSlopeCost
  have h := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  refine ⟨by linarith [hr.2],by nlinarith [sq_nonneg (17*r-4)],?_,?_⟩
  · nlinarith [hr.1]
  · nlinarith [hr.2]

theorem scaled_range {k t : ℝ} (hk : k ∈ Set.Ioc (0:ℝ) (1/4))
    (ht : t ∈ Set.Icc (0:ℝ) 1) : k*t ∈ Set.Icc (0:ℝ) (1/4) :=
  ⟨mul_nonneg hk.1.le ht.1,(mul_le_of_le_one_right hk.1.le ht.2).trans hk.2⟩

theorem finite_peak_root {k : ℝ} (hk : k ∈ Set.Ioc (0:ℝ) (1/4)) :
    ∃ u ∈ Set.Ioo (0:ℝ) (1/3), profileStationary k u = 0 := by
  have lo : 0 < profileStationary k 0 := by
    norm_num [profileStationary,faceDen]
  have hi : profileStationary k (1/3) < 0 := by
    have hp := (small_ratio_bounds (scaled_range hk
      (show (1:ℝ)/3 ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩))).2.2.1
    have hz := hk.1
    rw [profileStationary,show (1:ℝ)-3*(1/3)=0 by norm_num,zero_mul,zero_mul,zero_sub]
    exact neg_neg_of_pos (mul_pos (mul_pos (by positivity) (by norm_num)) hp)
  have hc : Continuous (profileStationary k) := by
    unfold profileStationary profileSlopeCost faceDen
    fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/3)
    hc.continuousOn (Set.mem_Icc.mpr ⟨hi.le,lo.le⟩)
  refine ⟨u,⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact lo.ne he.symm
  · intro eq
    exact hi.ne (eq ▸ he)

def peakSlack (k u t : ℝ) :=
  17*k^2*peakNumerator k u + faceDen 1 (k*u) *
    (16-8*(t+2*u)+17*k*((t+u-1)^2+2*u^2-2*u))

theorem peak_cross (k u t : ℝ) :
    peakNumerator k u * faceDen 1 (k*t) - peakNumerator k t * faceDen 1 (k*u) =
    (t-u)^2 * peakSlack k u t - (t-u)*(1-u)*profileStationary k u := by
  unfold peakSlack peakNumerator profileStationary profileSlopeCost faceDen
  ring

theorem peak_slack_pos {k u t : ℝ} (hk : k ∈ Set.Ioc (0:ℝ) (1/4))
    (hu : u ∈ Set.Ioo (0:ℝ) (1/3)) (ht : t ≤ 1) : 0 < peakSlack k u t := by
  have hf := (small_ratio_bounds (scaled_range hk
    (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu.1.le,by linarith [hu.2]⟩))).1
  have hn : 0 ≤ peakNumerator k u :=
    mul_nonneg (mul_nonneg hu.1.le (sq_nonneg _)) (by linarith)
  have he : 0 ≤ (t+u-1)^2+2*u^2-2*u+1/2 := by
    nlinarith [sq_nonneg (t+u-1),sq_nonneg (u-1/2)]
  unfold peakSlack
  apply add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hn)
  apply mul_pos (faceDen_positive _)
  linarith only [mul_nonneg hk.1.le he,hk.2,ht,hu.2]

theorem inverse_width {h : ℝ} (hh : 1 ≤ h) :
    1/(4*h) ∈ Set.Ioc (0:ℝ) (1/4) := by
  have hp : 0 < 4*h := by linarith
  exact ⟨div_pos zero_lt_one hp,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem finite_profile_eq {h t : ℝ} (hh : 1 ≤ h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    scaledDifference h t * (68*faceDen 1 (1/(4*h)*t)) = 7*peakNumerator (1/(4*h)) t := by
  have e := profile_all (show 1/4 ≤ h by linarith) ht
  rw [show t/(4*h) = 1/(4*h)*t by ring] at e
  unfold peakNumerator
  linarith only [e]

theorem finite_strict_peak {h u : ℝ} (hh : 1 ≤ h) (hu : u ∈ Set.Ioo (0:ℝ) (1/3))
    (he : profileStationary (1/(4*h)) u = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hne : t ≠ u) :
    scaledDifference h t < scaledDifference h u := by
  let k := 1/(4*h)
  have hp := peak_cross k u t
  rw [show profileStationary k u = 0 from he,mul_zero,sub_zero] at hp
  have hr := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (peak_slack_pos (inverse_width hh) hu ht.2)
  have hv := finite_profile_eq hh (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu.1.le,by linarith [hu.2]⟩)
  have hw := finite_profile_eq hh ht
  apply lt_of_mul_lt_mul_right _ (mul_pos (faceDen_positive (k*t)) (faceDen_positive (k*u))).le
  dsimp [k] at hp ⊢
  linarith only [hp,hr,congrArg (fun x => x*faceDen 1 (1/(4*h)*t)) hv,
    congrArg (fun x => x*faceDen 1 (1/(4*h)*u)) hw]

def profileMaximizer (h u : ℝ) : Prop :=
  u ∈ Set.Icc (0:ℝ) 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, scaledDifference h t ≤ scaledDifference h u

theorem finite_peak_characterization {h : ℝ} (hh : 1 ≤ h) :
    (∃! u, profileMaximizer h u) ∧
    ∀ u, profileMaximizer h u ↔
      u ∈ Set.Ioo (0:ℝ) (1/3) ∧ profileStationary (1/(4*h)) u = 0 := by
  obtain ⟨u,hu,he⟩ := finite_peak_root (inverse_width hh)
  have hm : profileMaximizer h u := by
    refine ⟨⟨hu.1.le,by linarith [hu.2]⟩,?_⟩
    intro t ht
    rcases eq_or_ne t u with rfl|hne
    · exact le_rfl
    · exact (finite_strict_peak hh hu he ht hne).le
  have unique : ∀ t, profileMaximizer h t → t = u := by
    intro t ht
    exact Classical.byContradiction fun hn => (finite_strict_peak hh hu he ht.1 hn).not_ge (ht.2 _ hm.1)
  refine ⟨⟨u,hm,unique⟩,?_⟩
  intro t
  constructor
  · intro ht
    rw [unique t ht]
    exact ⟨hu,he⟩
  · rintro ⟨ht,et⟩
    by_cases eq : u = t
    · exact eq ▸ hm
    exact False.elim ((finite_strict_peak hh ht et hm.1 eq).not_ge
      (hm.2 t ⟨ht.1.le,by linarith [ht.2]⟩))

def displacementLaw (u r : ℝ) :=
  u*(1-u)*profileSlopeCost r / (12*(8-17*r)*faceDen 1 r)

theorem peak_displacement {h u : ℝ} (hh : 1 ≤ h) (hm : profileMaximizer h u) :
    h*(1/3-u) = displacementLaw u (1/(4*h)*u) ∧
    0 < 1/3-u ∧ 1/3-u ≤ 1/h := by
  obtain ⟨hu,he⟩ := ((finite_peak_characterization hh).2 u).mp hm
  let r := 1/(4*h)*u
  obtain ⟨ha,hb,_,hc⟩ := small_ratio_bounds (scaled_range (inverse_width hh) hm.1)
  have hp : 0 < h := by linarith
  have hr : 4*h*r = u := by unfold r; field_simp
  have hd : 576 ≤ 12*(8-17*r)*faceDen 1 r := by
    dsimp [r]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have heq : h*(1/3-u) = displacementLaw u r := by
    unfold displacementLaw
    apply (eq_div_iff (show 12*(8-17*r)*faceDen 1 r ≠ 0 by linarith)).mpr
    change (1-3*u)*(8-17*r)*faceDen 1 r - r*(1-u)*profileSlopeCost r = 0 at he
    linear_combination 4*h*he + (1-u)*profileSlopeCost r*hr
  refine ⟨heq,sub_pos.mpr hu.2,?_⟩
  rw [le_div_iff₀ hp,mul_comm,heq,displacementLaw]
  apply (div_le_iff₀ (by linarith : 0 < 12*(8-17*r)*faceDen 1 r)).mpr
  have hl : 0 ≤ u*(1-u) := mul_nonneg hu.1.le (sub_nonneg.mpr hm.1.2)
  have ht : u*(1-u) ≤ 1 := by nlinarith [sq_nonneg (u-1/2)]
  have hv := mul_le_mul_of_nonneg_left hc hl
  dsimp [r] at hd ⊢
  linarith only [hd,ht,hv]

open Filter Topology in
theorem finite_peak_limit (u : ℝ → ℝ) (hu : ∀ h ≥ 1, profileMaximizer h (u h)) :
    Tendsto u atTop (𝓝 (1/3)) ∧
    Tendsto (fun h => h*(1/3-u h)) atTop (𝓝 (25/816)) := by
  have hz : Tendsto (fun h : ℝ => 1/h) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0))
  have hd : Tendsto (fun h : ℝ => (1:ℝ)/3 - 1/h) atTop (𝓝 (1/3)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/3)).sub hz
  have hm : Tendsto u atTop (𝓝 (1/3)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with h hh
      linarith only [(peak_displacement hh (hu h hh)).2.2]
    · filter_upwards [eventually_ge_atTop 1] with h hh
      linarith only [(peak_displacement hh (hu h hh)).2.1]
  have hr : Tendsto (fun h : ℝ => 1/(4*h)*u h) atTop (𝓝 0) := by
    simpa [one_div,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using
      ((hz.mul_const ((4:ℝ)⁻¹)).mul hm)
  have hc : Tendsto (fun h => displacementLaw (u h) (1/(4*h)*u h)) atTop
      (𝓝 (displacementLaw (1/3) 0)) := by
    have c (x : ℝ) := tendsto_const_nhds (x := x) (f := (atTop : Filter ℝ))
    have hn := (hm.mul ((c 1).sub hm)).mul
      (((c 225).add ((c 272).mul hr)).sub ((c 289).mul (hr.pow 2)))
    have hd' := ((c 12).mul ((c 8).sub ((c 17).mul hr))).mul
      (((c 17).mul (((c 1).pow 2).add (hr.pow 2))).sub (((c 8).mul (c 1)).mul hr))
    exact hn.div hd' (by norm_num [faceDen])
  have hv : displacementLaw (1/3) 0 = 25/816 := by
    norm_num [displacementLaw,profileSlopeCost,faceDen]
  refine ⟨hm,?_⟩
  rw [← hv]
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  exact (peak_displacement hh (hu h hh)).1.symm

def peakFactor (r : ℝ) := (8-17*r)*faceDen 1 r

theorem factor_order {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1/4) (he : r < s) :
    peakFactor s < peakFactor r ∧ profileSlopeCost r < profileSlopeCost s := by
  have hs0 : 0 ≤ s := hr.trans he.le
  have e : peakFactor r - peakFactor s =
      (s-r)*(353-272*(s+r)+289*(r^2+r*s+s^2)) := by
    unfold peakFactor faceDen
    ring
  have f : profileSlopeCost s - profileSlopeCost r = (s-r)*(272-289*(s+r)) := by
    unfold profileSlopeCost
    ring
  rw [← sub_pos,← sub_pos (b := profileSlopeCost r),e,f]
  exact ⟨mul_pos (sub_pos.mpr he) (by nlinarith [mul_nonneg hr hs0]),
    mul_pos (sub_pos.mpr he) (by linarith)⟩

theorem finite_peak_moves {h j u v : ℝ} (hh : 1 ≤ h) (hj : h < j)
    (hu : profileMaximizer h u) (hv : profileMaximizer j v) :
    u < v := by
  obtain ⟨ht,et⟩ := ((finite_peak_characterization hh).2 _).mp hu
  obtain ⟨hw,ew⟩ := ((finite_peak_characterization (hh.trans hj.le)).2 _).mp hv
  by_contra! hle
  let r := 1/(4*j)*v
  let s := 1/(4*h)*u
  have hr : 0 < r := mul_pos (inverse_width (hh.trans hj.le)).1 hw.1
  have hs := scaled_range (inverse_width hh) hu.1
  have hq : r < s := by
    exact (mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt
      (show 0 < 4*h by linarith) (show 4*h < 4*j by linarith)) hw.1).trans_le
      (mul_le_mul_of_nonneg_left hle (inverse_width hh).1.le)
  obtain ⟨hA,hK⟩ := factor_order hr.le hs.2 hq
  obtain ⟨ha,hb,_,_⟩ := small_ratio_bounds hs
  have hp : 0 < peakFactor s := mul_pos (by dsimp [s]; linarith) (faceDen_positive _)
  have hn := (small_ratio_bounds ⟨hr.le,hq.le.trans hs.2⟩).2.2.1
  have lhs : (1-3*u)*peakFactor s < (1-3*v)*peakFactor r :=
    (mul_le_mul_of_nonneg_right (by linarith : 1-3*u ≤ 1-3*v) hp.le).trans_lt
      (mul_lt_mul_of_pos_left hA (by linarith [hw.2]))
  have rhs : r*(1-v)*profileSlopeCost r < s*(1-u)*profileSlopeCost s := by
    have e : r*(1-v) ≤ s*(1-u) := by
      have p : v*(1-v) ≤ u*(1-u) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1-u-v by linarith [ht.2,hw.2])]
      dsimp [r,s]
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul (one_div_le_one_div_of_le (by linarith) (by linarith))
        p (mul_nonneg hw.1.le (by linarith [hw.2])) (inverse_width hh).1.le
    exact (mul_le_mul_of_nonneg_right e hn.le).trans_lt
      (mul_lt_mul_of_pos_left hK (mul_pos (hr.trans hq) (by linarith [ht.2])))
  change (1-3*u)*(8-17*s)*faceDen 1 s - s*(1-u)*profileSlopeCost s = 0 at et
  change (1-3*v)*(8-17*r)*faceDen 1 r - r*(1-v)*profileSlopeCost r = 0 at ew
  unfold peakFactor at lhs
  linarith only [et,ew,lhs,rhs]

/-- Exact remainder after the first displacement term. -/
theorem displacement_remainder {h u : ℝ} (hh : 1 ≤ h) (hm : profileMaximizer h u) :
    3264*h*(h*(1/3-u)-25/816) =
    4*(h*(1/3-u))*(642*u-75) + u^3*(272-289*(1/(4*h)*u)) := by
  have he := (((finite_peak_characterization hh).2 u).mp hm).2
  have hp : 0 < h := by linarith
  unfold profileStationary profileSlopeCost faceDen at he
  linear_combination (norm := (field_simp; ring)) 8*h^2*he

theorem scaled_shift_above {h u : ℝ} (hh : 1 ≤ h) (hm : profileMaximizer h u) :
    25/816 < h*(1/3-u) := by
  obtain ⟨e,hp,_⟩ := peak_displacement hh hm
  obtain ⟨ha,hb,_,hc⟩ := small_ratio_bounds (scaled_range (inverse_width hh) hm.1)
  have hd : 576 ≤ 12*(8-17*(1/(4*h)*u))*faceDen 1 (1/(4*h)*u) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hi : 0 < h := by linarith
  have hu := (((finite_peak_characterization hh).2 u).mp hm).1.1
  have hs : h*(1/3-u) ≤ 1/6 := by
    rw [e,displacementLaw]
    apply (div_le_iff₀ (by linarith)).mpr
    have hx : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
    have hy := mul_le_mul_of_nonneg_left hc
      (mul_nonneg hu.le (sub_nonneg.mpr hm.1.2))
    linarith only [hx,hy,hd]
  have hv : 0 < 642*u-75 := by nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  have ht := (scaled_range (inverse_width hh) hm.1).2
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ 3264*h by positivity)
  rw [displacement_remainder hh hm]
  exact add_pos (mul_pos (by positivity) hv)
    (mul_pos (pow_pos hu _) (by linarith only [ht]))

open Filter Topology in
theorem second_shift_limit (u : ℝ → ℝ) (hu : ∀ h ≥ 1, profileMaximizer h (u h)) :
    Tendsto (fun h => h*(h*(1/3-u h)-25/816)) atTop (𝓝 (49771/5992704)) := by
  obtain ⟨hm,hs⟩ := finite_peak_limit u hu
  have hz : Tendsto (fun h : ℝ => 1/h) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0))
  have hr : Tendsto (fun h : ℝ => 1/(4*h)*u h) atTop (𝓝 0) := by
    simpa [one_div,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using
      ((hz.mul_const ((4:ℝ)⁻¹)).mul hm)
  have c (x : ℝ) := tendsto_const_nhds (x := x) (f := (atTop : Filter ℝ))
  have a := ((c 4).mul hs).mul (((c 642).mul hm).sub (c 75))
  have b := (hm.pow 3).mul ((c 272).sub ((c 289).mul hr))
  have v := (a.add b).div_const 3264
  rw [show (49771:ℝ)/5992704 =
    (4*(25/816)*(642*(1/3)-75)+(1/3)^3*(272-289*0))/3264 by norm_num]
  apply v.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  linarith only [displacement_remainder hh (hu h hh)]

def phaseEnergy (s t x y : ℝ) := 3*(x^2+y^2)+(s*x-y)^2+(t*y-x)^2
def phaseDen (b x y : ℝ) := x^2+y^2-2*b*x*y
def phaseBound (b s t c : ℝ) : Prop := ∀ x y, phaseEnergy s t x y ≤ c * phaseDen b x y

/-! Joint variation of the coupling and the admissible weight interval. -/

def phaseSwitch (b u : ℝ) := b*(4+u^2)-2*u

def firstScale (b : ℝ) :=
  if b < 2/5 then 4*b/(1+Real.sqrt (1-4*b^2)) else 1

def lastScale (b : ℝ) := min (4*b) 1
def phaseChoice (b a : ℝ) := min a (firstScale b)
def equalValue (b u : ℝ) := (3+(1-u)^2)/(1-b)
def phaseFixed (b a : ℝ) := equalValue b (phaseChoice b a)
def phaseLimit (b : ℝ) := max 4 (3/(1-b))
def phaseAdmissible (a s t : ℝ) : Prop := |s| ≤ a ∧ |t| ≤ a

theorem phase_den_pos {b x y : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (hn : x ≠ 0 ∨ y ≠ 0) :
    0 < phaseDen b x y := by
  have he : 0 < x^2+y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  unfold phaseDen
  linarith only [mul_pos (sub_pos.mpr hb.2) he, mul_nonneg hb.1 (sq_nonneg (x-y))]

theorem switch_strict {b x y : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hy : y ≤ 1) (hxy : x < y) : phaseSwitch b y < phaseSwitch b x := by
  have h : 0 < 2-b*(x+y) := by
    nlinarith [hb.2,mul_nonneg hb.1 (show 0 ≤ 2-(x+y) by linarith)]
  unfold phaseSwitch
  linarith only [mul_pos (sub_pos.mpr hxy) h]

theorem first_small {b : ℝ} (hb : 0 ≤ b) (hu : b < 2/5) :
    0 ≤ firstScale b ∧ firstScale b < 1 ∧ phaseSwitch b (firstScale b) = 0 := by
  have hh : 9/25 < 1-4*b^2 := by nlinarith
  have he := Real.sq_sqrt (show 0 ≤ 1-4*b^2 by linarith)
  have hp : (3:ℝ)/5 < Real.sqrt (1-4*b^2) := by
    nlinarith [Real.sqrt_nonneg (1-4*b^2)]
  have ht : 0 < 1+Real.sqrt (1-4*b^2) := by linarith
  rw [firstScale,ite_eq_left hu]
  refine ⟨div_nonneg (by linarith) ht.le,(div_lt_iff₀ ht).mpr (by linarith),?_⟩
  unfold phaseSwitch
  field_simp
  rw [show b^2*4 = 4*b^2 by ring]
  linear_combination 4*b*he

theorem switch_data {b : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) :
    firstScale b ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ phaseSwitch b (firstScale b) ∧
      (firstScale b = 1 ∨ phaseSwitch b (firstScale b) = 0) := by
  rcases lt_or_ge b (2/5) with h|h
  · obtain ⟨lo,hi,he⟩ := first_small hb.1 h
    exact ⟨⟨lo,hi.le⟩,he.ge,Or.inr he⟩
  rw [firstScale,ite_eq_right h.not_gt,phaseSwitch]
  exact ⟨⟨zero_le_one,le_rfl⟩,by linarith,Or.inl rfl⟩

theorem choice_data {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    phaseChoice b a ∈ Set.Icc (0:ℝ) 1 ∧ phaseChoice b a ≤ a ∧
    0 ≤ phaseSwitch b (phaseChoice b a) ∧
    (phaseChoice b a = a ∨ phaseChoice b a = 1 ∨ phaseSwitch b (phaseChoice b a) = 0) := by
  obtain ⟨⟨hl,hu⟩,hf,he⟩ := switch_data hb
  unfold phaseChoice
  rcases lt_or_ge a (firstScale b) with h|h
  · rw [min_eq_left h.le]
    exact ⟨⟨ha,h.le.trans hu⟩,le_rfl,hf.trans (switch_strict hb hu h).le,Or.inl rfl⟩
  rw [min_eq_right h]
  exact ⟨⟨hl,hu⟩,h,hf,Or.inr he⟩

theorem phase_slack {b : ℝ} (hb : b < 1) (u x y : ℝ) :
    equalValue b u * phaseDen b x y - phaseEnergy u u x y =
    phaseSwitch b u / (1-b) * (x-y)^2 := by
  unfold equalValue phaseDen phaseEnergy phaseSwitch
  have hh : 0 < 1-b := by linarith
  field_simp
  ring

theorem phase_bound_best {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    phaseBound b (phaseChoice b a) (phaseChoice b a) (phaseFixed b a) := by
  intro x y
  rw [← sub_nonneg,phaseFixed,phase_slack hb.2]
  exact mul_nonneg (div_nonneg (choice_data hb ha).2.2.1 (sub_nonneg.mpr hb.2.le)) (sq_nonneg _)

theorem phase_fixed_unique {b a s t : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hp : phaseAdmissible a s t) (hc : phaseBound b s t (phaseFixed b a)) :
    s = phaseChoice b a ∧ t = phaseChoice b a := by
  obtain ⟨⟨hl,hu⟩,_,_,he⟩ := choice_data hb ha
  set u := phaseChoice b a
  have h1 := hc 1 1
  have h2 := hc 1 (-1)
  unfold phaseFixed at h1 h2
  change phaseEnergy s t 1 1 ≤ equalValue b u * phaseDen b 1 1 at h1
  change phaseEnergy s t 1 (-1) ≤ equalValue b u * phaseDen b 1 (-1) at h2
  have h3 := phase_slack hb.2 u 1 1
  have h4 := phase_slack hb.2 u 1 (-1)
  have hz : (s-u)^2 + (t-u)^2 ≤ 0 := by
    rcases he with h|h|h
    · have hs := mul_nonneg_of_nonpos_of_nonpos
        (show s-u ≤ 0 by linarith [le_abs_self s,hp.1]) (sub_nonpos.mpr hu)
      have ht := mul_nonneg_of_nonpos_of_nonpos
        (show t-u ≤ 0 by linarith [le_abs_self t,hp.2]) (sub_nonpos.mpr hu)
      unfold phaseEnergy at h1 h3
      linarith only [hs,ht,h1,h3]
    · rw [h] at h3 h1 ⊢
      unfold phaseEnergy at h1 h3
      linarith only [h1,h3]
    · rw [h,zero_div,zero_mul] at h4
      unfold phaseEnergy at h1 h2 h3 h4
      linarith only [mul_le_mul_of_nonneg_left (show 3*(1^2+(1:ℝ)^2)+(s*1-1)^2+(t*1-1)^2 ≤
        3*(1^2+(1:ℝ)^2)+(u*1-1)^2+(u*1-1)^2 by linarith only [h1,h3])
          (show 0 ≤ 1+u by linarith),
        mul_le_mul_of_nonneg_left (show 3*(1^2+(-1:ℝ)^2)+(s*1- -1)^2+(t*(-1)-1)^2 ≤
        3*(1^2+(-1:ℝ)^2)+(u*1- -1)^2+(u*(-1)-1)^2 by linarith only [h2,h4])
          (show 0 ≤ 1-u by linarith)]
  constructor <;> nlinarith [sq_nonneg (s-u),sq_nonneg (t-u)]

theorem phase_fixed_least {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    IsLeast {c | ∃ s t, phaseAdmissible a s t ∧ phaseBound b s t c} (phaseFixed b a) := by
  obtain ⟨⟨hl,_⟩,hu,_,_⟩ := choice_data hb ha
  have hp : |phaseChoice b a| ≤ a := by rwa [abs_of_nonneg hl]
  refine ⟨⟨_,_,⟨hp,hp⟩,phase_bound_best hb ha⟩,?_⟩
  rintro c ⟨s,t,hs,hc⟩
  by_contra! h
  have h' : phaseBound b s t (phaseFixed b a) := by
    intro x y
    by_cases hn : x ≠ 0 ∨ y ≠ 0
    · exact (hc x y).trans (mul_le_mul_of_nonneg_right h.le (phase_den_pos hb hn).le)
    push Not at hn
    simp [hn.1,hn.2,phaseEnergy,phaseDen]
  obtain ⟨rfl,rfl⟩ := phase_fixed_unique hb ha hs h'
  have hd := mul_lt_mul_of_pos_right h (phase_den_pos (x:=1) (y:=1) hb (Or.inl one_ne_zero))
  unfold phaseFixed at hd
  linarith only [hd,hc 1 1,phase_slack hb.2 (phaseChoice b a) 1 1]

def phaseRay (a r : ℝ) := fitEnergy a 1 r / 7

def phasePeak (b a v : ℝ) : Prop :=
  (∀ r ∈ Set.Icc (0:ℝ) 1, phaseRay a r ≤ v * phaseDen b 1 r) ∧
  ∃ r ∈ Set.Icc (0:ℝ) 1, phaseRay a r = v * phaseDen b 1 r

theorem phase_axis {a : ℝ} (ha : 0 ≤ a) : phaseRay a 0 = 4 := by
  simp [phaseRay,fitEnergy,clipped,max_eq_left (neg_nonpos.mpr ha)]
  norm_num

theorem phase_equal (a : ℝ) : phaseRay a 1 = 2*(3+(max 0 (1-a))^2) := by
  unfold phaseRay fitEnergy clipped
  rw [mul_one]
  ring

theorem phase_one_pos {b : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (r : ℝ) :
    0 < phaseDen b 1 r := phase_den_pos hb (Or.inl one_ne_zero)

theorem phase_peak_exists {b : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (a : ℝ) :
    ∃ v, phasePeak b a v := by
  have hf : Continuous (fun r => phaseRay a r) := by unfold phaseRay fitEnergy clipped; fun_prop
  have hg : Continuous (fun r => phaseDen b 1 r) := by unfold phaseDen; fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (hf.continuousOn.div hg.continuousOn (fun r _ => (phase_one_pos hb r).ne'))
  refine ⟨phaseRay a x / phaseDen b 1 x,?_,x,hx,?_⟩
  · exact fun r hr => (div_le_iff₀ (phase_one_pos hb r)).mp (hm hr)
  · rw [div_mul_cancel₀ _ (phase_one_pos hb x).ne']

theorem phase_floor {b a v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hv : phasePeak b a v) : phaseLimit b ≤ v := by
  have h := hv.1 0 ⟨le_rfl,zero_le_one⟩
  have e := hv.1 1 ⟨zero_le_one,le_rfl⟩
  rw [phase_equal,phaseDen] at e
  rw [phase_axis ha,phaseDen] at h
  exact max_le (by linarith) ((div_le_iff₀ (sub_pos.mpr hb.2)).mpr
    (by linarith [sq_nonneg (max (0:ℝ) (1-a))]))

theorem phase_peak_unique {b a v w : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hv : phasePeak b a v) (hw : phasePeak b a w) : v = w := by
  obtain ⟨r,hr,he⟩ := hv.2
  obtain ⟨s,hs,hf⟩ := hw.2
  exact le_antisymm (le_of_mul_le_mul_right (he.ge.trans (hw.1 r hr)) (phase_one_pos hb r))
    (le_of_mul_le_mul_right (hf.ge.trans (hv.1 s hs)) (phase_one_pos hb s))

theorem phase_fold {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) (b : ℝ) :
    phaseDen b x y = (max |x| |y|)^2 * phaseDen b 1 (jumpRatio x y) + 2*b*(|x*y|-x*y) := by
  have e : max |x| |y| * jumpRatio x y = min |x| |y| :=
    mul_div_cancel₀ _ (jump_scale hn).ne'
  have he : (max |x| |y|)^2 * phaseDen b 1 (jumpRatio x y) =
      phaseDen b (max |x| |y|) (min |x| |y|) := by
    conv => rhs; rw [← e]
    unfold phaseDen
    ring
  rw [he,abs_mul]
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,min_eq_left h]
    simp only [phaseDen,sq_abs]
    ring
  rw [max_eq_left h,min_eq_right h]
  simp only [phaseDen,sq_abs]
  ring

def phaseTests (b a : ℝ) : Set ℝ :=
  {z | ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ s t : ℝ, phaseAdmissible a s t →
      z * phaseDen b x y ≤ phaseEnergy s t x y}

theorem phase_peak_greatest {b a v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hv : phasePeak b a v) : IsGreatest (phaseTests b a) v := by
  constructor
  · obtain ⟨r,hr,he⟩ := hv.2
    refine ⟨1,r,Or.inl one_ne_zero,?_⟩
    rintro s t ⟨hs,ht⟩
    have e := clip_lower hs 1 r
    have f := clip_lower ht r 1
    rw [abs_one,abs_of_nonneg hr.1] at e f
    unfold phaseRay fitEnergy at he
    unfold phaseEnergy
    linarith only [e,f,he]
  rintro w ⟨x,y,hn,hw⟩
  obtain ⟨s,hs,es⟩ := clip_attained ha x y
  obtain ⟨t,ht,et⟩ := clip_attained ha y x
  have hz := hw s t ⟨hs,ht⟩
  unfold phaseEnergy at hz
  rw [es,et] at hz
  have h₀ : w * phaseDen b x y ≤ fitEnergy a |x| |y| / 7 := by
    simp only [fitEnergy,sq_abs]
    linarith only [hz]
  apply le_of_mul_le_mul_right _ (phase_den_pos hb hn)
  refine h₀.trans ?_
  rw [(jump_fold hn a).1]
  conv => rhs; rw [phase_fold hn b]
  have h₁ := mul_le_mul_of_nonneg_left (hv.1 _ (jump_range hn)) (sq_nonneg (max |x| |y|))
  unfold phaseRay at h₁
  have hp : 0 ≤ v := le_trans (by norm_num : (0:ℝ) ≤ 4)
    ((le_max_left _ _).trans (phase_floor hb ha hv))
  linarith only [h₁,mul_nonneg (mul_nonneg hp hb.1) (sub_nonneg.mpr (le_abs_self (x*y)))]

theorem phase_minimax {b a v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hv : phasePeak b a v) : v ≤ phaseFixed b a := by
  obtain ⟨x,y,hn,h⟩ := (phase_peak_greatest hb ha hv).1
  obtain ⟨s,t,hs,ht⟩ := (phase_fixed_least hb ha).1
  exact le_of_mul_le_mul_right ((h s t hs).trans (ht x y)) (phase_den_pos hb hn)

theorem phase_no_gain {b a v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hv : phasePeak b a v) (h : a ≤ firstScale b ∨ 2/5 ≤ b) :
    v = phaseFixed b a := by
  refine (phase_minimax hb ha hv).antisymm ?_
  have he := hv.1 1 ⟨zero_le_one,le_rfl⟩
  rw [phase_equal,phaseDen] at he
  unfold phaseFixed equalValue
  apply (div_le_iff₀ (sub_pos.mpr hb.2)).mpr
  have hu : 1-phaseChoice b a = max 0 (1-a) := by
    unfold phaseChoice
    rcases h with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr (h.trans (switch_data hb).1.2))]
    rw [firstScale,ite_eq_right h.not_gt]
    rcases le_total a 1 with hu|hu
    · rw [min_eq_left hu,max_eq_right (sub_nonneg.mpr hu)]
    rw [min_eq_right hu,max_eq_left (sub_nonpos.mpr hu),sub_self]
  rw [hu]
  linarith only [he]

theorem phase_arcs {a r : ℝ} (ha : a ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (r ≤ a → phaseRay a r = 4-2*a*r+(3+a^2)*r^2) ∧
    (a ≤ r → phaseRay a r = 4-2*a*r+(3+a^2)*r^2+(r-a)^2) := by
  obtain ⟨hl,hu⟩ := fit_two_arcs ha hr
  unfold phaseRay
  constructor
  · intro h
    rw [hl h,innerArc]
    ring
  intro h
  rw [hu h,outerArc,innerArc]
  ring

theorem phase_lim_small {b : ℝ} (h : b ≤ 1/4) :
    lastScale b = 4*b ∧ phaseLimit b = 4 :=
  ⟨min_eq_left (by linarith),max_eq_left ((div_le_iff₀ (by linarith : 0 < 1-b)).mpr (by linarith))⟩

theorem phase_lim_large {b : ℝ} (hu : b < 1) (h : 1/4 ≤ b) :
    lastScale b = 1 ∧ phaseLimit b = 3/(1-b) :=
  ⟨min_eq_right (by linarith),max_eq_right ((le_div_iff₀ (sub_pos.mpr hu)).mpr (by linarith))⟩

theorem phase_saturation_upper {b r : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) : phaseRay (lastScale b) r ≤ phaseLimit b * phaseDen b 1 r := by
  rcases le_total b (1/4) with h|h
  · obtain ⟨e,f⟩ := phase_lim_small h
    rw [e,f,phaseDen]
    obtain ⟨hl,hu⟩ := phase_arcs (show 4*b ≤ 1 by linarith) hr
    rcases le_total r (4*b) with hr'|hr'
    · rw [hl hr']
      have hp : 0 ≤ 1-(4*b)^2 := by nlinarith [hb.1]
      linarith only [mul_nonneg hp (sq_nonneg r)]
    rw [hu hr']
    have hp : 0 ≤ 1-4*b*r := by nlinarith [hr.1,hr.2]
    linarith only [mul_nonneg hb.1 (add_nonneg (sub_nonneg.mpr hr') (mul_nonneg hr.1 hp))]
  obtain ⟨e,f⟩ := phase_lim_large hb.2 h
  rw [e,f,(phase_arcs le_rfl hr).1 hr.2,phaseDen,div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.mpr hb.2)]
  linarith only [mul_nonneg (show 0 ≤ 4*b-1 by linarith) (sq_nonneg (1-r))]

theorem phase_saturation_iff {b a v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hv : phasePeak b a v) : v = phaseLimit b ↔ lastScale b ≤ a := by
  constructor
  · intro he
    by_contra! h
    have ha' : a < 1 := h.trans_le (min_le_right _ _)
    rcases le_total b (1/4) with hl|hl
    · obtain ⟨e,f⟩ := phase_lim_small hl
      rw [e] at h
      let r := 4*b-a
      have hp : 0 < r := sub_pos.mpr h
      have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,by unfold r; linarith⟩
      have hk := hv.1 r hr
      rw [he,f,phaseDen] at hk
      have hr' : 4-2*a*r+(3+a^2)*r^2 ≤ phaseRay a r := by
        obtain ⟨hi,ho⟩ := phase_arcs ha'.le hr
        rcases le_total r a with hm|hm
        · exact (hi hm).ge
        rw [ho hm]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hq : 4*b-a = r := rfl
      linarith only [hk,hr',sq_pos_of_pos hp,sq_nonneg (a*r),congrArg (fun x => x*r) hq]
    have h₁ := hv.1 1 ⟨zero_le_one,le_rfl⟩
    rw [he,(phase_lim_large hb.2 hl).2,phase_equal,max_eq_right (sub_pos.mpr ha').le,
      phaseDen,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hb.2)] at h₁
    linarith only [h₁,mul_pos (sub_pos.mpr hb.2) (sq_pos_of_pos (sub_pos.mpr ha'))]
  intro h
  obtain ⟨r,hr,he⟩ := hv.2
  refine le_antisymm (le_of_mul_le_mul_right ?_ (phase_one_pos hb r)) (phase_floor hb ha hv)
  rw [← he]
  exact le_trans (div_le_div_of_nonneg_right (fit_antitone h zero_le_one hr.1)
    (by norm_num : (0:ℝ) ≤ 7)) (phase_saturation_upper hb hr)

theorem phase_balanced {b u : ℝ} (hb : b < 1) (he : phaseSwitch b u = 0) :
    equalValue b u = 4+u^2 := by
  unfold phaseSwitch at he
  rw [equalValue,div_eq_iff (sub_pos.mpr hb).ne']
  linarith only [he]

theorem phase_open_data {b a : ℝ} (hb : 0 < b) (hu : b < 2/5) (ha : firstScale b < a) :
    firstScale b ∈ Set.Ioo (0:ℝ) 1 ∧ phaseSwitch b (firstScale b) = 0 ∧
    phaseFixed b a = 4+(firstScale b)^2 := by
  obtain ⟨_,hl,he⟩ := first_small hb.le hu
  have hp : 0 < firstScale b := by
    unfold phaseSwitch at he
    linarith only [he,mul_pos hb (show 0 < 4+(firstScale b)^2 by positivity)]
  rw [phaseFixed,phaseChoice,min_eq_right ha.le]
  exact ⟨⟨hp,hl⟩,he,phase_balanced (by linarith) he⟩

theorem phase_open_iff {b a v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hv : phasePeak b a v) :
    v < phaseFixed b a ↔ 0 < b ∧ b < 2/5 ∧ firstScale b < a := by
  constructor
  · intro h
    have hh : ¬(a ≤ firstScale b ∨ 2/5 ≤ b) :=
      fun hc => h.ne (phase_no_gain hb ha hv hc)
    push Not at hh
    refine ⟨?_,hh.2,hh.1⟩
    by_contra! hg
    have h0 := hb.1.antisymm hg
    have he : firstScale b = 0 := by simp [← h0,firstScale]
    have hd := (le_max_left _ _).trans (phase_floor hb ha hv)
    rw [phaseFixed,phaseChoice,min_eq_right hh.1.le,he,equalValue,← h0] at h
    linarith
  rintro ⟨hp,hu,ho⟩
  obtain ⟨⟨hl,hm⟩,hf,hc⟩ := phase_open_data hp hu ho
  obtain ⟨r,hr,he⟩ := hv.2
  rcases hr.1.eq_or_lt with h|h
  · rw [← h,phase_axis ha,phaseDen] at he
    rw [hc]
    nlinarith [sq_pos_of_pos hl]
  let u := firstScale b
  let t := min a 1
  have ht : u < t := lt_min ho hm
  have ht' : t ≤ 1 := min_le_right _ _
  have e := clip_lower (show |u| ≤ a by rw [abs_of_pos hl]; exact ho.le) 1 r
  have f := clip_lower (show |t| ≤ a by rw [abs_of_pos (hl.trans ht)]; exact min_le_left _ _) r 1
  rw [abs_one,abs_of_nonneg hr.1] at e f
  have hh : (t*r-1)^2 < (u*r-1)^2 := by
    have hi := mul_lt_mul_of_pos_right ht h
    have hg : t*r ≤ 1 := by nlinarith [hr.2]
    nlinarith
  have ht₀ := phase_slack hb.2 (firstScale b) 1 r
  rw [hf,zero_div,zero_mul] at ht₀
  rw [phaseFixed,phaseChoice,min_eq_right ho.le]
  apply lt_of_mul_lt_mul_right _ (phase_one_pos hb r).le
  unfold phaseEnergy at ht₀
  unfold phaseRay fitEnergy at he
  linarith only [e,f,hh,he,ht₀]

def phaseH (b a r : ℝ) := 4*b-a-(1-a^2)*r+(a-b*(3+a^2))*r^2

theorem phase_middle_root {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (ho : firstScale b < a) (hs : a < lastScale b) :
    ∃ x ∈ Set.Ioo (0:ℝ) a, phaseH b a x = 0 := by
  have ha := (switch_data hb).1.1.trans_lt ho
  have hu : a < 1 := hs.trans_le (min_le_right _ _)
  have he : phaseSwitch b (firstScale b) = 0 :=
    (switch_data hb).2.2.resolve_left (ne_of_lt (ho.trans hu))
  have hn : phaseSwitch b a < 0 := (switch_strict hb hu.le ho).trans_eq he
  have h₀ : 0 < phaseH b a 0 := by simpa [phaseH] using sub_pos.mpr (show a < 4*b from hs.trans_le (min_le_left _ _))
  have h₁ : phaseH b a a < 0 := by
    have hi := mul_neg_of_neg_of_pos hn (show 0 < 1-a^2 by nlinarith)
    unfold phaseH
    unfold phaseSwitch at hi
    linarith only [hi]
  have hf : Continuous (phaseH b a) := by unfold phaseH; fun_prop
  obtain ⟨x,hx,he'⟩ := intermediate_value_Icc' ha.le hf.continuousOn
    (show 0 ∈ Set.Icc (phaseH b a a) (phaseH b a 0) from ⟨h₁.le,h₀.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he'⟩
  · rintro rfl
    exact h₀.ne he'.symm
  rintro rfl
  exact h₁.ne he'

theorem phase_contact {a b x : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hu : a < 1) (hx : x ∈ Set.Ioo (0:ℝ) a) (hf : phaseSwitch b a < 0)
    (hh : phaseH b a x = 0) :
    ∃ z, phasePeak b a z ∧
      (∀ r ∈ Set.Icc (0:ℝ) 1, phaseRay a r = z * phaseDen b 1 r ↔ r = x) ∧
      (1-b^2)*z^2-(7+a^2-2*a*b)*z+3*(4+a^2) = 0 ∧
      0 < 2*(1-b^2)*z-(7+a^2-2*a*b) := by
  have ha := hx.1.trans hx.2
  have hl := hx.2.trans hu
  have hxa : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hl.le⟩
  let z := phaseRay a x / phaseDen b 1 x
  let K := z-3-a^2
  have hq : phaseRay a x = z * phaseDen b 1 x :=
    (div_mul_cancel₀ _ (phase_one_pos hb x).ne').symm
  have he := hq
  rw [(phase_arcs hu.le hxa).1 hx.2.le,phaseDen] at he
  have hd : K*x = b*z-a := by
    apply mul_left_cancel₀ (phase_one_pos hb x).ne'
    unfold phaseDen K
    unfold phaseH at hh
    linear_combination (b-x)*he - hh
  have hz : z-4 = K*x^2 := by
    unfold K at hd ⊢
    linear_combination -he - 2*x*hd
  have hk : 0 < K := by
    have hK : K*(1-x^2) = 1-a^2 := by unfold K at hz ⊢; linarith only [hz]
    exact pos_of_mul_pos_left (hK.symm ▸ (show 0 < 1-a^2 by nlinarith))
      (by nlinarith [hx.1] : 0 ≤ 1-x^2)
  have hi (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hr' : r ≤ a) :
      z * phaseDen b 1 r - phaseRay a r = K*(r-x)^2 := by
    rw [(phase_arcs hu.le hr).1 hr',phaseDen]
    unfold K at hd hz ⊢
    linear_combination hz + 2*r*hd
  have hn (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hne : r ≠ x) :
      phaseRay a r < z * phaseDen b 1 r := by
    rcases le_or_gt r a with h|h
    · exact sub_pos.mp ((hi r hr h).symm ▸ mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    have haa : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.le,hu.le⟩
    have ht : phaseRay a a < z * phaseDen b 1 a := by
      have hs := hi a haa le_rfl
      linarith only [hs,mul_pos hk (sq_pos_of_pos (sub_pos.mpr hx.2))]
    have hv : phaseRay a r * phaseDen b 1 a < phaseRay a a * phaseDen b 1 r := by
      rw [(phase_arcs hu.le hr).2 h.le,(phase_arcs hu.le haa).1 le_rfl,phaseDen,phaseDen]
      have hp := mul_neg_of_neg_of_pos hf (mul_pos (sub_pos.mpr h)
        (show 0 < 1-a*r by nlinarith [hr.2]))
      unfold phaseSwitch at hp
      linarith only [hp]
    apply lt_of_mul_lt_mul_right _ (phase_one_pos hb a).le
    exact hv.trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_lt_mul_of_pos_right ht (phase_one_pos hb r))
  refine ⟨z,⟨?_,x,hxa,hq⟩,?_,?_,?_⟩
  · intro r hr
    by_cases h : r = x
    · exact h.symm ▸ hq.le
    exact (hn r hr h).le
  · intro r hr
    exact ⟨fun h => Classical.byContradiction fun hne => (hn r hr hne).ne h,fun h => h.symm ▸ hq⟩
  · unfold K at hd hz
    linear_combination (z-3-a^2)*hz + ((z-3-a^2)*x+(b*z-a))*hd
  · have hp := mul_pos hk (phase_one_pos hb x)
    unfold phaseDen K at hp
    unfold K at hd hz
    linarith only [hp,hz,congrArg (fun t => b*t) hd]

theorem phase_mid_solution {a b v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (ho : firstScale b < a) (hs : a < lastScale b) (hv : phasePeak b a v) :
    (∃ x ∈ Set.Ioo (0:ℝ) a, phaseH b a x = 0 ∧
      ∀ r ∈ Set.Icc (0:ℝ) 1, phaseRay a r = v * phaseDen b 1 r ↔ r = x) ∧
      (1-b^2)*v^2-(7+a^2-2*a*b)*v+3*(4+a^2) = 0 ∧
      0 < 2*(1-b^2)*v-(7+a^2-2*a*b) := by
  obtain ⟨x,hx,hh⟩ := phase_middle_root hb ho hs
  have hu : a < 1 := hs.trans_le (min_le_right _ _)
  have he : phaseSwitch b (firstScale b) = 0 :=
    (switch_data hb).2.2.resolve_left (ne_of_lt (ho.trans hu))
  have hn := (switch_strict hb hu.le ho).trans_eq he
  obtain ⟨z,hz,hq,hc⟩ := phase_contact hb hu hx hn hh
  rw [phase_peak_unique hb hv hz]
  exact ⟨⟨x,hx,hh,hq⟩,hc⟩

theorem phase_tied (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    phaseRay 1 r = 4 * phaseDen (1/4) 1 r := by
  rw [(phase_arcs le_rfl hr).1 hr.2,phaseDen]
  ring

theorem phase_after_tie {a r : ℝ} (ha : 1 < a) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    phaseRay a r = 4 * phaseDen (1/4) 1 r ↔ r = 0 ∨ r = 1 := by
  have hh := zero_lt_one.trans ha
  constructor
  · intro h
    by_contra! hn
    have hp : 0 < r := hr.1.lt_of_ne hn.1.symm
    have hu : r < 1 := hr.2.lt_of_ne hn.2
    have ht : max 0 (1-a*r) < 1-r := max_lt (by linarith) (by nlinarith)
    have he := sq_lt_sq' (show -(1-r) < max 0 (1-a*r) from
      lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht
    unfold phaseRay fitEnergy clipped phaseDen at h
    rw [mul_one,max_eq_left (sub_nonpos.mpr (hu.trans ha).le)] at h
    linarith only [h,he]
  rintro (rfl|rfl)
  · rw [phase_axis hh.le,phaseDen]; norm_num
  rw [phase_equal,max_eq_left (sub_nonpos.mpr ha.le),phaseDen]
  norm_num

theorem phase_scale_criterion {b z : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (hu : b < 2/5)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : phaseSwitch b z = 0) :
    firstScale b = z := by
  have hh := (first_small hb.1 hu).2
  rcases lt_trichotomy (firstScale b) z with h|h|h
  · exact False.elim ((switch_strict hb hz.2 h).ne (he.trans hh.2.symm))
  · exact h
  exact False.elim ((switch_strict hb hh.1.le h).ne (hh.2.trans he.symm))

theorem phase_reference :
    firstScale (4/17)/4 = 1/8 ∧ lastScale (4/17)/4 = 4/17 := by
  have he := phase_scale_criterion (b:=4/17) (z:=1/2) (by constructor <;> norm_num)
    (by norm_num) (by constructor <;> norm_num) (by norm_num [phaseSwitch])
  norm_num [he,lastScale]

theorem phase_quarter : firstScale (1/4) = 4-2*Real.sqrt 3 ∧
    0 < 4-2*Real.sqrt 3 ∧ 4-2*Real.sqrt 3 < 1 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hl : 0 < 4-2*Real.sqrt 3 := by nlinarith
  have hu : 4-2*Real.sqrt 3 < 1 := by nlinarith [Real.sqrt_nonneg 3]
  exact ⟨phase_scale_criterion (by constructor <;> norm_num) (by norm_num) ⟨hl.le,hu.le⟩
    (by unfold phaseSwitch; linarith only [hh]),hl,hu⟩

/-! A partially assembled family. The entries of the shared primal variable
are τ/2, and s,t are scaled offsets from the midpoint of the weight interval. -/

def primalCoupling (τ : ℝ) := 16/(3*τ-16)

theorem primalCoupling_range {τ : ℝ} (hτ : 16 < τ) :
    0 < primalCoupling τ ∧ primalCoupling τ < 1/2 := by
  have hd : 0 < 3*τ-16 := by linarith
  exact ⟨div_pos (by norm_num) hd,(div_lt_iff₀ hd).mpr (by linarith)⟩

theorem primalCoupling_inverse {b : ℝ} (hb : 0 < b) (hu : b < 1/2) :
    16 < 16*(1+b)/(3*b) ∧ primalCoupling (16*(1+b)/(3*b)) = b := by
  have h : 16 < 16*(1+b)/(3*b) :=
    (lt_div_iff₀ (mul_pos (by norm_num) hb)).mpr (by linarith)
  refine ⟨h,(div_eq_iff (by linarith : 3*(16*(1+b)/(3*b))-16 ≠ 0)).mpr ?_⟩
  field_simp
  ring

theorem primalCoupling_anchors :
    primalCoupling 28 = 4/17 ∧ primalCoupling (80/3) = 1/4 := by
  norm_num [primalCoupling]

def primalLeft (τ x y z : ℝ) := (x^2+y^2-x*y)/2 - 2*z*(x+y) + τ*z^2/2
def primalRight (τ x y z : ℝ) := (x^2+y^2+x*y)/2 + 2*z*(x+y) + τ*z^2/2

theorem primal_squares (τ x y z : ℝ) :
    primalLeft τ x y z = (x+y-8*z)^2/8 + 3*(x-y)^2/8 + (τ-16)*z^2/2 ∧
    primalRight τ x y z = (x+y+8*z)^2/8 + (x-y)^2/8 + (x+y)^2/4 + (τ-16)*z^2/2 := by
  unfold primalLeft primalRight
  constructor <;> ring

theorem primal_positive {τ : ℝ} (hτ : 16 < τ) (x y z : ℝ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < primalLeft τ x y z ∧ 0 < primalRight τ x y z := by
  rw [(primal_squares τ x y z).1,(primal_squares τ x y z).2]
  by_cases hz : z = 0
  · subst z
    have hp : 0 < x^2+y^2 := by
      rcases hn with hx|hy|hz
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
      · exact (hz rfl).elim
    constructor <;> linarith only [hp,sq_nonneg (x-y),sq_nonneg (x+y)]
  have hw := mul_pos (sub_pos.mpr hτ) (sq_pos_of_ne_zero hz)
  constructor <;> linarith only [hw,sq_nonneg (x-y),sq_nonneg (x+y),
    sq_nonneg (x+y-8*z),sq_nonneg (x+y+8*z)]

theorem primal_positive_iff (τ : ℝ) :
    (∀ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      0 < primalLeft τ x y z ∧ 0 < primalRight τ x y z) ↔ 16 < τ := by
  refine ⟨fun h => ?_,fun h => primal_positive h⟩
  have he := (h 4 4 1 (Or.inr (Or.inr one_ne_zero))).1
  unfold primalLeft at he
  linarith only [he]

def primalMinimum (τ x y : ℝ) := 3*(x^2+y^2)/16 - (x+y)^2/τ

theorem primal_split {τ : ℝ} (hτ : 16 < τ) (x y u v z : ℝ) :
    primalLeft τ u v z + primalRight τ (u-x) (v-y) z = primalMinimum τ x y +
      (u-x/2-y/4)^2 + (v-y/2-x/4)^2 + τ*(z-(x+y)/τ)^2 := by
  have ht : τ ≠ 0 := by linarith
  unfold primalLeft primalRight primalMinimum
  field_simp
  ring

theorem primal_minimum {τ : ℝ} (hτ : 16 < τ) (x y : ℝ) :
    IsLeast {c | ∃ u v z, primalLeft τ u v z + primalRight τ (u-x) (v-y) z = c}
      (primalMinimum τ x y) := by
  constructor
  · refine ⟨x/2+y/4,y/2+x/4,(x+y)/τ,?_⟩
    rw [primal_split hτ]
    ring
  · rintro c ⟨u,v,z,rfl⟩
    rw [primal_split hτ]
    linarith only [sq_nonneg (u-x/2-y/4),sq_nonneg (v-y/2-x/4),
      mul_nonneg (show 0 ≤ τ by linarith) (sq_nonneg (z-(x+y)/τ))]

theorem primal_normalization {τ : ℝ} (hτ : 16 < τ) (x y : ℝ) :
    16*(1+primalCoupling τ)*primalMinimum τ x y =
      3*phaseDen (primalCoupling τ) x y := by
  have hd : 3*τ-16 ≠ 0 := by linarith
  have ht : τ ≠ 0 := by linarith
  unfold primalMinimum primalCoupling phaseDen
  field_simp
  ring

theorem primal_family_anchor (x y z : ℝ) :
    primalLeft 28 x y z = partA x y z ∧ primalRight 28 x y z = partB x y z ∧
    primalMinimum 28 x y = jointMin x y := by
  unfold primalLeft primalRight primalMinimum partA partB jointMin
  refine ⟨?_,?_,?_⟩ <;> ring

def phaseLeftForm {τ : ℝ} (hτ : 16 < τ) : Energy Node where
  form := LinearMap.mk₂ ℝ (fun a b =>
    (a.1*b.1+a.2.1*b.2.1)/2 - (a.1*b.2.1+a.2.1*b.1)/4 -
    a.2.2*(b.1+b.2.1) - (a.1+a.2.1)*b.2.2 + τ*a.2.2*b.2.2/2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,y,z⟩ hn
    have e := (primal_positive hτ x y z (by
      by_contra! h
      exact hn (by rw [h.1,h.2.1,h.2.2]; rfl))).1
    simp only [LinearMap.mk₂_apply]
    unfold primalLeft at e
    linarith only [e]

def phaseRightForm {τ : ℝ} (hτ : 16 < τ) : Energy Node where
  form := LinearMap.mk₂ ℝ (fun a b =>
    (a.1*b.1+a.2.1*b.2.1)/2 + (a.1*b.2.1+a.2.1*b.1)/4 +
    a.2.2*(b.1+b.2.1) + (a.1+a.2.1)*b.2.2 + τ*a.2.2*b.2.2/2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  sym := by intros; simp; ring
  pos := by
    rintro ⟨x,y,z⟩ hn
    have e := (primal_positive hτ x y z (by
      by_contra! h
      exact hn (by rw [h.1,h.2.1,h.2.2]; rfl))).2
    simp only [LinearMap.mk₂_apply]
    unfold primalRight at e
    linarith only [e]

theorem phase_forms {τ : ℝ} (hτ : 16 < τ) (x y z : ℝ) :
    (phaseLeftForm hτ).form (x,y,z) (x,y,z) = primalLeft τ x y z ∧
    (phaseRightForm hτ).form (x,y,z) (x,y,z) = primalRight τ x y z := by
  simp only [phaseLeftForm,phaseRightForm,LinearMap.mk₂_apply,primalLeft,primalRight]
  constructor <;> ring

def phaseCorrection (s t : ℝ) := diagonalMap ((s+2)/4) ((t+2)/4)

theorem phase_input {τ : ℝ} (hτ : 16 < τ) (x y u v z : ℝ) :
    (partialEnergy freePair (phaseLeftForm hτ) (phaseRightForm hτ)).form
      (windowPair x y u v z) (windowPair x y u v z) =
    primalLeft τ u v z + primalRight τ (u-x) (v-y) z :=
  congrArg₂ (· + ·) (phase_forms hτ u v z).1 (phase_forms hτ (u-x) (v-y) z).2

theorem phase_output {τ : ℝ} (hτ : 16 < τ) (s t x y u v z : ℝ) :
    faceCost freePair (phaseLeftForm hτ) (phaseRightForm hτ) (phaseCorrection s t)
      (jumpVector freePair (windowPair x y u v z)) = phaseEnergy s t x y / 16 := by
  have hv : jumpVector freePair (windowPair x y u v z) =
      (⟨(x,y,0),in_free x y⟩ : freePair) := by
    apply Subtype.ext
    change (u-(u-x),v-(v-y),z-z) = (x,y,0)
    simp
  rw [hv]
  let w := (s+2)/4
  let q := (t+2)/4
  change (phaseLeftForm hτ).form (w*x,q*y,0) (w*x,q*y,0) +
    (phaseRightForm hτ).form (w*x-x,q*y-y,0-0) (w*x-x,q*y-y,0-0) = _
  rw [sub_zero,(phase_forms hτ _ _ _).1,(phase_forms hτ _ _ _).2]
  unfold primalLeft primalRight phaseEnergy w q
  ring

theorem phase_cost_unit {τ : ℝ} (hτ : 16 < τ) (c x y : ℝ) :
    (1+primalCoupling τ)/3*c*primalMinimum τ x y =
      c*phaseDen (primalCoupling τ) x y/16 := by
  have he := congrArg (c * ·) (primal_normalization hτ x y)
  linarith only [he]

theorem primal_scale_positive {τ : ℝ} (hτ : 16 < τ) :
    0 < (1+primalCoupling τ)/3 :=
  div_pos (add_pos zero_lt_one (primalCoupling_range hτ).1) (by norm_num)

/-- Quantification over the full partially assembled space includes
every minimizing split. -/
theorem phase_assembled_criterion {τ : ℝ} (hτ : 16 < τ) (s t c : ℝ) :
    phaseBound (primalCoupling τ) s t c ↔
    ∀ p : paired freePair, faceCost freePair (phaseLeftForm hτ) (phaseRightForm hτ)
      (phaseCorrection s t) (jumpVector freePair p) ≤
      (1+primalCoupling τ)/3*c*(partialEnergy freePair (phaseLeftForm hτ)
        (phaseRightForm hτ)).form p p := by
  constructor
  · intro hu p
    have hc : 0 ≤ c := by
      have ht := hu 1 0
      unfold phaseEnergy phaseDen at ht
      linarith only [ht,sq_nonneg s]
    obtain ⟨x,y,u,v,z,rfl⟩ := window_pair_surjective p
    rw [phase_input,phase_output]
    have he := mul_le_mul_of_nonneg_left
      ((primal_minimum hτ x y).2 ⟨u,v,z,rfl⟩) (mul_nonneg (primal_scale_positive hτ).le hc)
    rw [phase_cost_unit hτ] at he
    exact le_trans (div_le_div_of_nonneg_right (hu x y) (by norm_num)) he
  · intro hu x y
    obtain ⟨u,v,z,hz⟩ := (primal_minimum hτ x y).1
    have he := hu (windowPair x y u v z)
    rw [phase_input,phase_output,hz,phase_cost_unit hτ] at he
    linarith only [he]

def phaseSpectrum {τ : ℝ} (hτ : 16 < τ) (s t : ℝ) : Set ℝ :=
  {c | End.HasEigenvalue (faceAction freePair (phaseLeftForm hτ) (phaseRightForm hτ)
    (phaseCorrection s t)) c}

theorem phase_spectrum {τ : ℝ} (hτ : 16 < τ) (s t : ℝ) :
    IsLeast (phaseSpectrum hτ s t) 1 ∧
      ∃ c, IsGreatest (phaseSpectrum hτ s t) ((1+primalCoupling τ)/3*c) ∧
        IsLeast {d | phaseBound (primalCoupling τ) s t d} c := by
  obtain ⟨hl,z,hz,_⟩ := face_peak free_active free_proper (phaseLeftForm hτ)
    (phaseRightForm hτ) (phaseCorrection s t)
  have hr := residual_minimum free_active free_proper hz
  let w := (1+primalCoupling τ)/3
  have hw : 0 < w := primal_scale_positive hτ
  have e : w*(z/w) = z := mul_div_cancel₀ _ hw.ne'
  refine ⟨hl,z/w,?_,(phase_assembled_criterion hτ s t _).mpr ?_,?_⟩
  · rw [show (1+primalCoupling τ)/3*(z/w) = z from e]
    exact hz
  · rw [show (1+primalCoupling τ)/3*(z/w) = z from e]
    exact hr.1
  · intro d hd
    apply le_of_mul_le_mul_left _ hw
    rw [e]
    exact hr.2 ((phase_assembled_criterion hτ s t d).mp hd)

theorem phase_spectrum_iff {τ : ℝ} (hτ : 16 < τ) (s t c : ℝ) :
    IsGreatest (phaseSpectrum hτ s t) ((1+primalCoupling τ)/3*c) ↔
      IsLeast {d | phaseBound (primalCoupling τ) s t d} c := by
  obtain ⟨_,d,ht,hl⟩ := phase_spectrum hτ s t
  refine ⟨fun he => ?_,fun he => ?_⟩
  · exact mul_left_cancel₀ (primal_scale_positive hτ).ne' (ht.unique he) ▸ hl
  · exact hl.unique he ▸ ht

theorem primalCoupling_quarter {τ : ℝ} (hτ : 16 < τ) :
    (primalCoupling τ < 1/4 ↔ 80/3 < τ) ∧
    (primalCoupling τ = 1/4 ↔ τ = 80/3) ∧
    (1/4 < primalCoupling τ ↔ τ < 80/3) := by
  have hd : 0 < 3*τ-16 := by linarith
  rw [primalCoupling,div_lt_iff₀ hd,div_eq_iff hd.ne',lt_div_iff₀ hd]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith only [h]

theorem primalCoupling_two_fifths {τ : ℝ} (hτ : 16 < τ) :
    (primalCoupling τ < 2/5 ↔ 56/3 < τ) ∧
    (primalCoupling τ = 2/5 ↔ τ = 56/3) ∧
    (2/5 < primalCoupling τ ↔ τ < 56/3) := by
  have hd : 0 < 3*τ-16 := by linarith
  rw [primalCoupling,div_lt_iff₀ hd,div_eq_iff hd.ne',lt_div_iff₀ hd]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith only [h]

theorem phase_forms_anchor (h : (16:ℝ) < 28) :
    phaseLeftForm h = windowA ∧ phaseRightForm h = windowB := by
  have lift {A B : Energy Node} (he : A.form = B.form) : A = B := by
    cases A
    cases B
    congr
  constructor
  · apply lift
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [phaseLeftForm,windowA,LinearMap.mk₂_apply]
    ring
  · apply lift
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [phaseRightForm,windowB,LinearMap.mk₂_apply]
    ring

theorem phase_spectrum_anchor (s t : ℝ) :
    phaseSpectrum (τ := 28) (by norm_num) (4*s-2) (4*t-2) = cornerSpectrum s t := by
  obtain ⟨ha,hb⟩ := phase_forms_anchor (by norm_num)
  unfold phaseSpectrum phaseCorrection
  rw [ha,hb,show (4*s-2+2)/4 = s by ring,show (4*t-2+2)/4 = t by ring]
  rfl

/-! A scalar comparison. The two competing estimates are hypotheses,
so the normalization p need not arise from a trace problem. -/

def relativeCenter (p : ℝ) := Real.sqrt (p+1)/(Real.sqrt (p+1)+Real.sqrt p)
def relativeFactor (p : ℝ) := 1+1/(Real.sqrt (p+1)+Real.sqrt p)^2

theorem phase_relative_contact {p : ℝ} (hp : 0 < p) :
    relativeCenter p ∈ Set.Ioo (0:ℝ) 1 ∧
    1+(relativeCenter p)^2/(p+1) = relativeFactor p ∧
    1+(1-relativeCenter p)^2/p = relativeFactor p ∧
    relativeFactor p < 2 := by
  have hc := add_pos hp zero_lt_one
  have hu := Real.sqrt_pos.2 hc
  have hv := Real.sqrt_pos.2 hp
  have hs := add_pos hu hv
  have h1 := Real.sq_sqrt hc.le
  have h2 := Real.sq_sqrt hp.le
  have he : 1-relativeCenter p = Real.sqrt p/(Real.sqrt (p+1)+Real.sqrt p) := by
    unfold relativeCenter
    field_simp
    ring
  refine ⟨⟨div_pos hu hs,(div_lt_one hs).mpr (by linarith only [hv])⟩,?_,?_,?_⟩
  · unfold relativeCenter relativeFactor
    rw [div_pow,h1]
    field_simp
  · rw [he,div_pow,h2,relativeFactor]
    field_simp
  · have hk : 1 < (Real.sqrt (p+1)+Real.sqrt p)^2 := by
      linarith only [h1,h2,hp,mul_pos hu hv]
    unfold relativeFactor
    linarith only [(div_lt_one (zero_lt_one.trans hk)).mpr hk]

theorem phase_relative {p C V z : ℝ} (hp : 0 < p) (hv : 0 < V)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h1 : C ≤ V*(1+z^2/(p+1)))
    (h2 : C ≤ V*(1+(1-z)^2/p)) :
    C/V ≤ relativeFactor p ∧ relativeFactor p < 2 ∧
      (C/V = relativeFactor p ↔ z = relativeCenter p ∧ C = V*(1+z^2/(p+1))) := by
  obtain ⟨⟨hu,hw⟩,he,hf,hg⟩ := phase_relative_contact hp
  have ha := (div_le_iff₀ hv).mpr (h1.trans_eq (mul_comm _ _))
  have hb := (div_le_iff₀ hv).mpr (h2.trans_eq (mul_comm _ _))
  have strict (hne : z ≠ relativeCenter p) : C/V < relativeFactor p := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · rw [← he]
      have hsq : z^2 < (relativeCenter p)^2 := by
        linarith only [mul_pos (sub_pos.mpr hl) (add_pos_of_pos_of_nonneg hu hz.1)]
      exact ha.trans_lt (add_lt_add_right
        (div_lt_div_of_pos_right hsq (add_pos hp zero_lt_one)) 1)
    · rw [← hf]
      have hsq : (1-z)^2 < (1-relativeCenter p)^2 := by
        linarith only [mul_pos (sub_pos.mpr hl)
          (add_pos_of_pos_of_nonneg (sub_pos.mpr hw) (sub_nonneg.mpr hz.2))]
      exact hb.trans_lt (add_lt_add_right (div_lt_div_of_pos_right hsq hp) 1)
  refine ⟨?_,hg,?_⟩
  · by_cases h : z = relativeCenter p
    · rw [← he,← h]
      exact ha
    · exact (strict h).le
  · constructor
    · intro e
      have h : z = relativeCenter p := by
        by_contra hn
        exact (strict hn).ne e
      refine ⟨h,?_⟩
      rw [h,he,mul_comm]
      exact (div_eq_iff hv.ne').mp e
    · rintro ⟨rfl,h⟩
      rw [h,he,mul_comm]
      exact mul_div_cancel_right₀ _ hv.ne'

theorem relative_radicals_three :
    relativeCenter 3 = 4-2*Real.sqrt 3 ∧ relativeFactor 3 = 8-4*Real.sqrt 3 := by
  have hu : Real.sqrt (3+1) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hv := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs : 0 < 2+Real.sqrt 3 := add_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))
  unfold relativeCenter relativeFactor
  rw [hu]
  constructor
  · apply (div_eq_iff hs.ne').mpr
    linarith only [hv]
  · rw [show 8-4*Real.sqrt 3 = 1+(7-4*Real.sqrt 3) by ring]
    congr 1
    apply (div_eq_iff (sq_pos_of_pos hs).ne').mpr
    linarith only [hv,congrArg (Real.sqrt 3 * ·) hv]

theorem phase_relative_three {C V z : ℝ} (hv : 0 < V)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h1 : C ≤ V*(1+z^2/4))
    (h2 : C ≤ V*(1+(1-z)^2/3)) :
    C/V ≤ 8-4*Real.sqrt 3 ∧
      (C/V = 8-4*Real.sqrt 3 ↔ z = 4-2*Real.sqrt 3 ∧ C = V*(1+z^2/4)) := by
  have he := phase_relative (p := 3) (by norm_num) hv hz
    (by norm_num; exact h1) h2
  rw [relative_radicals_three.1,relative_radicals_three.2] at he
  exact ⟨he.1,by norm_num at he; exact he.2.2⟩

theorem phase_relative_sharp {p : ℝ} (hp : 0 < p) :
    IsGreatest {q | ∃ C V z : ℝ, 0 < V ∧ z ∈ Set.Icc (0:ℝ) 1 ∧
      C ≤ V*(1+z^2/(p+1)) ∧ C ≤ V*(1+(1-z)^2/p) ∧ C/V = q} (relativeFactor p) := by
  constructor
  · obtain ⟨⟨hu,hw⟩,he,hf,_⟩ := phase_relative_contact hp
    refine ⟨relativeFactor p,1,relativeCenter p,zero_lt_one,⟨hu.le,hw.le⟩,?_,?_,div_one _⟩
    · rw [one_mul,he]
    · rw [one_mul,hf]
  · rintro q ⟨C,V,z,hv,hz,h1,h2,rfl⟩
    exact (phase_relative hp hv hz h1 h2).1

/-! Physical differences. The common conversion from normalized
quotients to spectral values varies with the coupling. -/

def physicalParameter (z : ℝ) := 2*z/(4+z^2)
def physicalLeft (z : ℝ) := (1+physicalParameter z)/3*z^2
def physicalRight (y : ℝ) := y/(3+y^2)*(y*(7-4*y+y^2))/3

theorem physical_parameter_strict :
    StrictMonoOn physicalParameter (Set.Icc (0:ℝ) 1) := by
  intro s hs t ht h
  have hp : 0 < 4-s*t := by
    linarith only [mul_le_of_le_one_right hs.1 ht.2,hs.2]
  unfold physicalParameter
  apply (div_lt_div_iff₀ (by linarith [sq_nonneg s]) (by linarith [sq_nonneg t])).mpr
  linarith only [mul_pos (sub_pos.mpr h) hp]

theorem physical_left_strict :
    StrictMonoOn physicalLeft (Set.Icc (0:ℝ) 1) := by
  intro s hs t ht h
  have hp : 0 < 1+physicalParameter t :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
      (mul_nonneg (by norm_num) ht.1) (by linarith [sq_nonneg t]))
  have hsq : s^2 < t^2 := by
    linarith only [mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg (hs.1.trans_lt h) hs.1)]
  unfold physicalLeft
  have hb := physical_parameter_strict hs ht h
  linarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg s),
    mul_pos hp (sub_pos.mpr hsq)]

theorem physical_right_strict :
    StrictMonoOn physicalRight (Set.Icc (0:ℝ) 1) := by
  intro s hs t ht h
  have hf : s/(3+s^2) < t/(3+t^2) := by
    have hp : 0 < 3-s*t := by
      linarith only [mul_le_of_le_one_right hs.1 ht.2,hs.2]
    apply (div_lt_div_iff₀ (by linarith [sq_nonneg s]) (by linarith [sq_nonneg t])).mpr
    linarith only [mul_pos (sub_pos.mpr h) hp]
  have hg : s*(7-4*s+s^2) < t*(7-4*t+t^2) := by
    have hp : 0 < 1+(1-s)*(3-s)+(1-t)*(3-t)+s*t := by
      linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 3-s by linarith [hs.2]),
        mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 3-t by linarith [ht.2]),
        mul_nonneg hs.1 ht.1]
    linarith only [mul_pos (sub_pos.mpr h) hp]
  have hn : 0 ≤ s*(7-4*s+s^2) :=
    mul_nonneg hs.1 (by linarith [hs.2,sq_nonneg s])
  have hm : 0 < t/(3+t^2) :=
    div_pos (hs.1.trans_lt h) (by linarith [sq_nonneg t])
  unfold physicalRight
  exact div_lt_div_of_pos_right ((mul_le_mul_of_nonneg_right hf.le hn).trans_lt
    (mul_lt_mul_of_pos_left hg hm)) (by norm_num)

theorem physical_right_transform {b z : ℝ} (hb : b < 1) (he : b*(4+z^2) = 2*z) :
    (1+b)/3*(4+z^2-3/(1-b)) = physicalRight (1-z) := by
  have h1 : 3+(1-z)^2 = (1-b)*(4+z^2) := by linarith only [he]
  have h2 : 7-4*(1-z)+(1-z)^2 = (1+b)*(4+z^2) := by linarith only [he]
  have hn := (sub_pos.mpr hb).ne'
  have hp : 4+z^2 ≠ 0 := by linarith [sq_nonneg z]
  rw [physicalRight,h1,h2]
  field_simp
  linarith only [he,congrArg (b * ·) he]

theorem physical_gap_contact :
    4-2*Real.sqrt 3 ∈ Set.Icc (0:ℝ) 1 ∧
    physicalParameter (4-2*Real.sqrt 3) = 1/4 ∧
    physicalLeft (4-2*Real.sqrt 3) = 5*(4-2*Real.sqrt 3)^2/12 ∧
    physicalRight (1-(4-2*Real.sqrt 3)) = 5*(4-2*Real.sqrt 3)^2/12 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)
  let w := 4-2*Real.sqrt 3
  have hw : w ∈ Set.Icc (0:ℝ) 1 := by
    unfold w
    constructor <;> nlinarith
  have he : 1/4*(4+w^2) = 2*w := by
    unfold w
    linarith only [hr]
  have hb : physicalParameter w = 1/4 :=
    (div_eq_iff (by linarith [sq_nonneg w] : 4+w^2 ≠ 0)).mpr he.symm
  refine ⟨hw,hb,?_,?_⟩
  · rw [physicalLeft,hb]
    ring
  · rw [← physical_right_transform (by norm_num) he]
    ring

theorem physical_two_bounds {b z v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (he : b*(4+z^2) = 2*z) (hv : 4 ≤ v) (hw : 3/(1-b) ≤ v) :
    (1+b)/3*(4+z^2-v) ≤ physicalLeft z ∧
      (1+b)/3*(4+z^2-v) ≤ physicalRight (1-z) := by
  have hp := div_pos (add_pos_of_pos_of_nonneg zero_lt_one hb.1)
    (show (0:ℝ) < 3 by norm_num)
  have hz : physicalParameter z = b :=
    (div_eq_iff (by linarith [sq_nonneg z] : 4+z^2 ≠ 0)).mpr he.symm
  rw [physicalLeft,hz,← physical_right_transform hb.2 he]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hv]) hp.le,
    mul_le_mul_of_nonneg_left (by linarith only [hw]) hp.le⟩

theorem phase_physical_core {b z v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : b*(4+z^2) = 2*z)
    (hv : 4 ≤ v) (hw : 3/(1-b) ≤ v) :
    (1+b)/3*(4+z^2-v) ≤ 5*(4-2*Real.sqrt 3)^2/12 ∧
      ((1+b)/3*(4+z^2-v) = 5*(4-2*Real.sqrt 3)^2/12 ↔ b=1/4 ∧ v=4) := by
  obtain ⟨hu,hc,hl,hr⟩ := physical_gap_contact
  obtain ⟨h1,h2⟩ := physical_two_bounds hb he hv hw
  have hp : physicalParameter z = b :=
    (div_eq_iff (by linarith [sq_nonneg z] : 4+z^2 ≠ 0)).mpr he.symm
  rcases lt_trichotomy z (4-2*Real.sqrt 3) with lt|eq|gt
  · have hk := h1.trans_lt (physical_left_strict hz hu lt)
    rw [hl] at hk
    have hn := physical_parameter_strict hz hu lt
    rw [hp,hc] at hn
    exact ⟨hk.le,iff_of_false hk.ne (fun h => hn.ne h.1)⟩
  · subst z
    have ht := hp.symm.trans hc
    rw [ht] at h1 ⊢
    constructor
    · exact h1.trans_eq hl
    · constructor
      · intro e
        exact ⟨rfl,by linarith only [e]⟩
      · rintro ⟨_,rfl⟩
        ring
  · have hs : 1-z ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
    have ht : 1-(4-2*Real.sqrt 3) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
    have hk := h2.trans_lt (physical_right_strict hs ht (by linarith only [gt]))
    rw [hr] at hk
    have hn := physical_parameter_strict hu hz gt
    rw [hp,hc] at hn
    exact ⟨hk.le,iff_of_false hk.ne (fun h => hn.ne' h.1)⟩

theorem phase_physical_sharp :
    IsGreatest {q | ∃ b z v : ℝ, b ∈ Set.Ico (0:ℝ) 1 ∧ z ∈ Set.Icc (0:ℝ) 1 ∧
      b*(4+z^2) = 2*z ∧ 4 ≤ v ∧ 3/(1-b) ≤ v ∧ (1+b)/3*(4+z^2-v) = q}
       (5*(4-2*Real.sqrt 3)^2/12) := by
  constructor
  · obtain ⟨hz,hb,_,_⟩ := physical_gap_contact
    refine ⟨1/4,_,4,by norm_num,hz,?_,le_rfl,by norm_num,?_⟩
    · exact ((div_eq_iff (by linarith [sq_nonneg (4-2*Real.sqrt 3)] :
        4+(4-2*Real.sqrt 3)^2 ≠ 0)).mp hb).symm
    · ring
  · rintro _ ⟨b,z,v,hb,hz,he,hv,hw,rfl⟩
    exact (phase_physical_core hb hz he hv hw).1

/-! The relative and absolute maxima occur at the same physical parameters. -/

theorem phase_corner_iff {a b v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (ha : 0 ≤ a) (hv : phasePeak b a v) :
    (b = 1/4 ∧ v = 4) ↔ (b = 1/4 ∧ 1 ≤ a) := by
  by_cases e : b = 1/4
  · have h := phase_saturation_iff hb ha hv
    rw [(phase_lim_large hb.2 e.ge).1,(phase_lim_small e.le).2] at h
    exact and_congr_right fun _ => h
  exact iff_of_false (fun h => e h.1) (fun h => e h.1)

theorem phase_two_sharp_bounds {a b v : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (ha : 0 ≤ a) (hv : phasePeak b a v) :
    phaseFixed b a/v ≤ 8-4*Real.sqrt 3 ∧
    (phaseFixed b a/v = 8-4*Real.sqrt 3 ↔ b=1/4 ∧ 1 ≤ a) ∧
    (1+b)/3*(phaseFixed b a-v) ≤ 5*(4-2*Real.sqrt 3)^2/12 ∧
    ((1+b)/3*(phaseFixed b a-v) = 5*(4-2*Real.sqrt 3)^2/12 ↔ b=1/4 ∧ 1 ≤ a) := by
  have hf : 4 ≤ v := (le_max_left _ _).trans (phase_floor hb ha hv)
  have hw : 3/(1-b) ≤ v := (le_max_right _ _).trans (phase_floor hb ha hv)
  have hp : 0 < v := by linarith
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rcases (phase_minimax hb ha hv).eq_or_lt with he|he
  · have hn : ¬ (b=1/4 ∧ 1 ≤ a) := by
      rintro ⟨rfl,h⟩
      exact ne_of_lt ((phase_open_iff hb ha hv).mpr
        ⟨by norm_num,by norm_num,phase_quarter.1.trans_lt (phase_quarter.2.2.trans_le h)⟩) he
    have h₁ : 1 < 8-4*Real.sqrt 3 := by nlinarith
    have h₂ : 0 < 5*(4-2*Real.sqrt 3)^2/12 := by
      have := phase_quarter.2.1
      positivity
    rw [← he,div_self hp.ne',sub_self,mul_zero]
    exact ⟨h₁.le,iff_of_false h₁.ne hn,h₂.le,iff_of_false h₂.ne hn⟩
  obtain ⟨hl,hu,ho⟩ := (phase_open_iff hb ha hv).mp he
  obtain ⟨hz,hs,hc⟩ := phase_open_data hl hu ho
  have hi : firstScale b ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  rw [phaseSwitch,sub_eq_zero] at hs
  have ho' := phase_physical_core hb hi hs hf hw
  have h₁ : 4+(firstScale b)^2 ≤ v*(1+(firstScale b)^2/4) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hf)
      (show 0 ≤ 1+(firstScale b)^2/4 by positivity)]
  have h₂ : 4+(firstScale b)^2 ≤ v*(1+(1-firstScale b)^2/3) := by
    have hw' := (div_le_iff₀ (sub_pos.mpr hb.2)).mp hw
    linarith only [mul_nonneg (sub_nonneg.mpr hw') (show 0 ≤ 4+(firstScale b)^2 by positivity),
      congrArg (fun x => v*x) hs]
  obtain ⟨hr₁,hr₂⟩ := phase_relative_three hp hi h₁ h₂
  rw [hc,← phase_corner_iff hb ha hv]
  refine ⟨hr₁,hr₂.trans ?_,ho'.1,ho'.2⟩
  constructor
  · rintro ⟨he',he''⟩
    have hq : b = physicalParameter (firstScale b) :=
      (eq_div_iff (show 4+(firstScale b)^2 ≠ 0 by positivity)).mpr hs
    rw [he',physical_gap_contact.2.1] at hq
    exact ⟨hq,mul_right_cancel₀ (show 1+(firstScale b)^2/4 ≠ 0 by positivity)
      (by linarith only [he''] : v*(1+(firstScale b)^2/4) = 4*(1+(firstScale b)^2/4))⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨phase_quarter.1,by ring⟩

theorem phase_attained {a : ℝ} (ha : 1 ≤ a) :
    phasePeak (1/4) a 4 ∧
    phaseFixed (1/4) a / 4 = 8-4*Real.sqrt 3 ∧
    (1+1/4)/3*(phaseFixed (1/4) a-4) = 5*(4-2*Real.sqrt 3)^2/12 := by
  have hb : (1/4:ℝ) ∈ Set.Ico (0:ℝ) 1 := by constructor <;> norm_num
  have hl := zero_le_one.trans ha
  obtain ⟨v,hv⟩ := phase_peak_exists hb a
  obtain ⟨_,rfl⟩ := (phase_corner_iff hb hl hv).mpr ⟨rfl,ha⟩
  have h := phase_two_sharp_bounds hb hl hv
  exact ⟨hv,h.2.1.mpr ⟨rfl,ha⟩,h.2.2.2.mpr ⟨rfl,ha⟩⟩

theorem phase_best_spectrum {τ a : ℝ} (hτ : 16 < τ) (ha : 0 ≤ a) :
    let b := primalCoupling τ
    let u := phaseChoice b a
    IsLeast (phaseSpectrum hτ u u) 1 ∧
    IsGreatest (phaseSpectrum hτ u u) ((1+b)/3*phaseFixed b a) ∧
    (∀ s t c, phaseAdmissible a s t → IsGreatest (phaseSpectrum hτ s t) c →
        (1+b)/3*phaseFixed b a ≤ c ∧ ((1+b)/3*phaseFixed b a = c → s = u ∧ t = u)) := by
  intro b u
  obtain ⟨hl,hu⟩ := primalCoupling_range hτ
  have hb : b ∈ Set.Ico (0:ℝ) 1 := ⟨hl.le,hu.trans (by norm_num)⟩
  have hp := phase_fixed_least hb ha
  have hm : |u| ≤ a := by
    rw [abs_of_nonneg (choice_data hb ha).1.1]
    exact (choice_data hb ha).2.1
  refine ⟨(phase_spectrum hτ u u).1,(phase_spectrum_iff hτ u u _).mpr
    ⟨phase_bound_best hb ha,fun c hc => hp.2 ⟨u,u,⟨hm,hm⟩,hc⟩⟩,?_⟩
  intro s t c hs hc
  obtain ⟨z,hz,hz'⟩ := (phase_spectrum hτ s t).2
  rw [hc.unique hz]
  refine ⟨mul_le_mul_of_nonneg_left (hp.2 ⟨s,t,hs,hz'.1⟩) (primal_scale_positive hτ).le,?_⟩
  intro he
  have he' : phaseFixed b a = z := mul_left_cancel₀ (primal_scale_positive hτ).ne' he
  exact phase_fixed_unique hb ha hs (by rw [he']; exact hz'.1)

/-! Every interior ratio is selected by an approach to the common tie. -/

def phaseMaxAt (b a r : ℝ) : Prop :=
  r ∈ Set.Icc (0:ℝ) 1 ∧ ∃ v, phasePeak b a v ∧ phaseRay a r = v * phaseDen b 1 r

def pathNumerator (r a : ℝ) := a*(1-r^2)+(1-a^2)*r
def pathDenominator (r a : ℝ) := 4-(3+a^2)*r^2
def phasePath (r a : ℝ) := pathNumerator r a / pathDenominator r a

theorem phase_path_signs {a r : ℝ} (hr : 0 < r) (h : r < a) (ha : a < 1) :
    0 < pathDenominator r a ∧ a < 4*phasePath r a ∧
    phaseSwitch (phasePath r a) a < 0 ∧ phasePath r a ∈ Set.Ioo (0:ℝ) (2/5) ∧
    phaseH (phasePath r a) a r = 0 := by
  have hl := hr.trans h
  have hu := h.trans ha
  have hi : 0 < 1-a^2 := by nlinarith
  have hj : 0 < 1-r^2 := by nlinarith
  have hd : 0 < pathDenominator r a := by
    unfold pathDenominator
    linarith only [mul_nonneg hi.le (sq_nonneg r),hj]
  have he : phasePath r a * pathDenominator r a = pathNumerator r a :=
    div_mul_cancel₀ _ hd.ne'
  have hf : a < 4*phasePath r a := by
    apply lt_of_mul_lt_mul_right _ hd.le
    have hp := mul_pos (mul_pos hi hr) (show 0 < 4-a*r by nlinarith)
    unfold pathDenominator pathNumerator at he
    unfold pathDenominator
    linarith only [he,hp]
  have hn : phaseSwitch (phasePath r a) a < 0 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < 4-a^2 + a*(a^2+2)*r from add_pos (by linarith) (by positivity))
    unfold phaseSwitch pathDenominator
    unfold pathDenominator pathNumerator at he
    linarith only [hp,congrArg (fun x => (4+a^2)*x) he]
  have hb : phasePath r a < 2/5 := by
    by_contra! hg
    have hp := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 4+a^2 by positivity)
    unfold phaseSwitch at hn
    nlinarith
  refine ⟨hd,hf,hn,⟨by linarith,hb⟩,?_⟩
  unfold phaseH
  unfold pathDenominator pathNumerator at he
  linarith only [he]

theorem phase_fan {a r : ℝ} (hr : 0 < r) (h : r < a) (ha : a < 1) :
    firstScale (phasePath r a) < a ∧ a < lastScale (phasePath r a) ∧
    (∀ s, phaseMaxAt (phasePath r a) a s ↔ s = r) := by
  obtain ⟨_,hf,hn,⟨hb,hu⟩,hh⟩ := phase_path_signs hr h ha
  have hm : phasePath r a ∈ Set.Ico (0:ℝ) 1 := ⟨hb.le,by linarith⟩
  obtain ⟨v,hv,he,_⟩ := phase_contact hm ha ⟨hr,h⟩ hn hh
  refine ⟨?_,lt_min hf ha,?_⟩
  · by_contra! ho
    have e := (first_small hb.le hu).2.2
    rcases ho.eq_or_lt with he|he
    · exact hn.ne ((congrArg (phaseSwitch (phasePath r a)) he).trans e)
    exact (switch_strict hm (switch_data hm).1.2 he).not_ge (hn.le.trans e.ge)
  intro s
  constructor
  · rintro ⟨hs,w,hw,he'⟩
    rw [phase_peak_unique hm hw hv] at he'
    exact (he s hs).mp he'
  rintro rfl
  have hs : s ∈ Set.Icc (0:ℝ) 1 := ⟨hr.le,(h.trans ha).le⟩
  exact ⟨hs,v,hv,(he _ hs).mpr rfl⟩

open Filter Topology

theorem phase_path_limit {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun a => (phasePath r a,a)) (𝓝[<] (1:ℝ)) (𝓝 ((1/4:ℝ),(1:ℝ))) := by
  have hd : 0 < pathDenominator r 1 := by
    unfold pathDenominator
    nlinarith [hr.1,hr.2]
  have hc : ContinuousAt (phasePath r) 1 := by
    exact (show Continuous (pathNumerator r) by unfold pathNumerator; fun_prop).continuousAt.div
      (show Continuous (pathDenominator r) by unfold pathDenominator; fun_prop).continuousAt hd.ne'
  have he : phasePath r 1 = 1/4 := by
    rw [phasePath,div_eq_iff hd.ne',pathNumerator,pathDenominator]
    ring
  have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ)))
  rw [he] at hh
  exact hh.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)

def phaseDomain : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo (0:ℝ) (1/2) ∧ 0 ≤ p.2}

theorem phase_selection_limit {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ phaseDomain, phaseMaxAt p.1 p.2 (f p))
    (hc : ContinuousWithinAt f phaseDomain (1/4,1)) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    f (1/4,1) = r := by
  have he : ∀ᶠ a in 𝓝[<] (1:ℝ), r < a ∧ a < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr.2)).and self_mem_nhdsWithin
  have hh (a : ℝ) (ha : r < a ∧ a < 1) : (phasePath r a,a) ∈ phaseDomain := by
    have h := (phase_path_signs hr.1 ha.1 ha.2).2.2.2.1
    exact ⟨⟨h.1,h.2.trans (by norm_num)⟩,(hr.1.trans ha.1).le⟩
  have hp : Tendsto (fun a => (phasePath r a,a)) (𝓝[<] (1:ℝ))
      (𝓝[phaseDomain] ((1/4:ℝ),(1:ℝ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨phase_path_limit hr,he.mono hh⟩
  have ht : Tendsto (fun a => f (phasePath r a,a)) (𝓝[<] (1:ℝ)) (𝓝 (f (1/4,1))) :=
    hc.tendsto.comp hp
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with a h
  exact ((phase_fan hr.1 h.1 h.2).2.2 (f (phasePath r a,a)) |>.mp (hf _ (hh a h))).symm

theorem phase_no_continuous_selection {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ phaseDomain, phaseMaxAt p.1 p.2 (f p)) :
    ¬ContinuousWithinAt f phaseDomain (1/4,1) := by
  intro hc
  have h := phase_selection_limit (r:=1/3) hf hc (by constructor <;> norm_num)
  have e := phase_selection_limit (r:=2/3) hf hc (by constructor <;> norm_num)
  linarith

/-! The width-dependent rate resolves the singular limit. -/

def phaseRate (b a : ℝ) := max 0 (4*b-a) / (1-a^2)
def phaseRoot (b w : ℝ) := 2*w/(1+Real.sqrt (1+4*w*(w-b)))

theorem phase_before_axis {b a r : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (ha : 0 < a) (hu : a < 1) (h : 4*b ≤ a) (hr : phaseMaxAt b a r) :
    r = 0 := by
  obtain ⟨hi,v,hv,he⟩ := hr
  have ht := (phase_saturation_iff hb ha.le hv).mpr ((min_le_left _ _).trans h)
  rw [(phase_lim_small (by linarith : b ≤ 1/4)).2] at ht
  rw [ht,phaseDen] at he
  by_contra hn
  have hp : 0 < r := hi.1.lt_of_ne (Ne.symm hn)
  have hh := mul_nonneg (sub_nonneg.mpr h) hp.le
  obtain ⟨hl,hr⟩ := phase_arcs hu.le hi
  rcases le_or_gt r a with hs|hs
  · rw [hl hs] at he
    linarith only [hh,he,mul_pos (show 0 < 1-a^2 by nlinarith) (sq_pos_of_pos hp)]
  rw [hr hs.le] at he
  have h₁ : 0 ≤ 1-a*r := by nlinarith [hi.2]
  linarith only [hh,he,mul_pos ha (add_pos_of_pos_of_nonneg (sub_pos.mpr hs)
    (mul_nonneg hp.le h₁))]

theorem phase_rate_balance {b a r : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (1/2))
    (ho : firstScale b < a) (hu : a < 1) (hr : phaseMaxAt b a r) :
    r < 1 ∧ phaseRate b a * (1-r^2) = r*(1-b*r) := by
  have hi : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb.1.le,hb.2.trans (by norm_num)⟩
  have ha := (switch_data hi).1.1.trans_lt ho
  rcases le_or_gt (4*b) a with h|h
  · rw [phase_before_axis hi ha hu h hr,phaseRate,max_eq_left (sub_nonpos.mpr h)]
    norm_num
  obtain ⟨hh,v,hv,he⟩ := hr
  obtain ⟨⟨x,hx,hf,ht⟩,_⟩ := phase_mid_solution hi ho (lt_min h hu) hv
  obtain rfl := (ht r hh).mp he
  refine ⟨hx.2.trans hu,?_⟩
  rw [phaseRate,max_eq_right (sub_pos.mpr h).le,div_mul_eq_mul_div,
    div_eq_iff (show 1-a^2 ≠ 0 by nlinarith)]
  unfold phaseH at hf
  linarith only [hf]

theorem phase_rate_formula {b a r : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (1/2))
    (ho : firstScale b < a) (hu : a < 1) (hr : phaseMaxAt b a r) :
    r = phaseRoot b (phaseRate b a) := by
  have hi : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb.1.le,hb.2.trans (by norm_num)⟩
  have ha := (switch_data hi).1.1.trans_lt ho
  have hw : 0 ≤ phaseRate b a := div_nonneg (le_max_left _ _) (by nlinarith)
  obtain ⟨h₁,h₂⟩ := phase_rate_balance hb ho hu hr
  set w := phaseRate b a
  have he : 1+4*w*(w-b) = (1-2*(b-w)*r)^2 := by
    linear_combination 4*(w-b)*h₂
  have hp : 0 ≤ 1-2*(b-w)*r := by
    nlinarith [hb.2,hr.1.1,mul_nonneg hw hr.1.1]
  rw [phaseRoot,he,Real.sqrt_sq hp,eq_div_iff (by linarith)]
  linarith only [h₂]

theorem phase_rate_value {b a v r : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (1/2))
    (ho : firstScale b < a) (hu : a < 1) (hv : phasePeak b a v)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (he : phaseRay a r = v * phaseDen b 1 r) :
    v = 4+max 0 (4*b-a)*r/(1-b*r) := by
  have hi : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb.1.le,hb.2.trans (by norm_num)⟩
  have ha := (switch_data hi).1.1.trans_lt ho
  rcases le_or_gt (4*b) a with h|h
  · have ht := (phase_saturation_iff hi ha.le hv).mpr ((min_le_left _ _).trans h)
    rw [(phase_lim_small (by linarith : b ≤ 1/4)).2] at ht
    simp [max_eq_left (sub_nonpos.mpr h),ht]
  obtain ⟨⟨x,hx,hf,ht⟩,_⟩ := phase_mid_solution hi ho (lt_min h hu) hv
  obtain rfl := (ht r hr).mp he
  rw [(phase_arcs hu.le hr).1 hx.2.le] at he
  rw [max_eq_right (sub_pos.mpr h).le,← sub_eq_iff_eq_add',eq_div_iff
    (show 1-b*r ≠ 0 by nlinarith [hb.1,hb.2,hr.2])]
  apply mul_right_cancel₀ (phase_one_pos hi r).ne'
  unfold phaseDen at he ⊢
  unfold phaseH at hf
  linear_combination (b*r-1)*he + r*hf

theorem phase_root_continuous : Continuous (fun p : ℝ × ℝ => phaseRoot p.1 p.2) := by
  unfold phaseRoot
  have hf : Continuous (fun p : ℝ × ℝ => 2*p.2) := by fun_prop
  have hg : Continuous (fun p : ℝ × ℝ => 1+Real.sqrt (1+4*p.2*(p.2-p.1))) := by fun_prop
  exact hf.div hg (by intro p; dsimp; positivity)

theorem phase_finite_rate_limit {ι : Type*} {l : Filter ι} {a b r : ι → ℝ} {w : ℝ}
    (hb : Tendsto b l (𝓝 (1/4))) (hw : Tendsto (fun i => phaseRate (b i) (a i)) l (𝓝 w))
    (he : ∀ᶠ i in l, b i ∈ Set.Ioo (0:ℝ) (1/2) ∧ firstScale (b i) < a i ∧ a i < 1 ∧
      phaseMaxAt (b i) (a i) (r i)) :
    Tendsto r l (𝓝 (phaseRoot (1/4) w)) := by
  have ht := (phase_root_continuous.tendsto (1/4,w)).comp (hb.prodMk_nhds hw)
  apply ht.congr'
  filter_upwards [he] with i hi
  exact (phase_rate_formula hi.1 hi.2.1 hi.2.2.1 hi.2.2.2).symm

theorem phase_infinite_rate_limit {ι : Type*} {l : Filter ι} {a b r : ι → ℝ}
    (hw : Tendsto (fun i => phaseRate (b i) (a i)) l atTop)
    (he : ∀ᶠ i in l, b i ∈ Set.Ioo (0:ℝ) (1/2) ∧ firstScale (b i) < a i ∧ a i < 1 ∧
      phaseMaxAt (b i) (a i) (r i)) :
    Tendsto r l (𝓝 1) := by
  have ht : Tendsto (fun i => 1-(phaseRate (b i) (a i))⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l)).sub hw.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [he,hw.eventually (eventually_gt_atTop 0)] with i hi hp
    obtain ⟨hx,hy⟩ := phase_rate_balance hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    have hr := hi.2.2.2.1.1
    rw [sub_le_comm,← one_div,le_div_iff₀ hp]
    linarith only [hx,hy,mul_nonneg hi.1.1.le (sq_nonneg (r i)),
      mul_nonneg hp.le (mul_nonneg hr (sub_nonneg.mpr hx.le))]
  exact he.mono fun _ h => h.2.2.2.1.2

theorem phase_quarter_limit {r : ℝ → ℝ}
    (he : ∀ᶠ a in 𝓝[<] (1:ℝ), phaseMaxAt (1/4) a (r a)) :
    Tendsto r (𝓝[<] (1:ℝ)) (𝓝 (Real.sqrt 6-2)) := by
  have hh : ∀ᶠ a in 𝓝[<] (1:ℝ), firstScale (1/4) < a ∧ a < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (phase_quarter.1.trans_lt phase_quarter.2.2))).and self_mem_nhdsWithin
  have hw : Tendsto (fun a => phaseRate (1/4) a) (𝓝[<] (1:ℝ)) (𝓝 (1/2)) := by
    have hv : Tendsto (fun a : ℝ => 1/(1+a)) (𝓝[<] 1) (𝓝 (1/(1+1))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
        (by norm_num)
    rw [show (1:ℝ)+1 = 2 by norm_num] at hv
    apply hv.congr'
    filter_upwards [hh] with a h
    have hp := (phase_quarter.2.1.trans (phase_quarter.1 ▸ h.1))
    rw [phaseRate,max_eq_right (by linarith [h.2])]
    have hd : 0 < 1-a^2 := by nlinarith [h.2]
    field_simp
    ring
  have hd : phaseRoot (1/4) (1/2) = Real.sqrt 6-2 := by
    have h : Real.sqrt (1+4*(1/2)*(1/2-1/4)) = Real.sqrt 6/2 := by
      rw [show (1:ℝ)+4*(1/2)*(1/2-1/4) = 6/4 by norm_num,
        Real.sqrt_div (by norm_num),show Real.sqrt 4 = 2 by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num),Real.sqrt_nonneg 4]]
    rw [phaseRoot,h,div_eq_iff (by positivity)]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  rw [← hd]
  refine phase_finite_rate_limit tendsto_const_nhds hw ?_
  filter_upwards [hh,he] with a h ha
  exact ⟨by constructor <;> norm_num,h.1,h.2,ha⟩

/-! Mixed tests in the strict gap. The entries of the symmetric jump moment
are u and v on the diagonal and w off the diagonal. -/

def phaseMoment (b u v w : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ w^2 ≤ u*v ∧ u+v-2*b*w = 1

def phaseMean (u v w s t : ℝ) := (4+s^2)*u+(4+t^2)*v-2*(s+t)*w

def phaseDiagonal (b z : ℝ) := 1/(2*(1-b*z))

def phaseMixed (b a u v w : ℝ) : Prop :=
  phaseMoment b u v w ∧ ∀ s t, phaseAdmissible a s t → phaseFixed b a ≤ phaseMean u v w s t

theorem phase_mean_jump (x y s t : ℝ) :
    phaseMean (x^2) (y^2) (x*y) s t = phaseEnergy s t x y := by
  unfold phaseMean phaseEnergy
  ring

theorem phase_mean_center {b a z u v w : ℝ} (hb : b < 1) (hz : z = firstScale b)
    (ha : z ≤ a) (he : phaseSwitch b z = 0) (hm : phaseMoment b u v w) :
    phaseFixed b a = 4+z^2 ∧ phaseMean u v w z z = 4+z^2 := by
  unfold phaseSwitch at he
  constructor
  · unfold phaseFixed equalValue phaseChoice
    rw [← hz,min_eq_right ha]
    apply (div_eq_iff (sub_pos.mpr hb).ne').mpr
    linear_combination he
  unfold phaseMean
  linear_combination (4+z^2)*hm.2.2.2 + 2*w*he

theorem phase_mean_direction {a z u w : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) (ha : z < a)
    (h : ∀ d : ℝ, |z+d| ≤ a → 0 ≤ d^2*u + 2*d*(z*u-w)) : z*u = w := by
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hu1 : 0 < 1+u := by linarith
  let d := min (a-z) (|z*u-w|/(1+u))
  have hd : 0 < d := lt_min (sub_pos.mpr ha) (div_pos hp hu1)
  have hda : d ≤ a-z := min_le_left _ _
  have hdu : d*(1+u) ≤ |z*u-w| := (le_div_iff₀ hu1).mp (min_le_right _ _)
  have hsmall : d*u < |z*u-w| := by linarith only [hd,hdu]
  have hlarge : |z*u-w| ≤ d*u := by
    have h₁ := h d (abs_le.mpr ⟨by linarith,by linarith⟩)
    have h₂ := h (-d) (abs_le.mpr ⟨by linarith,by linarith⟩)
    apply le_of_mul_le_mul_left _ hd
    conv_lhs => rw [← abs_of_pos hd, ← abs_mul]
    apply abs_le.mpr
    have hpos := mul_nonneg (sq_nonneg d) hu
    constructor <;> linarith only [h₁,h₂,hpos]
  exact (not_lt.mpr hlarge) hsmall

theorem phase_moment_pos {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (hz : z = firstScale b) :
    0 < z ∧ z < 1 ∧ phaseSwitch b z = 0 ∧ 0 < 1-b*z := by
  obtain ⟨hl,hu,he⟩ := first_small hb.1.le hb.2
  rw [← hz] at hl hu he
  refine ⟨?_,hu,he,?_⟩
  · unfold phaseSwitch at he
    linarith only [he,mul_pos hb.1 (show 0 < 4+z^2 by positivity)]
  linarith only [mul_pos hb.1 (sub_pos.mpr hu),hb.2]

theorem phase_diagonal_data {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (hz : z = firstScale b) :
    let r := phaseDiagonal b z
    0 < r ∧ phaseMoment b r r (z*r) ∧ (z*r)^2 < r*r := by
  obtain ⟨hl,hu,_,hd⟩ := phase_moment_pos hb hz
  let r := phaseDiagonal b z
  have hr : 0 < r := one_div_pos.mpr (by positivity)
  have hs : (z*r)^2 < r*r := by
    have h₁ := mul_pos (sub_pos.mpr hu) (show 0 < 1+z by linarith only [hl])
    linarith only [mul_pos h₁ (sq_pos_of_pos hr)]
  refine ⟨hr,⟨hr.le,hr.le,hs.le,?_⟩,hs⟩
  unfold phaseDiagonal
  field_simp
  ring

theorem phase_mixed_excess {b a z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (ha : z ≤ a) (s t : ℝ) :
    let r := phaseDiagonal b z
    phaseMean r r (z*r) s t - phaseFixed b a = r*((s-z)^2+(t-z)^2) := by
  obtain ⟨_,_,he,_⟩ := phase_moment_pos hb hz
  obtain ⟨_,hm,_⟩ := phase_diagonal_data hb hz
  obtain ⟨h₁,h₂⟩ := phase_mean_center (by linarith only [hb.2]) hz ha he hm
  rw [h₁,← h₂]
  unfold phaseMean
  ring

theorem phase_mixed_iff {b a z u v w : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (ha : z < a) :
    phaseMixed b a u v w ↔ u = phaseDiagonal b z ∧ v = phaseDiagonal b z ∧
      w = z * phaseDiagonal b z := by
  obtain ⟨hl,_,he,hd⟩ := phase_moment_pos hb hz
  constructor
  · rintro ⟨hm,h⟩
    obtain ⟨h₁,h₂⟩ := phase_mean_center (by linarith only [hb.2]) hz ha.le he hm
    have ha' : |z| ≤ a := (abs_of_pos hl).le.trans ha.le
    have hu : z*u = w := by
      apply phase_mean_direction hm.1 hl.le ha
      intro d hδ
      have h₃ := h (z+d) z ⟨hδ,ha'⟩
      rw [h₁,← h₂] at h₃
      unfold phaseMean at h₃
      linear_combination h₃
    have hv : z*v = w := by
      apply phase_mean_direction hm.2.1 hl.le ha
      intro d hδ
      have h₃ := h z (z+d) ⟨ha',hδ⟩
      rw [h₁,← h₂] at h₃
      unfold phaseMean at h₃
      linear_combination h₃
    have huv := mul_left_cancel₀ hl.ne' (hu.trans hv.symm)
    have hur : u = phaseDiagonal b z := by
      unfold phaseDiagonal
      apply (eq_div_iff (show 0 < 2*(1-b*z) by positivity).ne').mpr
      linear_combination hm.2.2.2 + huv - 2*b*hu
    exact ⟨hur,huv.symm.trans hur,by rw [← hu,hur]⟩
  rintro ⟨rfl,rfl,rfl⟩
  obtain ⟨hr,hm,_⟩ := phase_diagonal_data hb hz
  refine ⟨hm,fun s t _ ↦ sub_nonneg.mp ?_⟩
  rw [phase_mixed_excess hb hz ha.le]
  exact mul_nonneg hr.le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem phase_mixed_rank {b a u v w : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (ha : firstScale b < a) (h : phaseMixed b a u v w) : w^2 < u*v := by
  obtain ⟨rfl,rfl,rfl⟩ := (phase_mixed_iff hb rfl ha).mp h
  exact (phase_diagonal_data hb rfl).2.2

theorem phase_mixed_weights {b a u v w : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (ha : firstScale b < a) (h : phaseMixed b a u v w) (s t : ℝ) :
    phaseMean u v w s t = phaseFixed b a ↔ s = firstScale b ∧ t = firstScale b := by
  obtain ⟨rfl,rfl,rfl⟩ := (phase_mixed_iff hb rfl ha).mp h
  rw [← sub_eq_zero,phase_mixed_excess hb rfl ha.le,mul_eq_zero]
  have hr := (phase_diagonal_data hb rfl).1
  rw [or_iff_right hr.ne']
  constructor
  · intro he
    have hh : (s-firstScale b)^2 = 0 :=
      le_antisymm (by linarith only [he,sq_nonneg (t-firstScale b)]) (sq_nonneg _)
    rw [hh,zero_add] at he
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hh),sub_eq_zero.mp (sq_eq_zero_iff.mp he)⟩
  rintro ⟨rfl,rfl⟩
  ring

theorem phase_mixed_value {b a : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (ha : firstScale b < a) :
    IsGreatest {c : ℝ | ∃ u v w, phaseMoment b u v w ∧
      ∀ s t, phaseAdmissible a s t → c ≤ phaseMean u v w s t} (phaseFixed b a) := by
  let r := phaseDiagonal b (firstScale b)
  refine ⟨⟨r,r,firstScale b*r,(phase_mixed_iff hb rfl ha).mpr ⟨rfl,rfl,rfl⟩⟩,?_⟩
  rintro c ⟨u,v,w,hm,h⟩
  obtain ⟨hl,_,he,_⟩ := phase_moment_pos hb rfl
  obtain ⟨h₁,h₂⟩ := phase_mean_center (by linarith only [hb.2]) rfl ha.le he hm
  have ha' := (abs_of_pos hl).le.trans ha.le
  exact (h _ _ ⟨ha',ha'⟩).trans_eq (h₂.trans h₁.symm)

def phaseMass (b z : ℝ) := (1+z)*(1-b)*phaseDiagonal b z

theorem phase_mixed_mass {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (hz : z = firstScale b) :
    phaseMass b z ∈ Set.Ioo (0:ℝ) 1 ∧
    1-phaseMass b z = (1-z)*(1+b)*phaseDiagonal b z := by
  obtain ⟨hl,hu,_,_⟩ := phase_moment_pos hb hz
  obtain ⟨hr,hm,_⟩ := phase_diagonal_data hb hz
  have hk : 1-phaseMass b z = (1-z)*(1+b)*phaseDiagonal b z := by
    unfold phaseMass
    linear_combination -hm.2.2.2
  refine ⟨⟨?_,sub_pos.mp ?_⟩,hk⟩
  · unfold phaseMass
    have hh : 0 < 1-b := by linarith only [hb.2]
    positivity
  rw [hk]
  have hh := sub_pos.mpr hu
  have hn := hb.1
  positivity

theorem phase_mixed_pair {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (hz : z = firstScale b)
    (s t : ℝ) :
    let r := phaseDiagonal b z
    phaseMean r r (z*r) s t =
      phaseMass b z * (phaseEnergy s t 1 1 / phaseDen b 1 1) +
      (1-phaseMass b z) * (phaseEnergy s t 1 (-1) / phaseDen b 1 (-1)) := by
  have h₁ : 0 < 1-b := by linarith only [hb.2]
  have h₂ : 0 < 1+b := by linarith only [hb.1]
  rw [(phase_mixed_mass hb hz).2,phaseMass,show phaseDen b 1 1 = 2*(1-b) by unfold phaseDen; ring,
    show phaseDen b 1 (-1) = 2*(1+b) by unfold phaseDen; ring]
  unfold phaseMean phaseEnergy
  field_simp
  ring

theorem phase_single_test {b x y : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (hn : x ≠ 0 ∨ y ≠ 0) :
    let d := phaseDen b x y
    phaseMoment b (x^2/d) (y^2/d) (x*y/d) ∧ (x*y/d)^2 = x^2/d * (y^2/d) ∧
      ∀ s t, phaseMean (x^2/d) (y^2/d) (x*y/d) s t = phaseEnergy s t x y / d := by
  have hd := phase_den_pos hb hn
  let d := phaseDen b x y
  have he : (x*y/d)^2 = x^2/d * (y^2/d) := by ring
  refine ⟨⟨div_nonneg (sq_nonneg _) hd.le,div_nonneg (sq_nonneg _) hd.le,he.le,?_⟩,he,?_⟩
  · field_simp
    unfold phaseDen
    ring
  intro s t
  rw [← phase_mean_jump]
  unfold phaseMean
  ring

theorem phase_single_improves {b a x y : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (ha : firstScale b < a) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ s t, phaseAdmissible a s t ∧ phaseEnergy s t x y < phaseFixed b a * phaseDen b x y := by
  have hb' : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb.1.le,by linarith only [hb.2]⟩
  obtain ⟨hm,he,hf⟩ := phase_single_test hb' hn
  by_contra! h
  apply (phase_mixed_rank hb ha ⟨hm,?_⟩).ne he
  intro s t hs
  rw [hf]
  exact (le_div_iff₀ (phase_den_pos hb' hn)).mpr (h s t hs)

/-! All widths. An optimal moment need not be unique at a boundary. -/

theorem phase_moment_slack {b u v w : ℝ} (hm : phaseMoment b u v w) :
    0 ≤ u+v-2*w ∧ (u+v-2*w = 0 ↔ u = w ∧ v = w) := by
  have hsq := hm.2.2.1
  constructor
  · by_contra! hn
    have hp := mul_pos (show 0 < 2*w-(u+v) by linarith only [hn])
      (show 0 < 2*w+(u+v) by linarith only [hn,hm.1,hm.2.1])
    linarith only [hp,hsq,sq_nonneg (u-v)]
  constructor
  · intro he
    rw [show w = (u+v)/2 by linarith only [he]] at hsq
    have he' : (u-v)^2 = 0 := le_antisymm (by linarith only [hsq]) (sq_nonneg _)
    have huv := sq_eq_zero_iff.mp he'
    constructor <;> linarith only [he,huv]
  rintro ⟨rfl,rfl⟩
  ring

theorem phase_mean_slack {b a u v w : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hm : phaseMoment b u v w) :
    let q := phaseChoice b a
    (1-b)*(phaseFixed b a - phaseMean u v w q q) = phaseSwitch b q*(u+v-2*w) := by
  let q := phaseChoice b a
  have hc : phaseFixed b a * (1-b) = 3+(1-q)^2 :=
    div_mul_cancel₀ _ (sub_pos.mpr hb.2).ne'
  change (1-b)*(phaseFixed b a - phaseMean u v w q q) = phaseSwitch b q*(u+v-2*w)
  unfold phaseMean phaseSwitch
  linear_combination hc - (3+(1-q)^2)*hm.2.2.2

theorem phase_mean_down {a q u w : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hqa : q ≤ a) (ha : 0 < a)
    (h : ∀ d : ℝ, |q+d| ≤ a → 0 ≤ d^2*u + 2*d*(q*u-w)) : q*u ≤ w := by
  by_contra! hn
  have hp := sub_pos.mpr hn
  have hu1 : 0 < 1+u := by linarith
  let d := min a ((q*u-w)/(1+u))
  have hd : 0 < d := lt_min ha (div_pos hp hu1)
  have hda : d ≤ a := min_le_left _ _
  have hdu : d*(1+u) ≤ q*u-w := (le_div_iff₀ hu1).mp (min_le_right _ _)
  have hδ := h (-d) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hstrict : 0 < 2*(q*u-w)-d*u := by linarith only [hp,hd,hdu]
  linarith only [mul_pos hd hstrict,hδ]

def phaseSupport (a q u v w : ℝ) : Prop :=
  a = 0 ∨ (q*u ≤ w ∧ q*v ≤ w ∧ (q = a ∨ (q*u = w ∧ q*v = w)))

theorem phase_support_iff {a q u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq : 0 ≤ q) (hqa : q ≤ a) :
    (∀ s t, phaseAdmissible a s t → phaseMean u v w q q ≤ phaseMean u v w s t) ↔
      phaseSupport a q u v w := by
  constructor
  · intro h
    rcases (hq.trans hqa).eq_or_lt with ha|ha
    · exact Or.inl ha.symm
    have hadm : |q| ≤ a := (abs_of_nonneg hq).le.trans hqa
    have left : ∀ d : ℝ, |q+d| ≤ a → 0 ≤ d^2*u + 2*d*(q*u-w) := by
      intro d hδ
      have he := h (q+d) q ⟨hδ,hadm⟩
      unfold phaseMean at he
      linear_combination he
    have right : ∀ d : ℝ, |q+d| ≤ a → 0 ≤ d^2*v + 2*d*(q*v-w) := by
      intro d hδ
      have he := h q (q+d) ⟨hadm,hδ⟩
      unfold phaseMean at he
      linear_combination he
    refine Or.inr ⟨phase_mean_down hu hq hqa ha left,phase_mean_down hv hq hqa ha right,?_⟩
    rcases hqa.eq_or_lt with hq'|hq'
    · exact Or.inl hq'
    exact Or.inr ⟨phase_mean_direction hu hq hq' left,phase_mean_direction hv hq hq' right⟩
  rintro h s t ⟨hs,ht⟩
  rcases h with ha|⟨hw,hw',he⟩
  · have hs' := abs_le.mp hs
    have ht' := abs_le.mp ht
    rw [show s = q by linarith,show t = q by linarith]
  have h₁ := mul_nonneg (sq_nonneg (s-q)) hu
  have h₂ := mul_nonneg (sq_nonneg (t-q)) hv
  unfold phaseMean
  rcases he with he|⟨he,hf⟩
  · have h₃ := mul_nonneg_of_nonpos_of_nonpos
      (show s-q ≤ 0 by linarith only [he,hs,le_abs_self s]) (sub_nonpos.mpr hw)
    have h₄ := mul_nonneg_of_nonpos_of_nonpos
      (show t-q ≤ 0 by linarith only [he,ht,le_abs_self t]) (sub_nonpos.mpr hw')
    linarith only [h₁,h₂,h₃,h₄]
  linarith only [h₁,h₂,congrArg (fun x => 2*(s-q)*x) he,congrArg (fun x => 2*(t-q)*x) hf]

theorem phase_mean_le {b a u v w : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hm : phaseMoment b u v w) :
    phaseMean u v w (phaseChoice b a) (phaseChoice b a) ≤ phaseFixed b a := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hb.2)
  rw [phase_mean_slack hb hm]
  exact mul_nonneg (choice_data hb ha).2.2.1 (phase_moment_slack hm).1

theorem phase_mixed_criterion {b a u v w : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    phaseMixed b a u v w ↔ phaseMoment b u v w ∧
      (phaseSwitch b (phaseChoice b a) = 0 ∨ (u = w ∧ v = w)) ∧
      phaseSupport a (phaseChoice b a) u v w := by
  obtain ⟨⟨hl,_⟩,hq,_,_⟩ := choice_data hb ha
  have hadm : |phaseChoice b a| ≤ a := (abs_of_nonneg hl).le.trans hq
  unfold phaseMixed
  refine and_congr_right fun hm => ?_
  rw [← phase_support_iff hm.1 hm.2.1 hl hq,← (phase_moment_slack hm).2,← mul_eq_zero,
    ← phase_mean_slack hb hm,mul_eq_zero,or_iff_right (sub_pos.mpr hb.2).ne',sub_eq_zero]
  constructor
  · intro h
    have he := le_antisymm (h _ _ ⟨hadm,hadm⟩) (phase_mean_le hb ha hm)
    exact ⟨he,fun s t hs => he.ge.trans (h s t hs)⟩
  rintro ⟨he,h⟩ s t hs
  exact he.le.trans (h s t hs)

theorem phase_mixed_equal {b a u v w : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (h : a < firstScale b ∨ 2/5 ≤ b) :
    phaseMixed b a u v w ↔ u = phaseDiagonal b 1 ∧ v = phaseDiagonal b 1 ∧
      w = phaseDiagonal b 1 := by
  rw [phase_mixed_criterion hb ha]
  let q := phaseChoice b a
  have hc : q = a ∨ q = 1 := by
    unfold q phaseChoice
    rcases h with h|h
    · exact Or.inl (min_eq_left h.le)
    rw [firstScale,ite_eq_right h.not_gt]
    exact min_choice _ _
  have he : 0 < phaseSwitch b q ∨ q = 1 := by
    rcases lt_or_ge a (firstScale b) with hn|hn
    · left
      unfold q phaseChoice
      rw [min_eq_left hn.le]
      exact (switch_data hb).2.1.trans_lt (switch_strict hb (switch_data hb).1.2 hn)
    have hd := h.resolve_left hn.not_gt
    right
    unfold q phaseChoice
    rw [min_eq_right hn,firstScale,ite_eq_right hd.not_gt]
  constructor
  · rintro ⟨hm,hk,hs⟩
    have align : u = w ∧ v = w := by
      rcases he with he|he
      · exact hk.resolve_left he.ne'
      have ha' : 1 ≤ a := he ▸ (show q ≤ a from (choice_data hb ha).2.1)
      change phaseSupport a q u v w at hs
      rw [he] at hs
      rcases hs with hs|⟨h₁,h₂,_⟩
      · linarith
      exact (phase_moment_slack hm).2.mp
        (le_antisymm (by linarith only [h₁,h₂]) (phase_moment_slack hm).1)
    have hw : w = phaseDiagonal b 1 := by
      unfold phaseDiagonal
      rw [mul_one]
      apply (eq_div_iff (mul_pos two_pos (sub_pos.mpr hb.2)).ne').mpr
      linarith only [hm.2.2.2,align.1,align.2]
    exact ⟨align.1.trans hw,align.2.trans hw,hw⟩
  rintro ⟨rfl,rfl,rfl⟩
  let r := phaseDiagonal b 1
  have hd := sub_pos.mpr hb.2
  have hr : 0 < r := by unfold r phaseDiagonal; rw [mul_one]; positivity
  have h₁ : q*r ≤ r := mul_le_of_le_one_left hr.le (choice_data hb ha).1.2
  refine ⟨⟨hr.le,hr.le,by rw [sq],?_⟩,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨h₁,h₁,?_⟩⟩
  · unfold phaseDiagonal
    rw [mul_one]
    field_simp
    ring
  rcases hc with hc|hc
  · exact Or.inl hc
  exact Or.inr ⟨by rw [show phaseChoice b a = 1 from hc,one_mul],
    by rw [show phaseChoice b a = 1 from hc,one_mul]⟩

theorem phase_mixed_zero {a u v w : ℝ} (ha : 0 ≤ a) :
    phaseMixed 0 a u v w ↔ phaseMoment 0 u v w ∧ (a = 0 ∨ w = 0) := by
  rw [phase_mixed_criterion ⟨le_rfl,zero_lt_one⟩ ha]
  have hq : phaseChoice 0 a = 0 := by
    rw [phaseChoice,show firstScale 0 = 0 by simp [firstScale],min_eq_right ha]
  rw [hq]
  refine and_congr_right fun _ => ?_
  simp only [phaseSwitch,zero_mul,mul_zero,sub_self,eq_self,true_or,true_and,phaseSupport]
  constructor
  · rintro (he|⟨_,_,he|he⟩)
    · exact Or.inl he
    · exact Or.inl he.symm
    exact Or.inr he.1.symm
  rintro (he|he)
  · exact Or.inl he
  exact Or.inr ⟨he.ge,he.ge,Or.inr ⟨he.symm,he.symm⟩⟩

theorem phase_mixed_threshold {b a u v w : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (ha : a = firstScale b) :
    phaseMixed b a u v w ↔ phaseMoment b u v w ∧ a*u ≤ w ∧ a*v ≤ w := by
  obtain ⟨hl,_,he,_⟩ := phase_moment_pos hb ha
  have hb' : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb.1.le,by linarith only [hb.2]⟩
  rw [phase_mixed_criterion hb' hl.le,phaseChoice,min_eq_left ha.le,he]
  simp [phaseSupport,hl.ne']

theorem phase_mixed_rank_one {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    (∃ u v w, phaseMixed b a u v w ∧ w^2 = u*v) ↔
      ¬ (0 < b ∧ b < 2/5 ∧ firstScale b < a) := by
  constructor
  · rintro ⟨u,v,w,hm,he⟩ ⟨hp,hu,hn⟩
    exact (phase_mixed_rank ⟨hp,hu⟩ hn hm).ne he
  intro h
  obtain ⟨c,hc⟩ := phase_peak_exists hb a
  have hl : phaseFixed b a ≤ c := le_of_not_gt (fun he => h ((phase_open_iff hb ha hc).mp he))
  obtain ⟨x,y,hn,ht⟩ := (phase_peak_greatest hb ha hc).1
  obtain ⟨hm,he,hf⟩ := phase_single_test hb hn
  refine ⟨_,_,_,⟨hm,?_⟩,he⟩
  intro s t hs
  rw [hf]
  exact hl.trans ((le_div_iff₀ (phase_den_pos hb hn)).mpr (ht s t hs))

theorem phase_mixed_exists {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    ∃ u v w, phaseMixed b a u v w := by
  by_cases h : 0 < b ∧ b < 2/5 ∧ firstScale b < a
  · let r := phaseDiagonal b (firstScale b)
    exact ⟨r,r,firstScale b*r,
      (phase_mixed_iff ⟨h.1,h.2.1⟩ rfl h.2.2).mpr ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨u,v,w,hm,_⟩ := (phase_mixed_rank_one hb ha).mpr h
  exact ⟨u,v,w,hm⟩

theorem phase_mixed_all_rank_two {b a c : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a)
    (hc : phasePeak b a c) :
    ((∃ u v w, phaseMixed b a u v w) ∧ ∀ u v w, phaseMixed b a u v w → w^2 < u*v) ↔
      c < phaseFixed b a := by
  rw [phase_open_iff hb ha hc]
  constructor
  · rintro ⟨_,h⟩
    by_contra hn
    obtain ⟨u,v,w,hm,he⟩ := (phase_mixed_rank_one hb ha).mpr hn
    exact (h u v w hm).ne he
  rintro ⟨hp,hu,hn⟩
  exact ⟨phase_mixed_exists hb ha,fun _ _ _ hm => phase_mixed_rank ⟨hp,hu⟩ hn hm⟩

theorem phase_mixed_some_rank_two {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    (∃ u v w, phaseMixed b a u v w ∧ w^2 < u*v) ↔ b < 2/5 ∧ firstScale b ≤ a := by
  constructor
  · rintro ⟨u,v,w,hm,hs⟩
    have hn : ¬(a < firstScale b ∨ 2/5 ≤ b) := by
      intro he
      obtain ⟨rfl,rfl,rfl⟩ := (phase_mixed_equal hb ha he).mp hm
      exact hs.ne (sq _)
    exact ⟨lt_of_not_ge (fun h => hn (Or.inr h)),le_of_not_gt fun h => hn (Or.inl h)⟩
  rintro ⟨hu,hq⟩
  rcases hb.1.eq_or_lt with he|hp
  · rw [← he]
    refine ⟨1/2,1/2,0,(phase_mixed_zero ha).mpr ⟨?_,Or.inr rfl⟩,by norm_num⟩
    norm_num [phaseMoment]
  have hb' : b ∈ Set.Ioo (0:ℝ) (2/5) := ⟨hp,hu⟩
  let r := phaseDiagonal b (firstScale b)
  obtain ⟨_,hm,hs⟩ := phase_diagonal_data hb' rfl
  refine ⟨r,r,firstScale b*r,?_,hs⟩
  rcases hq.eq_or_lt with he|hn
  · exact (phase_mixed_threshold hb' he.symm).mpr ⟨hm,by rw [← he],by rw [← he]⟩
  exact (phase_mixed_iff hb' rfl hn).mpr ⟨rfl,rfl,rfl⟩

theorem phase_mixed_value_all {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    IsGreatest {c : ℝ | ∃ u v w, phaseMoment b u v w ∧
      ∀ s t, phaseAdmissible a s t → c ≤ phaseMean u v w s t} (phaseFixed b a) := by
  obtain ⟨u,v,w,h⟩ := phase_mixed_exists hb ha
  refine ⟨⟨u,v,w,h⟩,?_⟩
  rintro c ⟨u,v,w,hm,hc⟩
  obtain ⟨⟨hl,_⟩,hq,_,_⟩ := choice_data hb ha
  have hadm : |phaseChoice b a| ≤ a := (abs_of_nonneg hl).le.trans hq
  exact (hc _ _ ⟨hadm,hadm⟩).trans (phase_mean_le hb ha hm)

/-! A moment with zero determinant is one normalized jump. A positive
determinant requires two real jumps, and two always suffice. -/

theorem phase_moment_columns {b u v w : ℝ} (hm : phaseMoment b u v w) :
    ∃ x y z : ℝ, x^2 = u ∧ y^2+z^2 = v ∧ x*y = w ∧
      phaseDen b x y + phaseDen b 0 z = 1 ∧ (z = 0 ↔ w^2 = u*v) := by
  have repr : ∃ x y z : ℝ, x^2 = u ∧ y^2+z^2 = v ∧ x*y = w ∧ (x = 0 → z = 0) := by
    rcases hm.1.eq_or_lt with hu|hu
    · have hw : w = 0 := by
        have hs := hm.2.2.1
        rw [← hu,zero_mul] at hs
        exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
      exact ⟨0,Real.sqrt v,0,by rw [← hu]; ring,by simp [Real.sq_sqrt hm.2.1],
        by simp [hw],fun _ => rfl⟩
    let x := Real.sqrt u
    let y := w/x
    have hx : 0 < x := Real.sqrt_pos.mpr hu
    have hx' : x^2 = u := Real.sq_sqrt hu.le
    have hxy : x*y = w := mul_div_cancel₀ _ hx.ne'
    have hy : y^2 ≤ v := by
      apply le_of_mul_le_mul_left _ hu
      rw [← hx',← mul_pow,hxy,hx']
      exact hm.2.2.1
    refine ⟨x,y,Real.sqrt (v-y^2),hx',?_,hxy,fun h => (hx.ne' h).elim⟩
    rw [Real.sq_sqrt (sub_nonneg.mpr hy)]
    ring
  obtain ⟨x,y,z,rfl,rfl,rfl,hn⟩ := repr
  refine ⟨x,y,z,rfl,rfl,rfl,?_,?_⟩
  · unfold phaseDen
    linear_combination hm.2.2.2
  constructor
  · intro hz
    rw [hz]
    ring
  intro he
  have hzero : (x*z)^2 = 0 := by linear_combination -he
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hzero)).elim hn id

theorem phase_moment_single_iff {b u v w : ℝ} (hm : phaseMoment b u v w) :
    w^2 = u*v ↔ ∃ x y : ℝ, phaseDen b x y = 1 ∧ x^2 = u ∧ y^2 = v ∧ x*y = w := by
  constructor
  · intro he
    obtain ⟨x,y,z,hx,hy,hw,hd,hs⟩ := phase_moment_columns hm
    rw [hs.mpr he] at hy hd
    simp only [phaseDen,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,sub_zero] at hy hd
    exact ⟨x,y,hd,hx,hy,hw⟩
  rintro ⟨x,y,_,rfl,rfl,rfl⟩
  ring

theorem phase_moment_two_tests {b u v w : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hm : phaseMoment b u v w) (hs : w^2 < u*v) :
    ∃ x y z p : ℝ, x ≠ 0 ∧ z ≠ 0 ∧ p ∈ Set.Ioo (0:ℝ) 1 ∧ p = phaseDen b x y ∧
      1-p = phaseDen b 0 z ∧ x^2 = u ∧ y^2+z^2 = v ∧ x*y = w ∧
      ∀ s t, phaseMean u v w s t =
        p * (phaseEnergy s t x y / phaseDen b x y) +
        (1-p) * (phaseEnergy s t 0 z / phaseDen b 0 z) := by
  obtain ⟨x,y,z,hx,hy,hw,hd,he⟩ := phase_moment_columns hm
  have hz : z ≠ 0 := fun h => hs.ne (he.mp h)
  have hn : x ≠ 0 := by
    intro h
    rw [← hx,← hw,h,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_mul] at hs
    exact lt_irrefl _ hs
  have hp := phase_den_pos (x:=x) (y:=y) hb (Or.inl hn)
  have hq := phase_den_pos (x:=0) (y:=z) hb (Or.inr hz)
  have hq' : 1-phaseDen b x y = phaseDen b 0 z := by linarith only [hd]
  refine ⟨x,y,z,phaseDen b x y,hn,hz,⟨hp,by linarith only [hd,hq]⟩,rfl,hq',hx,hy,hw,?_⟩
  intro s t
  rw [hq',mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hq.ne',← hx,← hy,← hw]
  unfold phaseMean phaseEnergy
  ring

theorem phase_mixed_unique_iff {b a : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (ha : 0 ≤ a) :
    (∃! m : ℝ × ℝ × ℝ, phaseMixed b a m.1 m.2.1 m.2.2) ↔
      0 < b ∧ (2/5 ≤ b ∨ a ≠ firstScale b) := by
  constructor
  · intro h
    have distinct (h₁ : ¬ (0 < b ∧ b < 2/5 ∧ firstScale b < a))
        (h₂ : b < 2/5 ∧ firstScale b ≤ a) : False := by
      obtain ⟨u,v,w,hm,he⟩ := (phase_mixed_rank_one hb ha).mpr h₁
      obtain ⟨x,y,z,hn,hs⟩ := (phase_mixed_some_rank_two hb ha).mpr h₂
      have hh : (u,v,w) = (x,y,z) := h.unique (y₁:=(u,v,w)) (y₂:=(x,y,z)) hm hn
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
      exact hs.ne he
    constructor
    · rcases hb.1.eq_or_lt with he|hp
      · apply False.elim
        apply distinct (fun h' => h'.1.ne he)
        rw [← he,show firstScale 0 = 0 by simp [firstScale]]
        exact ⟨by norm_num,ha⟩
      exact hp
    rcases lt_or_ge b (2/5) with hu|hu
    · exact Or.inr fun he => distinct (fun h' => h'.2.2.ne he.symm) ⟨hu,he.ge⟩
    exact Or.inl hu
  rintro ⟨hp,h⟩
  obtain ⟨u,v,w,hm⟩ := phase_mixed_exists hb ha
  refine ⟨(u,v,w),hm,?_⟩
  rintro ⟨x,y,z⟩ hn
  by_cases he : a < firstScale b ∨ 2/5 ≤ b
  · obtain ⟨rfl,rfl,rfl⟩ := (phase_mixed_equal hb ha he).mp hm
    obtain ⟨rfl,rfl,rfl⟩ := (phase_mixed_equal hb ha he).mp hn
    rfl
  push Not at he
  have hq : firstScale b < a := he.1.lt_of_ne (h.resolve_left he.2.not_ge).symm
  have hb' : b ∈ Set.Ioo (0:ℝ) (2/5) := ⟨hp,he.2⟩
  obtain ⟨rfl,rfl,rfl⟩ := (phase_mixed_iff hb' rfl hq).mp hm
  obtain ⟨rfl,rfl,rfl⟩ := (phase_mixed_iff hb' rfl hq).mp hn
  rfl

/-! Mixtures of the equal and opposite jumps at the reference coupling.
The conversion factor applies to the normalized quotients. -/

def referenceTest (s t x y : ℝ) :=
  (1+(4:ℝ)/17)/3*(phaseEnergy s t x y / phaseDen (4/17) x y)

def referencePair (p s t : ℝ) :=
  p*referenceTest s t 1 1 + (1-p)*referenceTest s t 1 (-1)

def referenceOffset (p : ℝ) := (34*p-13)/(13+8*p)

def referenceEnvelope (p : ℝ) := 7/4-3*(13-20*p)^2/(52*(13+8*p))

theorem reference_pair_coefficients (p s t : ℝ) :
    referencePair p s t = 7/17*(17*p/26 * phaseEnergy s t 1 1 +
      17*(1-p)/42 * phaseEnergy s t 1 (-1)) := by
  unfold referencePair referenceTest phaseDen
  ring

theorem reference_mass_data {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 < 13+8*p ∧ |referenceOffset p| ≤ 1 ∧
      referenceOffset p = (17*p/26-17*(1-p)/42)/(17*p/26+17*(1-p)/42) := by
  have hd : 0 < 13+8*p := by linarith only [hp.1]
  have ha : 0 < 17*p/26+17*(1-p)/42 := by linarith only [hp.1]
  unfold referenceOffset
  refine ⟨hd,abs_le.mpr ⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_⟩,?_⟩
  · linarith only [hp.1]
  · linarith only [hp.2]
  · exact (div_eq_div_iff hd.ne' ha.ne').mpr (by ring)

theorem reference_envelope_square {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (s t : ℝ) :
    referencePair p s t - referenceEnvelope p =
      (13+8*p)/78*((s-referenceOffset p)^2+(t-referenceOffset p)^2) := by
  have hd := (reference_mass_data hp).1
  rw [reference_pair_coefficients]
  unfold referenceEnvelope referenceOffset phaseEnergy
  generalize he : 13+8*p = d at hd ⊢
  field_simp
  rw [← he]
  ring

theorem reference_pair_optimum {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    IsLeast {c | ∃ s t, phaseAdmissible 1 s t ∧ referencePair p s t = c}
        (referenceEnvelope p) ∧
      ∀ s t : ℝ, referencePair p s t = referenceEnvelope p ↔
        s = referenceOffset p ∧ t = referenceOffset p := by
  obtain ⟨hd,hw,_⟩ := reference_mass_data hp
  have hk := div_pos hd (show (0:ℝ) < 78 by norm_num)
  have ht (s t : ℝ) (hs : s = referenceOffset p) (ht : t = referenceOffset p) :
      referencePair p s t = referenceEnvelope p := by
    rw [← sub_eq_zero,reference_envelope_square hp,hs,ht]
    ring
  refine ⟨⟨⟨_,_,⟨hw,hw⟩,ht _ _ rfl rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨s,t,_,rfl⟩
    rw [← sub_nonneg,reference_envelope_square hp]
    exact mul_nonneg hk.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro s t
    refine ⟨fun he => ?_,fun h => ht _ _ h.1 h.2⟩
    rw [← sub_eq_zero,reference_envelope_square hp] at he
    have he' := (mul_eq_zero.mp he).resolve_left hk.ne'
    constructor
    · by_contra hn
      linarith only [he',sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (t-referenceOffset p)]
    · by_contra hn
      linarith only [he',sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (s-referenceOffset p)]

theorem reference_envelope_max {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    referenceEnvelope p ≤ 7/4 ∧ (referenceEnvelope p = 7/4 ↔ p = 13/20) := by
  have hd := mul_pos (show (0:ℝ) < 52 by norm_num) (reference_mass_data hp).1
  unfold referenceEnvelope
  refine ⟨sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hd.le),?_⟩
  constructor
  · intro h
    by_contra hn
    have hp' := div_pos (mul_pos (show (0:ℝ) < 3 by norm_num)
      (sq_pos_of_ne_zero (show 13-20*p ≠ 0 by exact fun h => hn (by linarith only [h])))) hd
    linarith only [h,hp']
  · rintro rfl
    norm_num

theorem reference_envelope_values :
    referenceOffset 0 = -1 ∧ referenceEnvelope 0 = 1 ∧
    referenceOffset 1 = 1 ∧ referenceEnvelope 1 = 21/13 ∧
    referenceOffset (13/20) = 1/2 ∧ referenceEnvelope (13/20) = 7/4 := by
  norm_num [referenceOffset,referenceEnvelope]

theorem reference_pair_maximin :
    IsGreatest {c | ∃ p ∈ Set.Icc (0:ℝ) 1,
      IsLeast {q | ∃ s t, phaseAdmissible 1 s t ∧ referencePair p s t = q} c} (7/4) := by
  have hp : (13:ℝ)/20 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  constructor
  · exact ⟨13/20,hp,((reference_envelope_max hp).2.mpr rfl) ▸ (reference_pair_optimum hp).1⟩
  · rintro _ ⟨p,hp',hc⟩
    exact (hc.unique (reference_pair_optimum hp').1).trans_le (reference_envelope_max hp').1

theorem reference_pair_moment (s t : ℝ) :
    phaseMass (4/17) (1/2) = 13/20 ∧
    referencePair (13/20) s t = 7/17 * phaseMean (17/30) (17/30) (17/60) s t := by
  have hz : (1:ℝ)/2 = firstScale (4/17) := by
    have hs : Real.sqrt (1-4*(4/17)^2) = 15/17 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [firstScale,ite_eq_left (by norm_num),hs]
    norm_num
  have hm : phaseMass (4/17) (1/2) = 13/20 := by norm_num [phaseMass,phaseDiagonal]
  have he := phase_mixed_pair (by norm_num) hz s t
  have hd : phaseDiagonal (4/17) (1/2) = 17/30 := by norm_num [phaseDiagonal]
  dsimp only at he
  rw [hm,hd,show (1:ℝ)/2*(17/30) = 17/60 by norm_num] at he
  refine ⟨hm,?_⟩
  rw [he]
  unfold referencePair referenceTest
  ring

theorem reference_test_offset (s t x y : ℝ) :
    referenceTest (4*s-2) (4*t-2) x y = windowRatio s t x y := by
  have ha : phaseEnergy (4*s-2) (4*t-2) x y = 16*diagCost s t x y := by
    rw [diagCost_formula]
    unfold phaseEnergy
    ring
  have hd : phaseDen (4/17) x y = 112/17 * jointMin x y := by
    unfold phaseDen jointMin
    ring
  rw [referenceTest,ha,hd,windowRatio]
  ring

theorem reference_single_optimum {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) :
    IsLeast {q | ∃ s t, phaseAdmissible 1 s t ∧ referenceTest s t x y = q}
      (rayMinimum (1/4) x y) := by
  have he (u : ℝ) : inWindow (1/4) u ↔ |4*u-2| ≤ 1 := by
    rw [window_iff,show (4:ℝ)*(1/4) = 1 by norm_num]
  obtain ⟨⟨s,t,hs,ht,hu⟩,hl⟩ := ray_value (h:=1/4) (by norm_num) hn
  constructor
  · refine ⟨_,_,⟨(he s).mp hs,(he t).mp ht⟩,?_⟩
    rw [reference_test_offset]
    exact hu.symm
  · rintro _ ⟨u,v,⟨ha,hb⟩,rfl⟩
    have hs' : 4*((u+2)/4)-2 = u := by ring
    have ht' : 4*((v+2)/4)-2 = v := by ring
    refine hl ⟨(u+2)/4,(v+2)/4,(he _).mpr ?_,(he _).mpr ?_,?_⟩
    · rwa [hs']
    · rwa [ht']
    · rw [← reference_test_offset,hs',ht']

theorem reference_single_maximin :
    IsGreatest {c | ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧
      IsLeast {q | ∃ s t, phaseAdmissible 1 s t ∧ referenceTest s t x y = q} c}
      (28/17) := by
  have hf := max_of_ray_minima (h:=1/4) (by norm_num)
  rw [(saturation_threshold (by norm_num)).1.mpr (by norm_num)] at hf
  constructor
  · obtain ⟨x,y,hn,he⟩ := hf.1
    exact ⟨x,y,hn,he.symm ▸ reference_single_optimum hn⟩
  · rintro _ ⟨x,y,hn,hl⟩
    exact hf.2 ⟨x,y,hn,hl.unique (reference_single_optimum hn)⟩

theorem reference_envelope_comparison {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (28/17 < referenceEnvelope p ↔ 51*(13-20*p)^2 < 91*(13+8*p)) ∧
    (referenceEnvelope p = 28/17 ↔ 51*(13-20*p)^2 = 91*(13+8*p)) := by
  have hd := mul_pos (show (0:ℝ) < 52 by norm_num) (reference_mass_data hp).1
  unfold referenceEnvelope
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith only [h]
  · have hs (t : ℝ) : 7/4-t = 28/17 ↔ t = 7/4-28/17 := by
      constructor <;> intro h <;> linarith only [h]
    rw [hs,div_eq_iff hd.ne']
    constructor <;> intro h <;> linarith only [h]

theorem reference_diagonal_plot (u : ℝ) :
    referenceTest u u 1 1 = 7/13*(3+(1-u)^2) ∧
    referenceTest u u 1 (-1) = (3+(1+u)^2)/3 ∧
    referencePair (13/20) u u = 7/4+7/15*(u-1/2)^2 := by
  unfold referencePair referenceTest phaseEnergy phaseDen
  refine ⟨?_,?_,?_⟩ <;> ring

theorem reference_envelope_plot {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let A := 7*p/13
    let B := (1-p)/3
    referenceOffset p = (A-B)/(A+B) ∧
      referenceEnvelope p = 3*(A+B)+4*A*B/(A+B) ∧
      referenceEnvelope p = 7/4-(A+B)*(referenceOffset p-1/2)^2 := by
  dsimp only
  have hd := (reference_mass_data hp).1
  rw [show 7*p/13 + (1-p)/3 = (13+8*p)/39 by ring]
  unfold referenceOffset referenceEnvelope
  generalize he : 13+8*p = d at hd ⊢
  refine ⟨?_,?_,?_⟩ <;> field_simp
  · ring
  · rw [← he]
    ring
  · rw [← he]
    ring

theorem reference_envelope_interval {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (28/17 < referenceEnvelope p ↔ p ∈ Set.Ioo (13/34:ℝ) (143/150)) ∧
    (referenceEnvelope p = 28/17 ↔ p = 13/34 ∨ p = 143/150) := by
  rw [(reference_envelope_comparison hp).1,(reference_envelope_comparison hp).2]
  have he : 51*(13-20*p)^2 - 91*(13+8*p) = 4*(34*p-13)*(150*p-143) := by ring
  rw [← sub_neg,← sub_eq_zero,he]
  constructor
  · constructor
    · intro h
      rcases mul_neg_iff.mp h with h|h
      · exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
      · linarith only [h.1,h.2]
    · intro h
      exact mul_neg_of_pos_of_neg (by linarith only [h.1]) (by linarith only [h.2])
  · rw [mul_eq_zero]
    constructor
    · rintro (h|h)
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [h])
    · rintro (rfl|rfl) <;> norm_num

/-! Best linear growth constant for a displaced fixed diagonal pair. -/

def phaseDistance (z s t : ℝ) := max |s-z| |t-z|
def growthSlope (b z : ℝ) := 2*z*(1-z^2)/phaseDen b z 1
def growthTilt (b z : ℝ) := 1-2*z^2-growthSlope b z*(z-b)

theorem growth_parameters {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (hz : z = firstScale b) :
    z ∈ Set.Ioo (0:ℝ) 1 ∧ b < z ∧
    growthSlope b z * phaseDen b z 1 = 2*z*(1-z^2) ∧
    0 < growthSlope b z ∧ growthSlope b z < 2*z ∧ |growthTilt b z| < 1 := by
  have hi : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb.1.le,hb.2.trans (by norm_num)⟩
  obtain ⟨_,hl,he⟩ := first_small hb.1.le hb.2
  rw [← hz] at hl he
  unfold phaseSwitch at he
  have hm : b < z := by linarith [hb.1,mul_nonneg hb.1.le (sq_nonneg z)]
  have hp := hb.1.trans hm
  have hh : 0 < 1-z^2 := by nlinarith
  have hd := phase_den_pos (x:=z) (y:=1) hi (Or.inr one_ne_zero)
  have hw : growthSlope b z * phaseDen b z 1 = 2*z*(1-z^2) := div_mul_cancel₀ _ hd.ne'
  have hv : 0 < growthSlope b z := div_pos (by positivity) hd
  have hg : growthSlope b z < 2*z := by
    apply lt_of_mul_lt_mul_right _ hd.le
    rw [hw]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    unfold phaseDen
    nlinarith
  refine ⟨⟨hp,hl⟩,hm,hw,hv,hg,abs_lt.mpr ⟨?_,?_⟩⟩
  · apply lt_of_mul_lt_mul_right _ hd.le
    have hx : 0 < 1-b*z := by nlinarith
    unfold growthTilt phaseDen
    unfold phaseDen at hw
    linarith only [mul_pos hh hx,congrArg (fun x => (z-b)*x) hw]
  unfold growthTilt
  nlinarith

theorem growth_component {b z s t c : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (hc : phaseBound b s t c) :
    4+z^2+growthSlope b z*|s-z| ≤ c ∧
    (s ≠ z → 4+z^2+growthSlope b z*|s-z| < c) := by
  obtain ⟨⟨hp,_⟩,_,hw,_,hg,_⟩ := growth_parameters hb hz
  have he := (first_small hb.1.le hb.2).2.2
  rw [← hz,phaseSwitch,sub_eq_zero] at he
  have hx := hc 1 0
  unfold phaseEnergy phaseDen at hx
  rcases lt_trichotomy s z with h|h|h
  · have hd := phase_den_pos (x:=z) (y:=1)
      (show b ∈ Set.Ico (0:ℝ) 1 from ⟨hb.1.le,hb.2.trans (by norm_num)⟩) (Or.inr one_ne_zero)
    suffices hv : 4+z^2+growthSlope b z*|s-z| < c from ⟨hv.le,fun _ => hv⟩
    rw [abs_of_neg (sub_neg.mpr h)]
    apply lt_of_mul_lt_mul_right _ hd.le
    have ht := hc z 1
    unfold phaseEnergy phaseDen at ht
    unfold phaseDen at hw ⊢
    linarith only [ht,congrArg (fun u => 2*z*u) he,congrArg (fun u => (z-s)*u) hw,
      sq_nonneg (t-z),sq_pos_of_pos (mul_pos hp (sub_pos.mpr h))]
  · subst s
    simp only [sub_self,abs_zero,mul_zero,add_zero,ne_eq,not_true_eq_false,false_implies,and_true]
    linarith only [hx]
  rw [abs_of_pos (sub_pos.mpr h)]
  have h₁ : 4+z^2+growthSlope b z*(s-z) < c := by
    linarith only [hx,mul_pos (sub_pos.mpr hg) (sub_pos.mpr h),sq_nonneg (s-z)]
  exact ⟨h₁.le,fun _ => h₁⟩

theorem growth_lower {b z s t c : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (hc : phaseBound b s t c) :
    4+z^2+growthSlope b z*phaseDistance z s t ≤ c ∧
    (0 < phaseDistance z s t → 4+z^2+growthSlope b z*phaseDistance z s t < c) := by
  have h' : phaseBound b t s c := by
    intro x y
    have h := hc y x
    unfold phaseEnergy phaseDen at h ⊢
    linarith only [h]
  unfold phaseDistance
  rcases le_total |s-z| |t-z| with h|h
  · rw [max_eq_right h]
    have ht := growth_component hb hz h'
    exact ⟨ht.1,fun hd => ht.2 (sub_ne_zero.mp (abs_pos.mp hd))⟩
  rw [max_eq_left h]
  have hs := growth_component hb hz hc
  exact ⟨hs.1,fun hd => hs.2 (sub_ne_zero.mp (abs_pos.mp hd))⟩

theorem growth_square {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (d x y : ℝ) :
    phaseEnergy (z-d) (z+growthTilt b z*d) x y -
      (4+z^2+growthSlope b z*d)*phaseDen b x y =
    -(2*z+growthSlope b z)*d*(x-z*y)^2+d^2*(x^2+(growthTilt b z)^2*y^2) := by
  have hw := (growth_parameters hb hz).2.2.1
  have he := (first_small hb.1.le hb.2).2.2
  rw [← hz,phaseSwitch,sub_eq_zero] at he
  unfold phaseEnergy phaseDen growthTilt
  unfold phaseDen at hw
  linear_combination 2*x*y*he - d*y^2*hw

theorem growth_ray {b z a d : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (hz : z = firstScale b)
    (hd : 0 ≤ d) (ha : d ≤ a-z) :
    phaseAdmissible a (z-d) (z+growthTilt b z*d) ∧
    phaseDistance z (z-d) (z+growthTilt b z*d) = d ∧
    phaseBound b (z-d) (z+growthTilt b z*d) (4+z^2+growthSlope b z*d+d^2/(1-b)) := by
  obtain ⟨⟨hp,_⟩,_,_,hl,_,he⟩ := growth_parameters hb hz
  have ht : |growthTilt b z*d| ≤ d := by
    rw [abs_mul,abs_of_nonneg hd]
    exact mul_le_of_le_one_left hd he.le
  refine ⟨⟨abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩⟩,?_,?_⟩
  · rw [phaseDistance,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hd,
      max_eq_left ht]
  intro x y
  have hw : 0 < 1-b := by linarith [hb.2]
  have hf : 0 ≤ 1-growthTilt b z^2 := by nlinarith [(abs_lt.mp he).1,(abs_lt.mp he).2]
  have hv : (1-b)*(x^2+(growthTilt b z)^2*y^2) ≤ phaseDen b x y := by
    unfold phaseDen
    linarith only [mul_nonneg hb.1.le (sq_nonneg (x-y)),
      mul_nonneg (mul_nonneg hw.le hf) (sq_nonneg y)]
  have hx : d^2*(x^2+(growthTilt b z)^2*y^2) ≤ d^2/(1-b)*phaseDen b x y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hw]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg d)]
  linarith only [hx,growth_square hb hz d x y,
    mul_nonneg (mul_nonneg (show 0 ≤ 2*z+growthSlope b z by linarith) hd) (sq_nonneg (x-z*y))]

def growthConstants {τ : ℝ} (hτ : 16 < τ) (a : ℝ) : Set ℝ :=
  {k | ∀ s t c, phaseAdmissible a s t → IsGreatest (phaseSpectrum hτ s t) c →
    (1+primalCoupling τ)/3*phaseFixed (primalCoupling τ) a +
      k*phaseDistance (firstScale (primalCoupling τ)) s t ≤ c}

theorem growth_spectral_sharp {τ a : ℝ} (hτ : 16 < τ) (hu : 56/3 < τ)
    (ha : firstScale (primalCoupling τ) < a) :
    IsGreatest (growthConstants hτ a)
      ((1+primalCoupling τ)/3*growthSlope (primalCoupling τ) (firstScale (primalCoupling τ))) := by
  let b := primalCoupling τ
  let z := firstScale b
  let m := (1+b)/3
  have hb : b ∈ Set.Ioo (0:ℝ) (2/5) :=
    ⟨(primalCoupling_range hτ).1,(primalCoupling_two_fifths hτ).1.mpr hu⟩
  have hp : 0 < m := primal_scale_positive hτ
  have hm : 0 < 1-b := by linarith [hb.2]
  have he : phaseFixed b a = 4+z^2 := (phase_open_data hb.1 hb.2 ha).2.2
  constructor
  · intro s t c _ hc
    obtain ⟨v,hv,hv'⟩ := (phase_spectrum hτ s t).2
    have hg := (growth_lower hb rfl (show phaseBound b s t v from hv'.1)).1
    change m*phaseFixed b a+m*growthSlope b z*phaseDistance z s t ≤ c
    rw [hc.unique hv,he]
    exact (by simpa only [z,m,b,mul_add,mul_assoc] using mul_le_mul_of_nonneg_left hg hp.le)
  intro k hk
  by_contra! h
  have hn : 0 < k-m*growthSlope b z := sub_pos.mpr h
  let d := min (a-z) ((k-m*growthSlope b z)*(1-b)/m)/2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr ha) (div_pos (mul_pos hn hm) hp))
  have ht : d ≤ a-z := (half_le_self (by exact le_of_lt (lt_min (sub_pos.mpr ha)
    (div_pos (mul_pos hn hm) hp)))).trans (min_le_left _ _)
  have hs : d < (k-m*growthSlope b z)*(1-b)/m := by
    have hh : 2*d ≤ (k-m*growthSlope b z)*(1-b)/m := by
      unfold d
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact min_le_right _ _
    linarith
  obtain ⟨h₀,h₁,h₂⟩ := growth_ray hb rfl hd.le ht
  obtain ⟨v,hv,hv'⟩ := (phase_spectrum hτ (z-d) (z+growthTilt b z*d)).2
  have hh := (hk _ _ _ h₀ hv).trans (mul_le_mul_of_nonneg_left (hv'.2 h₂) hp.le)
  change m*phaseFixed b a+k*phaseDistance z (z-d) (z+growthTilt b z*d) ≤
    m*(4+z^2+growthSlope b z*d+d^2/(1-b)) at hh
  rw [h₁,he] at hh
  have hf : m*(d^2/(1-b)) < (k-m*growthSlope b z)*d := by
    rw [← mul_div_assoc,div_lt_iff₀ hm]
    linarith only [mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mp hs) hd]
  linarith only [hh,hf]

theorem growth_reference :
    growthSlope (4/17) (1/2) = 17/23 ∧ growthTilt (4/17) (1/2) = 7/23 ∧
    IsGreatest (growthConstants (τ:=28) (by norm_num) 1) (7/23) := by
  have he : firstScale (primalCoupling 28) = 1/2 := by
    rw [primalCoupling_anchors.1]
    linarith only [phase_reference.1]
  have ht := growth_spectral_sharp (τ:=28) (a:=1) (by norm_num) (by norm_num) (by rw [he]; norm_num)
  rw [he,primalCoupling_anchors.1] at ht
  norm_num [growthSlope,growthTilt,phaseDen] at ht ⊢
  exact ht

theorem phase_at_first {b r : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) (hu : b < 2/5)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    phaseMaxAt b (firstScale b) r ↔ firstScale b ≤ r := by
  obtain ⟨ha,hl,he⟩ := first_small hb.1 hu
  obtain ⟨v,hv⟩ := phase_peak_exists hb (firstScale b)
  have hf := phase_no_gain hb ha hv (Or.inl le_rfl)
  rw [phaseFixed,phaseChoice,min_self,phase_balanced hb.2 he] at hf
  have hg := congrArg (fun x => 2*r*x) he
  unfold phaseSwitch at hg
  constructor
  · rintro ⟨_,w,hw,h⟩
    by_contra! hn
    rw [phase_peak_unique hb hw hv,hf,(phase_arcs hl.le hr).1 hn.le,phaseDen] at h
    linarith only [hg,h,sq_pos_of_pos (sub_pos.mpr hn)]
  intro h
  refine ⟨hr,v,hv,?_⟩
  rw [hf,(phase_arcs hl.le hr).2 h,phaseDen]
  linarith only [hg]

theorem phase_fitted_drop {b a d v w : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1)
    (ha : 0 ≤ a) (had : a < d) (hv : phasePeak b a v) (hw : phasePeak b d w) :
    w < v ↔ a < lastScale b := by
  have hd := ha.trans had.le
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (((phase_saturation_iff hb ha hv).mpr hn).le.trans (phase_floor hb hd hw))
  intro h
  rcases lt_or_ge d (lastScale b) with ht|ht
  · obtain ⟨r,hr,he⟩ := hw.2
    have hp : 0 < r := by
      by_contra! hn
      rw [hn.antisymm hr.1,phase_axis hd,phaseDen] at he
      have hf := phase_floor hb hd hw
      have hg : w = phaseLimit b := le_antisymm
        (le_trans (by linarith only [he] : w ≤ 4) (le_max_left _ _)) hf
      exact ht.not_ge ((phase_saturation_iff hb hd hw).mp hg)
    apply lt_of_mul_lt_mul_right _ (phase_one_pos hb r).le
    rw [← he]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right
      (fitting_strict had (ht.trans_le (min_le_right _ _)) hp hr.2) (by norm_num : (0:ℝ) < 7))
      (hv.1 _ hr)
  rw [(phase_saturation_iff hb hd hw).mpr ht]
  exact lt_of_le_of_ne (phase_floor hb ha hv) (fun e => h.not_ge ((phase_saturation_iff hb ha hv).mp e.symm))

theorem phase_first_before_last {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) :
    firstScale b < lastScale b := by
  obtain ⟨_,h,_⟩ := first_small hb.1.le hb.2
  refine lt_min ?_ h
  have hp : 0 < 1-4*b^2 := by nlinarith [hb.1,hb.2]
  have hs := Real.sqrt_pos.mpr hp
  rw [firstScale,ite_eq_left hb.2,div_lt_iff₀ (by positivity)]
  nlinarith [hb.1]

theorem phase_gap_peak {b a v : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5)) (ha : 0 ≤ a)
    (hv : phasePeak b a v) :
    phaseFixed b a - v ≤ 4+(firstScale b)^2 - phaseLimit b ∧
    (phaseFixed b a - v = 4+(firstScale b)^2 - phaseLimit b ↔ lastScale b ≤ a) := by
  have hi : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb.1.le,hb.2.trans (by norm_num)⟩
  have hm := phase_first_before_last hb
  rcases le_or_gt a (firstScale b) with h|h
  · have hl := (first_small hb.1.le hb.2).1.trans hm.le
    obtain ⟨w,hw⟩ := phase_peak_exists hi (lastScale b)
    have he := (phase_open_iff hi hl hw).mpr ⟨hb.1,hb.2,hm⟩
    rw [(phase_saturation_iff hi hl hw).mpr le_rfl,(phase_open_data hb.1 hb.2 hm).2.2] at he
    rw [phase_no_gain hi ha hv (Or.inl h),sub_self]
    exact ⟨(sub_pos.mpr he).le,iff_of_false (sub_pos.mpr he).ne (h.trans_lt hm).not_ge⟩
  rw [(phase_open_data hb.1 hb.2 h).2.2]
  exact ⟨sub_le_sub_left (phase_floor hi ha hv) _,sub_right_inj.trans (phase_saturation_iff hi ha hv)⟩

theorem phase_physical_extrema {τ a v : ℝ} (hτ : 16 < τ) (ha : 0 ≤ a)
    (hv : phasePeak (primalCoupling τ) a v) :
    let b := primalCoupling τ
    let m := (1+b)/3
    let u := phaseChoice b a
    ∃ k, IsLeast (phaseSpectrum hτ u u) 1 ∧ IsGreatest (phaseSpectrum hτ u u) k ∧
      IsGreatest (phaseTests b a) v ∧
      k/(m*v) ≤ 8-4*Real.sqrt 3 ∧
      (k/(m*v) = 8-4*Real.sqrt 3 ↔ τ = 80/3 ∧ 1 ≤ a) ∧
      k-m*v ≤ 5*(4-2*Real.sqrt 3)^2/12 ∧
      (k-m*v = 5*(4-2*Real.sqrt 3)^2/12 ↔ τ = 80/3 ∧ 1 ≤ a) := by
  intro b m u
  obtain ⟨hl,hu⟩ := primalCoupling_range hτ
  have hb : b ∈ Set.Ico (0:ℝ) 1 := ⟨hl.le,hu.trans (by norm_num)⟩
  obtain ⟨h₁,h₂,_⟩ := phase_best_spectrum hτ ha
  refine ⟨m*phaseFixed b a,h₁,h₂,phase_peak_greatest hb ha hv,?_⟩
  have he : b = 1/4 ↔ τ = 80/3 := (primalCoupling_quarter hτ).2.1
  rw [mul_div_mul_left _ _ (show m ≠ 0 from (primal_scale_positive hτ).ne'),← mul_sub,← he]
  exact phase_two_sharp_bounds hb ha hv

/-! Largest physical growth slope on the reference family. -/

def physicalSlope (z : ℝ) := (1+physicalParameter z)/3*growthSlope (physicalParameter z) z
def slopeNumerator (z : ℝ) := -z^5-2*z^4-3*z^3+2*z^2+4*z
def slopeDenominator (z : ℝ) := z^4+z^2+4
def slopePolynomial (z : ℝ) := z^8+8*z^5+35*z^4+32*z^3+40*z^2-16*z-16

theorem slope_denominator_pos (z : ℝ) : 0 < slopeDenominator z := by
  unfold slopeDenominator
  positivity

theorem physical_slope_formula (z : ℝ) :
    physicalSlope z = 2*slopeNumerator z/(3*slopeDenominator z) := by
  have hd : 0 < 4+z^2 := by positivity
  have hs := slope_denominator_pos z
  have he : phaseDen (physicalParameter z) z 1 = slopeDenominator z/(4+z^2) := by
    unfold phaseDen physicalParameter slopeDenominator
    field_simp
    ring
  rw [physicalSlope,growthSlope,he]
  unfold physicalParameter
  field_simp
  unfold slopeNumerator
  ring

theorem slope_polynomial_order {u v : ℝ} (hu : 0 ≤ u) (h : u < v) :
    v*slopePolynomial u < u*slopePolynomial v := by
  have hv := hu.trans h.le
  have hm := mul_nonneg hu hv
  have h1 := mul_le_mul_of_nonneg_left h.le hm
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h.le 2) hm
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h.le 3) hm
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h.le 4) hm
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h.le 7) hm
  unfold slopePolynomial
  linarith only [h,h1,h2,h3,h4,h7]

theorem slope_polynomial_strict :
    StrictMonoOn (fun z => slopePolynomial z/z) (Set.Ioi (0:ℝ)) := by
  intro u hu v hv h
  apply (div_lt_div_iff₀ hu hv).mpr
  linarith only [slope_polynomial_order (show 0 < u from hu).le h]

theorem slope_root :
    ∃ z ∈ Set.Ioo (59117/100000:ℝ) (59118/100000), slopePolynomial z = 0 := by
  have hl : slopePolynomial (59117/100000) < 0 := by norm_num [slopePolynomial]
  have hu : 0 < slopePolynomial (59118/100000) := by norm_num [slopePolynomial]
  have hc : Continuous slopePolynomial := by unfold slopePolynomial; fun_prop
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn ⟨hl.le,hu.le⟩
  refine ⟨z,⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩,he⟩
  · intro eq
    exact hl.ne (eq.symm ▸ he)
  · intro eq
    exact hu.ne' (eq ▸ he)

theorem slope_root_signs {z : ℝ} (hz : 0 < z) (he : slopePolynomial z = 0) :
    (∀ x : ℝ, 0 ≤ x → x < z → slopePolynomial x < 0) ∧
    (∀ x : ℝ, z < x → 0 < slopePolynomial x) := by
  constructor
  · intro x hx h
    have hi := slope_polynomial_order hx h
    rw [he,mul_zero] at hi
    exact neg_of_mul_neg_right hi hz.le
  · intro x h
    have hi := slope_polynomial_order hz.le h
    rw [he,mul_zero] at hi
    exact pos_of_mul_pos_right hi hz.le

def slopeRemainder (x z : ℝ) :=
  x^3*(z^4+z^2+4)+x^2*(z^5+z^2*(4-z)+12*z+8)+x*(z^6+8*z^3+23*z^2+16*z+12)+
  z^7+8*z^4+31*z^3+24*z^2+28*z-8

theorem slope_divided_difference (x z : ℝ) :
    slopeNumerator z*slopeDenominator x - slopeNumerator x*slopeDenominator z =
      (x-z)*(slopePolynomial z+(x-z)*slopeRemainder x z) := by
  unfold slopeNumerator slopeDenominator slopePolynomial slopeRemainder
  ring

theorem slope_remainder_lower {x z : ℝ} (hx : 0 ≤ x) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    28*z-8 ≤ slopeRemainder x z := by
  have h := hz.1
  have ht : 0 ≤ 4-z := by linarith only [hz.2]
  unfold slopeRemainder
  rw [sub_le_sub_iff_right,le_add_iff_nonneg_left]
  positivity

theorem slope_remainder_pos {x z : ℝ} (hx : 0 ≤ x) (hl : 1/3 ≤ z) (hu : z ≤ 1) :
    0 < slopeRemainder x z :=
  lt_of_lt_of_le (by linarith only [hl]) (slope_remainder_lower hx ⟨by linarith only [hl],hu⟩)

theorem slope_small_argument {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1/3) :
    slopePolynomial z < -8 := by
  unfold slopePolynomial
  linarith only [hl,pow_le_pow_left₀ hl hu 2,pow_le_pow_left₀ hl hu 3,
    pow_le_pow_left₀ hl hu 4,pow_le_pow_left₀ hl hu 5,pow_le_pow_left₀ hl hu 8]

theorem physical_slope_gt_iff (x z : ℝ) :
    physicalSlope x < physicalSlope z ↔
      0 < (x-z)*(slopePolynomial z+(x-z)*slopeRemainder x z) := by
  rw [physical_slope_formula,physical_slope_formula,
    div_lt_div_iff₀ (mul_pos (by norm_num) (slope_denominator_pos x))
      (mul_pos (by norm_num) (slope_denominator_pos z)),← slope_divided_difference]
  constructor <;> intro h <;> linarith only [h]

open Filter Topology in
/-- Derivative as a two-sided punctured-neighborhood limit. -/
theorem physical_slope_derivative (z : ℝ) :
    Tendsto (fun x => (physicalSlope x-physicalSlope z)/(x-z)) (𝓝[≠] z)
      (𝓝 (-2*slopePolynomial z/(3*(slopeDenominator z)^2))) := by
  let f (x : ℝ) := -2*(slopePolynomial z+(x-z)*slopeRemainder x z) /
    (3*slopeDenominator x*slopeDenominator z)
  have hden := slope_denominator_pos z
  have hc : ContinuousAt f z := by
    have hc1 : ContinuousAt (fun x : ℝ =>
        -2*(slopePolynomial z+(x-z)*slopeRemainder x z)) z := by
      unfold slopeRemainder
      fun_prop
    have hc2 : ContinuousAt (fun x : ℝ => 3*slopeDenominator x*slopeDenominator z) z := by
      unfold slopeDenominator
      fun_prop
    exact hc1.div hc2 (mul_pos (mul_pos (show (0:ℝ) < 3 by norm_num) hden) hden).ne'
  have he : f z = -2*slopePolynomial z/(3*(slopeDenominator z)^2) := by
    unfold f
    ring
  rw [← he]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x-z ≠ 0 := sub_ne_zero.mpr (show x ≠ z from hx)
  have hd := slope_denominator_pos x
  unfold f
  rw [physical_slope_formula,physical_slope_formula]
  field_simp
  linarith only [slope_divided_difference x z]

theorem physical_slope_increasing {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (he : slopePolynomial r = 0) :
    StrictMonoOn physicalSlope (Set.Icc (0:ℝ) r) := by
  intro x hx z hz h
  have hu := hz.2.trans hr.2
  have hn : slopePolynomial z ≤ 0 := by
    rcases hz.2.eq_or_lt with e|e
    · rw [e,he]
    · exact ((slope_root_signs hr.1 he).1 z hz.1 e).le
  apply (physical_slope_gt_iff x z).mpr
  apply mul_pos_of_neg_of_neg
  · exact sub_neg.mpr h
  · rcases le_or_gt (1/3) z with hl|hl
    · exact add_neg_of_nonpos_of_neg hn (mul_neg_of_neg_of_pos (sub_neg.mpr h)
        (slope_remainder_pos hx.1 hl hu))
    have h1 : -8 ≤ slopeRemainder x z := by
      linarith only [slope_remainder_lower hx.1 ⟨hz.1,hu⟩,hz.1]
    have h2 := mul_le_mul_of_nonpos_left h1 (sub_neg.mpr h).le
    linarith only [h2,slope_small_argument hz.1 hl.le,hx.1,hl]

theorem physical_slope_decreasing {r : ℝ} (hr : r ∈ Set.Ioc (1/3:ℝ) 1)
    (he : slopePolynomial r = 0) :
    StrictAntiOn physicalSlope (Set.Icc r 1) := by
  intro z hz x hx h
  have hl := hr.1.le.trans hz.1
  have hn : 0 ≤ slopePolynomial z := by
    rcases hz.1.eq_or_lt with e|e
    · rw [← e,he]
    · exact ((slope_root_signs (by linarith only [hr.1]) he).2 z e).le
  apply (physical_slope_gt_iff x z).mpr
  exact mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hn
    (mul_pos (sub_pos.mpr h) (slope_remainder_pos (by linarith only [hl,h]) hl hz.2)))

theorem physical_slope_peak :
    ∃ z ∈ Set.Ioo (59117/100000:ℝ) (59118/100000), slopePolynomial z = 0 ∧
      (∀ x : ℝ, 0 < x → (slopePolynomial x = 0 ↔ x = z)) ∧
      IsGreatest (physicalSlope '' Set.Icc (0:ℝ) 1) (physicalSlope z) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, physicalSlope x = physicalSlope z ↔ x = z := by
  obtain ⟨z,hz,he⟩ := slope_root
  have hlo : 1/3 < z := by linarith only [hz.1]
  have hp : 0 < z := by linarith only [hlo]
  have hu : z ≤ 1 := by linarith only [hz.2]
  have hl := physical_slope_increasing ⟨hp,hu⟩ he
  have hr := physical_slope_decreasing ⟨hlo,hu⟩ he
  have hlt (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hn : x ≠ z) :
      physicalSlope x < physicalSlope z := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact hl ⟨hx.1,h.le⟩ ⟨hp.le,le_rfl⟩ h
    · exact hr ⟨le_rfl,hu⟩ ⟨h.le,hx.2⟩ h
  refine ⟨z,hz,he,?_,⟨⟨z,⟨hp.le,hu⟩,rfl⟩,?_⟩,?_⟩
  · intro x hx
    refine ⟨fun h => ?_,fun h => by rw [h,he]⟩
    apply slope_polynomial_strict.injOn hx hp
    simp only [h,he,zero_div]
  · rintro _ ⟨x,hx,rfl⟩
    by_cases hn : x = z
    · rw [hn]
    exact (hlt x hx hn).le
  · intro x hx
    exact ⟨fun h => Classical.byContradiction fun hn => (hlt x hx hn).ne h,fun h => congrArg _ h⟩

theorem physical_peak_bracket {z : ℝ} (hp : 0 < z) (he : slopePolynomial z = 0) :
    z ∈ Set.Ioo (59117777819/100000000000:ℝ) (59117777820/100000000000) := by
  have hl : slopePolynomial (59117777819/100000000000) < 0 := by norm_num [slopePolynomial]
  have hu : 0 < slopePolynomial (59117777820/100000000000) := by norm_num [slopePolynomial]
  constructor
  · by_contra! hn
    rcases hn.eq_or_lt with e|e
    · rw [e] at he
      exact hl.ne he
    · exact hl.not_ge ((slope_root_signs hp he).2 _ e).le
  · by_contra! hn
    rcases hn.eq_or_lt with e|e
    · rw [← e] at he
      exact hu.ne' he
    · exact hu.not_ge ((slope_root_signs hp he).1 _ (by norm_num) e).le

theorem physical_peak_values {z : ℝ} (hp : 0 < z) (he : slopePolynomial z = 0) :
    physicalParameter z ∈ Set.Ioo (2718376727/10000000000:ℝ) (2718376729/10000000000) ∧
    physicalSlope z ∈ Set.Ioo (3171639433/10000000000:ℝ) (3171639435/10000000000) := by
  obtain ⟨hl,hu⟩ := physical_peak_bracket hp he
  have lo := fun n : ℕ => pow_le_pow_left₀ (by norm_num) hl.le n
  have hi := fun n : ℕ => pow_le_pow_left₀ hp.le hu.le n
  constructor
  · have hd : 0 < 4+z^2 := by positivity
    unfold physicalParameter
    rw [Set.mem_Ioo,lt_div_iff₀ hd,div_lt_iff₀ hd]
    constructor <;> linarith only [hl,hu,lo 2,hi 2]
  · have hd := mul_pos (by norm_num : (0:ℝ) < 3) (slope_denominator_pos z)
    rw [Set.mem_Ioo,physical_slope_formula,lt_div_iff₀ hd,div_lt_iff₀ hd]
    unfold slopeNumerator slopeDenominator
    constructor <;> linarith only [hl,hu,lo 2,hi 2,lo 3,hi 3,lo 4,hi 4,lo 5,hi 5]

/-! A second coefficient with the linear term held fixed. -/

def growthCurvature (b z : ℝ) := z^2 / phaseDen b z 1

def growthStep (b z : ℝ) := -growthTilt b z * phaseDen b z 1 / (z*(1-b*z))

theorem growth_curvature_data {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) :
    0 < phaseDen b z 1 ∧ growthCurvature b z ∈ Set.Ioo (0:ℝ) 1 ∧
      growthCurvature b z * phaseDen b z 1 = z^2 ∧ 0 < 1-b*z := by
  obtain ⟨⟨hp,hu⟩,_⟩ := growth_parameters hb hz
  have hm : b*z < 2/5 := (mul_lt_of_lt_one_right hb.1 hu).trans hb.2
  have hs : z^2 < phaseDen b z 1 := by unfold phaseDen; linarith only [hm]
  have hd := (sq_pos_of_pos hp).trans hs
  exact ⟨hd,⟨div_pos (sq_pos_of_pos hp) hd,(div_lt_one hd).mpr hs⟩,
    div_mul_cancel₀ _ hd.ne',by linarith only [hm]⟩

theorem growth_curvature_component {b z s t c : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (hc : phaseBound b s t c) :
    4+z^2+growthSlope b z*|s-z|+growthCurvature b z*|s-z|^2 ≤ c := by
  obtain ⟨_,_,hw,_,hg,_⟩ := growth_parameters hb hz
  obtain ⟨hd,⟨_,hu⟩,hk,_⟩ := growth_curvature_data hb hz
  rcases le_total s z with hs|hs
  · have he := (first_small hb.1.le hb.2).2.2
    rw [← hz,phaseSwitch,sub_eq_zero] at he
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    apply le_of_mul_le_mul_right _ hd
    have ht := hc z 1
    unfold phaseEnergy phaseDen at ht
    unfold phaseDen at hw hk ⊢
    linarith only [ht,congrArg (fun u => 2*z*u) he,congrArg (fun u => (z-s)*u) hw,
      congrArg (fun u => (s-z)^2*u) hk,sq_nonneg (t-z)]
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  have hx := hc 1 0
  unfold phaseEnergy phaseDen at hx
  linarith only [hx,mul_nonneg (sub_nonneg.mpr hg.le) (sub_nonneg.mpr hs),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg (s-z))]

theorem growth_quadratic {b z s t c : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (hc : phaseBound b s t c) :
    4+z^2+growthSlope b z*phaseDistance z s t+growthCurvature b z*(phaseDistance z s t)^2 ≤ c := by
  unfold phaseDistance
  rcases le_total |s-z| |t-z| with h|h
  · rw [max_eq_right h]
    apply growth_curvature_component (t:=s) hb hz
    intro x y
    have ht := hc y x
    unfold phaseEnergy phaseDen at ht ⊢
    linarith only [ht]
  rw [max_eq_left h]
  exact growth_curvature_component hb hz hc

theorem growth_step_identity {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) :
    growthStep b z * (z*(1-b*z)) = 3*z^2 - 1 - 2*b*z^3 ∧
    (growthSlope b z+growthCurvature b z*growthStep b z)*(1-b*z) = z := by
  obtain ⟨⟨hp,_⟩,_,hw,_⟩ := growth_parameters hb hz
  obtain ⟨hd,_,hk,hn⟩ := growth_curvature_data hb hz
  have he : growthStep b z * (z*(1-b*z)) = 3*z^2 - 1 - 2*b*z^3 := by
    rw [growthStep,div_mul_cancel₀ _ (mul_pos hp hn).ne',growthTilt]
    unfold phaseDen at hw ⊢
    linear_combination (z-b)*hw
  refine ⟨he,?_⟩
  apply mul_right_cancel₀ hd.ne'
  unfold phaseDen at hw hk ⊢
  linear_combination (1-b*z)*hw + (growthStep b z)*(1-b*z)*hk + z*he

theorem growth_step_admissible {b z a : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (ht : growthTilt b z < 0) (ha : z ≤ a) :
    let d := growthStep b z
    0 < d ∧ d < 2*z ∧ phaseAdmissible a (z-d) z ∧ phaseDistance z (z-d) z = d := by
  obtain ⟨⟨hp,hu⟩,_⟩ := growth_parameters hb hz
  obtain ⟨hd,_,_,hn⟩ := growth_curvature_data hb hz
  have h₁ : 0 < growthStep b z := div_pos (mul_pos (neg_pos.mpr ht) hd) (mul_pos hp hn)
  have h₂ : growthStep b z < 2*z := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hp hn).le
    rw [(growth_step_identity hb hz).1]
    linarith only [mul_pos (sub_pos.mpr hu) (show 0 < 1+z by linarith)]
  refine ⟨h₁,h₂,⟨abs_le.mpr ⟨by linarith,by linarith⟩,(abs_of_pos hp).le.trans ha⟩,?_⟩
  unfold phaseDistance
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos h₁,abs_zero,max_eq_left h₁.le]

theorem growth_step_square {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (x y : ℝ) :
    let d := growthStep b z
    (4+z^2+growthSlope b z*d+growthCurvature b z*d^2)*phaseDen b x y -
      phaseEnergy (z-d) z x y = d/(z*(1-b*z))*(x-z*y)^2 := by
  obtain ⟨⟨hp,_⟩,_⟩ := growth_parameters hb hz
  have hn := (growth_curvature_data hb hz).2.2.2
  obtain ⟨he,hf⟩ := growth_step_identity hb hz
  have hg := (first_small hb.1.le hb.2).2.2
  rw [← hz,phaseSwitch,sub_eq_zero] at hg
  let d := growthStep b z
  apply mul_right_cancel₀ (mul_pos hp hn).ne'
  rw [mul_right_comm (_ / _) _ _,div_mul_cancel₀ _ (mul_pos hp hn).ne']
  unfold phaseEnergy phaseDen
  linear_combination z*d*(x^2+y^2-2*b*x*y)*hf - d*x^2*he - 2*x*y*z*(1-b*z)*hg

theorem growth_step_optimal {b z : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (2/5))
    (hz : z = firstScale b) (ht : growthTilt b z < 0) :
    let d := growthStep b z
    IsLeast {c : ℝ | phaseBound b (z-d) z c}
      (4+z^2+growthSlope b z*d+growthCurvature b z*d^2) := by
  obtain ⟨⟨hp,_⟩,_⟩ := growth_parameters hb hz
  have hn := (growth_curvature_data hb hz).2.2.2
  obtain ⟨hd,_,_,he⟩ := growth_step_admissible hb hz ht le_rfl
  constructor
  · intro x y
    rw [← sub_nonneg,growth_step_square hb hz]
    exact mul_nonneg (div_pos hd (mul_pos hp hn)).le (sq_nonneg _)
  intro c hc
  have hl := growth_quadratic hb hz (show phaseBound b (z-growthStep b z) z c from hc)
  rw [he] at hl
  exact hl

def curvatureConstants {τ : ℝ} (hτ : 16 < τ) (a : ℝ) : Set ℝ :=
  let b := primalCoupling τ
  let z := firstScale b
  {k | ∀ s t c, phaseAdmissible a s t → IsGreatest (phaseSpectrum hτ s t) c →
      (1+b)/3*(phaseFixed b a+growthSlope b z*phaseDistance z s t) +
        k*(phaseDistance z s t)^2 ≤ c}

theorem growth_spectral_quadratic {τ a : ℝ} (hτ : 16 < τ) (hu : 56/3 < τ)
    (ha : firstScale (primalCoupling τ) ≤ a) :
    (1+primalCoupling τ)/3*growthCurvature (primalCoupling τ) (firstScale (primalCoupling τ))
      ∈ curvatureConstants hτ a := by
  let b := primalCoupling τ
  let z := firstScale b
  let m := (1+b)/3
  have hb : b ∈ Set.Ioo (0:ℝ) (2/5) :=
    ⟨(primalCoupling_range hτ).1,(primalCoupling_two_fifths hτ).1.mpr hu⟩
  have hp : 0 < m := primal_scale_positive hτ
  have he : phaseFixed b a = 4+z^2 := by
    rw [phaseFixed,phaseChoice,min_eq_right ha]
    exact phase_balanced (by linarith only [hb.2]) (first_small hb.1.le hb.2).2.2
  intro s t c _ hc
  obtain ⟨v,hv,hv'⟩ := (phase_spectrum hτ s t).2
  have hg := growth_quadratic hb rfl (show phaseBound b s t v from hv'.1)
  change m*(phaseFixed b a+growthSlope b z*phaseDistance z s t) +
      m*growthCurvature b z*(phaseDistance z s t)^2 ≤ c
  rw [hc.unique hv,he]
  simpa only [z,m,b,mul_add,mul_assoc] using mul_le_mul_of_nonneg_left hg hp.le

theorem growth_curvature_sharp {τ a : ℝ} (hτ : 16 < τ) (hu : 56/3 < τ)
    (ha : firstScale (primalCoupling τ) ≤ a)
    (ht : growthTilt (primalCoupling τ) (firstScale (primalCoupling τ)) < 0) :
    IsGreatest (curvatureConstants hτ a)
      ((1+primalCoupling τ)/3*growthCurvature (primalCoupling τ) (firstScale (primalCoupling τ))) := by
  let b := primalCoupling τ
  let z := firstScale b
  let m := (1+b)/3
  let d := growthStep b z
  have hb : b ∈ Set.Ioo (0:ℝ) (2/5) :=
    ⟨(primalCoupling_range hτ).1,(primalCoupling_two_fifths hτ).1.mpr hu⟩
  have he : phaseFixed b a = 4+z^2 := by
    rw [phaseFixed,phaseChoice,min_eq_right ha]
    exact phase_balanced (by linarith only [hb.2]) (first_small hb.1.le hb.2).2.2
  refine ⟨growth_spectral_quadratic hτ hu ha,?_⟩
  intro k hk
  obtain ⟨hd,_,h₁,h₂⟩ := growth_step_admissible hb rfl ht ha
  have hs : IsGreatest (phaseSpectrum hτ (z-d) z)
      (m*(4+z^2+growthSlope b z*d+growthCurvature b z*d^2)) :=
    (phase_spectrum_iff hτ _ _ _).mpr (growth_step_optimal hb rfl ht)
  have h := hk _ _ _ h₁ hs
  change m*(phaseFixed b a+growthSlope b z*phaseDistance z (z-d) z) +
      k*(phaseDistance z (z-d) z)^2 ≤ m*(4+z^2+growthSlope b z*d+growthCurvature b z*d^2) at h
  change phaseDistance z (z-d) z = d at h₂
  rw [h₂,he] at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < d from hd))
  change k*d^2 ≤ m*growthCurvature b z*d^2
  linarith only [h]

theorem growth_curvature_example :
    primalCoupling (208/9) = 3/10 ∧ firstScale (3/10) = 2/3 ∧
    growthSlope (3/10) (2/3) = 100/141 ∧ growthTilt (3/10) (2/3) = -7/47 ∧
    growthCurvature (3/10) (2/3) = 20/47 ∧ growthStep (3/10) (2/3) = 7/24 ∧
    phaseDistance (2/3) (3/8) (2/3) = 7/24 := by
  have hz := phase_scale_criterion (b:=3/10) (z:=2/3) (by constructor <;> norm_num)
    (by norm_num) (by constructor <;> norm_num) (by norm_num [phaseSwitch])
  norm_num [primalCoupling,hz,growthStep,growthTilt,growthSlope,growthCurvature,phaseDen,phaseDistance]

theorem growth_curvature_anchor {a : ℝ} (ha : 2/3 ≤ a) :
    let hτ : (16:ℝ) < 208/9 := by norm_num
    IsGreatest (curvatureConstants hτ a) (26/141) ∧
    phaseAdmissible a (3/8) (2/3) ∧
    IsGreatest (phaseSpectrum hτ (3/8) (2/3)) (65/32) ∧
    65/32 - (1+primalCoupling (208/9))/3*phaseFixed (primalCoupling (208/9)) a = 91/864 := by
  obtain ⟨hb,hz,hl,ht,hc,hd,_⟩ := growth_curvature_example
  have he : growthTilt (3/10) (2/3) < 0 := by rw [ht]; norm_num
  have hτ : (16:ℝ) < 208/9 := by norm_num
  have hg := growth_curvature_sharp hτ (by norm_num) (a:=a) (by rw [hb,hz]; exact ha)
    (by rw [hb,hz]; exact he)
  rw [hb,hz,hc] at hg
  norm_num at hg
  have hi : (3/10:ℝ) ∈ Set.Ioo (0:ℝ) (2/5) := by constructor <;> norm_num
  have hm := growth_step_optimal hi hz.symm he
  dsimp only at hm
  rw [hd,hl,hc] at hm
  norm_num at hm
  refine ⟨hg,⟨?_,?_⟩,?_,?_⟩
  · rw [abs_of_pos (by norm_num : (0:ℝ) < 3/8)]
    linarith
  · rwa [abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
  · have hs := phase_spectrum_iff hτ (3/8) (2/3) (75/16)
    rw [hb] at hs
    norm_num at hs
    exact hs.mpr hm
  rw [hb,phaseFixed,phaseChoice,hz,min_eq_right ha,equalValue]
  norm_num

/-! The reference coupling has positive tilt. A moving jump gives a sharper second term. -/

theorem reference_curvature_test (d t : ℝ) :
    phaseEnergy (1/2-d) t (1/2+7/23*d) 1 -
      (17/4+17/23*d+12325/36501*d^2)*phaseDen (4/17) (1/2+7/23*d) 1 =
    (t-1/2-7/23*d)^2 + 112*d^3*(10577*d+15318)/19309029 := by
  unfold phaseEnergy phaseDen
  ring

theorem reference_curvature_component {s t v : ℝ} (hv : phaseBound (4/17) s t v)
    {d : ℝ} (hd : 0 < d) (hs : |s-1/2| = d) :
    17/4+17/23*d+12325/36501*d^2 < v := by
  rcases le_total (1/2:ℝ) s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
    have hw := hv 1 0
    unfold phaseEnergy phaseDen at hw
    rw [show s = 1/2+d by linarith only [hs]] at hw
    linarith only [hw,hd,sq_nonneg d]
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs
  rw [show s = 1/2-d by linarith only [hs]] at hv
  have hx := hv (1/2+7/23*d) 1
  have hp : (0:ℝ) < 112*d^3*(10577*d+15318)/19309029 := by positivity
  have hb : (4/17:ℝ) ∈ Set.Ico (0:ℝ) 1 := by constructor <;> norm_num
  apply lt_of_mul_lt_mul_right _ (phase_den_pos (x:=1/2+7/23*d) (y:=1) hb (Or.inr one_ne_zero)).le
  linarith only [hx,reference_curvature_test d t,hp,sq_nonneg (t-1/2-7/23*d)]

theorem reference_curvature_lower {s t v : ℝ} (hv : phaseBound (4/17) s t v)
    {d : ℝ} (hd : phaseDistance (1/2) s t = d) (hp : 0 < d) :
    17/4+17/23*d+12325/36501*d^2 < v := by
  unfold phaseDistance at hd
  rcases le_total |s-1/2| |t-1/2| with h|h
  · have hh : phaseBound (4/17) t s v := by
      intro x y
      have ht := hv y x
      unfold phaseEnergy phaseDen at ht ⊢
      linarith only [ht]
    exact reference_curvature_component hh hp ((max_eq_right h).symm.trans hd)
  exact reference_curvature_component hv hp ((max_eq_left h).symm.trans hd)

theorem reference_curvature_ray {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    phaseBound (4/17) (1/2-d) (1/2+7/23*d)
      (17/4+17/23*d+12325/36501*d^2+17/13*d^3) := by
  intro x y
  unfold phaseEnergy phaseDen
  have h₁ := mul_nonneg hd (sq_nonneg (x-1/2*y-d*y))
  have h₂ := mul_nonneg hd (sq_nonneg (x-1/2*y))
  have h₃ := mul_nonneg (pow_nonneg hd 3) (sq_nonneg y)
  have h₄ := mul_nonneg (pow_nonneg hd 3) (sq_nonneg (x-y))
  have h₅ := mul_nonneg (pow_nonneg hd 3) (sq_nonneg x)
  have h₆ := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hu)) (sq_nonneg (x-1/2*y))
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem reference_curvature_data {a : ℝ} (ha : 1/2 ≤ a) :
    primalCoupling 28 = 4/17 ∧ firstScale (4/17) = 1/2 ∧ phaseFixed (4/17) a = 17/4 := by
  have hz : firstScale (4/17) = 1/2 := by linarith only [phase_reference.1]
  refine ⟨primalCoupling_anchors.1,hz,?_⟩
  rw [phaseFixed,phaseChoice,hz,min_eq_right ha,equalValue]
  norm_num

theorem reference_curvature_spectrum {s t c d : ℝ}
    (hc : IsGreatest (phaseSpectrum (τ:=28) (by norm_num) s t) c)
    (hd : phaseDistance (1/2) s t = d) (hp : 0 < d) :
    7/4+7/23*d+5075/36501*d^2 < c := by
  obtain ⟨v,hv,hv'⟩ := (phase_spectrum (τ:=28) (by norm_num) s t).2
  rw [hc.unique hv,primalCoupling_anchors.1]
  have hh := hv'.1
  rw [primalCoupling_anchors.1] at hh
  linarith only [reference_curvature_lower hh hd hp]

theorem reference_curvature_sharp {a : ℝ} (ha : 1/2 < a) :
    IsGreatest (curvatureConstants (τ:=28) (by norm_num) a) (5075/36501) := by
  obtain ⟨hb,hz,hf⟩ := reference_curvature_data ha.le
  have hl := growth_reference.1
  have ht := growth_reference.2.1
  unfold curvatureConstants
  dsimp only
  rw [hb,hz,hf,hl]
  constructor
  · intro s t c _ hc
    let d := phaseDistance (1/2) s t
    have hd : 0 ≤ d := (abs_nonneg _).trans (le_max_left _ _)
    rcases hd.eq_or_lt with hd|hd
    · obtain ⟨v,hv,hv'⟩ := (phase_spectrum (τ:=28) (by norm_num) s t).2
      rw [hc.unique hv,hb]
      have hx := hv'.1
      rw [hb] at hx
      have hr := (growth_lower (b:=4/17) (by constructor <;> norm_num) hz.symm hx).1
      rw [hl] at hr
      unfold d at hd
      rw [← hd] at hr ⊢
      linarith only [hr]
    linarith only [reference_curvature_spectrum hc (d:=d) rfl hd]
  intro k hk
  by_contra! h
  let d := min (a-1/2) (min (1/2) (k-5075/36501))
  have hd : 0 < d := lt_min (sub_pos.mpr ha) (lt_min (by norm_num) (sub_pos.mpr h))
  have hd' : d ≤ a-1/2 := min_le_left _ _
  have hu : d ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hk' : d ≤ k-5075/36501 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hs,he,_⟩ := growth_ray (b:=4/17) (by constructor <;> norm_num) hz.symm hd.le hd'
  rw [ht] at hs he
  obtain ⟨v,hv,hv'⟩ := (phase_spectrum (τ:=28) (by norm_num) (1/2-d) (1/2+7/23*d)).2
  have hh := hk _ _ _ hs hv
  rw [he,hb] at hh
  rw [hb] at hv'
  have hj : 7/13*d < k-5075/36501 := by linarith only [hd,hk']
  linarith only [hv'.2 (reference_curvature_ray hd.le hu),hh,
    mul_lt_mul_of_pos_right hj (pow_pos hd 2)]

end TwoWeights

/-! Real linear maps on the plane in standard coordinates.
Lengths are Euclidean, including in the two orders of optimization. -/

def reflectionMap : (ℝ × ℝ) →ₗ[ℝ] Module.End ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun p v => (p.1*v.1+p.2*v.2,p.2*v.1-p.1*v.2))
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)

def reflectionPlane := LinearMap.range reflectionMap

theorem reflection_injective : Function.Injective reflectionMap := by
  intro p q he
  have h := LinearMap.congr_fun he (1,0)
  simpa [reflectionMap] using h

theorem reflection_span (s t : ℝ) :
    s • reflectionMap (1,0) + t • reflectionMap (0,1) = reflectionMap (s,t) := by
  rw [← map_smul,← map_smul,← map_add]
  simp

theorem reflection_independent :
    LinearIndependent ℝ ![reflectionMap (1,0),reflectionMap (0,1)] := by
  apply LinearIndependent.pair_iff.mpr
  intro s t h
  rw [reflection_span,← map_zero reflectionMap] at h
  have he := reflection_injective h
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem reflection_space :
    reflectionPlane = Submodule.span ℝ {reflectionMap (1,0),reflectionMap (0,1)} ∧
    Module.finrank ℝ reflectionPlane = 2 := by
  constructor
  · apply SetLike.ext
    intro X
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨⟨s,t⟩,rfl⟩
      exact ⟨s,t,reflection_span s t⟩
    · rintro ⟨s,t,rfl⟩
      exact ⟨(s,t),(reflection_span s t).symm⟩
  · unfold reflectionPlane
    rw [LinearMap.finrank_range_of_inj reflection_injective,Module.finrank_prod]
    norm_num

theorem reflection_symmetric {X : Module.End ℝ (ℝ × ℝ)} (h : X ∈ reflectionPlane)
    (u v : ℝ × ℝ) :
    (X u).1*v.1+(X u).2*v.2 = u.1*(X v).1+u.2*(X v).2 := by
  obtain ⟨p,rfl⟩ := h
  simp only [reflectionMap,LinearMap.mk₂_apply]
  ring

theorem reflection_target : (LinearMap.id : Module.End ℝ (ℝ × ℝ)) ∉ reflectionPlane := by
  rintro ⟨⟨s,t⟩,he⟩
  have h := congrArg Prod.fst (LinearMap.congr_fun he (1,0))
  have k := congrArg Prod.snd (LinearMap.congr_fun he (0,1))
  simp [reflectionMap] at h k
  linarith

def reflectionCircle : Set (ℝ × ℝ) := {v | v.1^2+v.2^2 = 1}

def reflectionResidual (X : Module.End ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :=
  Real.sqrt ((v.1-(X v).1)^2+(v.2-(X v).2)^2)

def planeLength (v : ℝ × ℝ) := Real.sqrt (v.1^2+v.2^2)

theorem reflection_norm (X : Module.End ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    reflectionResidual X v = planeLength (((LinearMap.id : Module.End ℝ (ℝ × ℝ))-X) v) ∧
    (v ∈ reflectionCircle ↔ planeLength v = 1) := by
  refine ⟨rfl,?_⟩
  unfold planeLength
  rw [Real.sqrt_eq_iff_eq_sq (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one,one_pow]
  rfl

theorem reflection_circle_compact : IsCompact reflectionCircle := by
  have h : IsClosed reflectionCircle := by
    exact isClosed_eq (by fun_prop : Continuous (fun v : ℝ × ℝ => v.1^2+v.2^2)) continuous_const
  have hi : reflectionCircle ⊆ Set.Icc ((-1,-1):ℝ × ℝ) (1,1) := by
    rintro ⟨x,y⟩ hv
    change x^2+y^2 = 1 at hv
    change (-1 ≤ x ∧ -1 ≤ y) ∧ x ≤ 1 ∧ y ≤ 1
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [sq_nonneg x,sq_nonneg y]
  have hk : IsCompact (Set.Icc ((-1,-1):ℝ × ℝ) (1,1)) := isCompact_Icc
  simpa only [Set.inter_eq_self_of_subset_right hi] using hk.inter_right h

theorem reflection_euclidean (s t x y : ℝ) :
    reflectionResidual (reflectionMap (s,t)) (x,y) =
      Real.sqrt ((x-(s*x+t*y))^2+(y-(t*x-s*y))^2) := rfl

theorem reflection_scalar_fit {x y : ℝ} (h : x^2+y^2 = 1) :
    reflectionMap (x^2-y^2,2*x*y) (x,y) = (x,y) := by
  apply Prod.ext
  · change (x^2-y^2)*x+2*x*y*y = x
    linarith only [congrArg (x * ·) h]
  · change 2*x*y*x-(x^2-y^2)*y = y
    linarith only [congrArg (y * ·) h]

theorem reflection_per_jump {v : ℝ × ℝ} (h : v ∈ reflectionCircle) :
    IsLeast {q | ∃ X ∈ reflectionPlane, reflectionResidual X v = q} 0 := by
  obtain ⟨x,y⟩ := v
  refine ⟨⟨_,⟨(x^2-y^2,2*x*y),rfl⟩,?_⟩,?_⟩
  · simp [reflectionResidual,reflection_scalar_fit (show x^2+y^2 = 1 from h)]
  · rintro _ ⟨X,_,rfl⟩
    exact Real.sqrt_nonneg _

theorem reflection_worst_exists {X : Module.End ℝ (ℝ × ℝ)} (h : X ∈ reflectionPlane) :
    ∃ c, IsGreatest (reflectionResidual X '' reflectionCircle) c := by
  obtain ⟨⟨s,t⟩,rfl⟩ := h
  have hn : reflectionCircle.Nonempty := ⟨(1,0),by norm_num [reflectionCircle]⟩
  have hc : Continuous (reflectionResidual (reflectionMap (s,t))) := by
    change Continuous (fun v : ℝ × ℝ => reflectionResidual (reflectionMap (s,t)) v)
    simp only [reflectionResidual,reflectionMap,LinearMap.mk₂_apply]
    fun_prop
  obtain ⟨v,hv,he⟩ := reflection_circle_compact.exists_isMaxOn hn hc.continuousOn
  exact ⟨_,⟨v,hv,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact he hw⟩

theorem reflection_axis_mean (s t : ℝ) :
    ((reflectionResidual (reflectionMap (s,t)) (1,0))^2 +
      (reflectionResidual (reflectionMap (s,t)) (0,1))^2)/2 = 1+s^2+t^2 := by
  rw [reflection_euclidean,reflection_euclidean,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  ring

theorem reflection_fixed_floor {s t c : ℝ}
    (h : IsGreatest (reflectionResidual (reflectionMap (s,t)) '' reflectionCircle) c) :
    1 ≤ c ∧ (c = 1 → s = 0 ∧ t = 0) := by
  have hx := h.2 (show reflectionResidual (reflectionMap (s,t)) (1,0) ∈ _ from
    ⟨(1,0),by norm_num [reflectionCircle],rfl⟩)
  have hy := h.2 (show reflectionResidual (reflectionMap (s,t)) (0,1) ∈ _ from
    ⟨(0,1),by norm_num [reflectionCircle],rfl⟩)
  have hn (v : ℝ × ℝ) : 0 ≤ reflectionResidual (reflectionMap (s,t)) v :=
    Real.sqrt_nonneg _
  have hm : 1+s^2+t^2 ≤ c^2 := by
    rw [← reflection_axis_mean]
    linarith only [pow_le_pow_left₀ (hn _) hx 2,pow_le_pow_left₀ (hn _) hy 2]
  constructor
  · nlinarith [sq_nonneg s,sq_nonneg t,(hn _).trans hx]
  · intro e
    subst c
    constructor
    · by_contra hs
      linarith only [hm,sq_pos_of_ne_zero hs,sq_nonneg t]
    · by_contra ht
      linarith only [hm,sq_pos_of_ne_zero ht,sq_nonneg s]

theorem reflection_zero_worst :
    IsGreatest (reflectionResidual 0 '' reflectionCircle) 1 := by
  have he (v : ℝ × ℝ) (hv : v ∈ reflectionCircle) : reflectionResidual 0 v = 1 := by
    change v.1^2+v.2^2 = 1 at hv
    simp [reflectionResidual,hv]
  have hx : ((1,0) : ℝ × ℝ) ∈ reflectionCircle := by norm_num [reflectionCircle]
  refine ⟨⟨_,hx,he _ hx⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (he v hv).le

theorem reflection_unique_best (X : Module.End ℝ (ℝ × ℝ)) (h : X ∈ reflectionPlane) :
    IsGreatest (reflectionResidual X '' reflectionCircle) 1 ↔ X = 0 := by
  constructor
  · obtain ⟨⟨s,t⟩,rfl⟩ := h
    intro he
    obtain ⟨rfl,rfl⟩ := (reflection_fixed_floor he).2 rfl
    exact map_zero reflectionMap
  · rintro rfl
    exact reflection_zero_worst

/-- A real two-dimensional counterexample to Conjecture 23 of Faber, Liesen
and Tichý (2026, p. 200). The extrema use Euclidean lengths. -/
theorem reflection_minimax_gap :
    Module.finrank ℝ reflectionPlane = 2 ∧
    (LinearMap.id : Module.End ℝ (ℝ × ℝ)) ∉ reflectionPlane ∧
    IsGreatest {c | ∃ v ∈ reflectionCircle,
      IsLeast {q | ∃ X ∈ reflectionPlane, reflectionResidual X v = q} c} 0 ∧
    IsLeast {c | ∃ X ∈ reflectionPlane,
      IsGreatest (reflectionResidual X '' reflectionCircle) c} 1 := by
  refine ⟨reflection_space.2,reflection_target,⟨?_,?_⟩,
    ⟨⟨0,reflectionPlane.zero_mem,reflection_zero_worst⟩,?_⟩⟩
  · have hx : ((1,0) : ℝ × ℝ) ∈ reflectionCircle := by norm_num [reflectionCircle]
    exact ⟨_,hx,reflection_per_jump hx⟩
  · rintro _ ⟨v,hv,hc⟩
    exact (hc.unique (reflection_per_jump hv)).le
  · rintro _ ⟨X,⟨⟨s,t⟩,rfl⟩,hc⟩
    exact (reflection_fixed_floor hc).1

/-! Repetition of a real test vector. The residual R = I - X is symmetric of trace n. -/

def traceResidual {n : ℕ} (R : Fin n → Fin n → ℝ) :=
  (∀ i j, R i j = R j i) ∧ (∑ i, R i i) = n

def blockMass {n r : ℕ} (w : Fin r → Fin n → ℝ) := ∑ j, ∑ i, (w j i)^2

def blockLoss {n r : ℕ} (R : Fin n → Fin n → ℝ) (w : Fin r → Fin n → ℝ) :=
  ∑ j, ∑ i, (∑ k, R i k * w j k)^2

def blockGuarantees (n r : ℕ) : Set ℝ :=
  {c | ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧
    ∀ R, traceResidual R → c ≤ blockLoss R w}

def blockCeilings (n r : ℕ) : Set ℝ :=
  {c | ∃ R : Fin n → Fin n → ℝ, traceResidual R ∧
    ∀ w : Fin r → Fin n → ℝ, blockMass w = 1 → blockLoss R w ≤ c}

theorem trace_annihilator {n r : ℕ} (hr : r < n) (w : Fin r → Fin n → ℝ) :
    ∃ R, traceResidual R ∧ blockLoss R w = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v j => ∑ i, v i * w j i
      map_add' := by intros; funext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_assoc, Finset.mul_sum] }
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simpa only [Module.finrank_pi, Fintype.card_fin] using hr)
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let q := ∑ i, (v i)^2
  have hq : q ≠ 0 := by
    intro he
    have hu := (Finset.sum_eq_zero_iff_of_nonneg
      (s:=Finset.univ) (f:=fun i => (v i)^2) (fun i _ => sq_nonneg _)).mp he
    exact hn (funext fun i => by simpa using hu i (Finset.mem_univ _))
  refine ⟨fun i k => (n:ℝ)/q * v i * v k,⟨fun i k => by ring,?_⟩,?_⟩
  · simp_rw [mul_assoc,← sq,← Finset.mul_sum]
    exact div_mul_cancel₀ _ hq
  have ho (j : Fin r) : ∑ i, v i * w j i = 0 := congrFun (LinearMap.mem_ker.mp hv) j
  have he (j : Fin r) (i : Fin n) : ∑ k, (n:ℝ)/q * v i * v k * w j k = 0 := by
    simp_rw [mul_assoc,← Finset.mul_sum,ho,mul_zero]
  simp [blockLoss,he]

def testEye (n : ℕ) (i k : Fin n) : ℝ := if i = k then 1 else 0

theorem trace_identity {n r : ℕ} :
    traceResidual (testEye n) ∧
    ∀ w : Fin r → Fin n → ℝ, blockLoss (testEye n) w = blockMass w := by
  refine ⟨⟨fun i k => by simp [testEye,eq_comm],by simp [testEye]⟩,?_⟩
  intro w
  simp [blockLoss,testEye,ite_mul,blockMass]

theorem trace_diagonal {n : ℕ} {R : Fin n → Fin n → ℝ} (h : traceResidual R) :
    (n:ℝ) ≤ ∑ j, ∑ i, R i j ^ 2 := by
  calc
    (n:ℝ) = ∑ j, (2 * R j j - 1) := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,h.2]
      simp
      ring
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      le_trans (show 2 * R j j - 1 ≤ R j j ^ 2 by linarith [sq_nonneg (R j j - 1)])
        (Finset.single_le_sum (f:=fun i => (R i j)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ _))

def testAxis {n r : ℕ} (k : Fin r) (l : Fin n) (j : Fin r) (i : Fin n) : ℝ :=
  if j = k then if i = l then 1 else 0 else 0

theorem trace_axis {n r : ℕ} (k : Fin r) (l : Fin n) (R : Fin n → Fin n → ℝ) :
    blockMass (testAxis k l) = 1 ∧ blockLoss R (testAxis k l) = ∑ i, (R i l)^2 := by
  simp [blockMass,blockLoss,testAxis,ite_pow,mul_ite,Finset.sum_ite_irrel]

theorem trace_fixed {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    IsLeast (blockCeilings n r) 1 := by
  refine ⟨⟨testEye n,(trace_identity (r:=r)).1,fun w hw =>
    ((trace_identity (n:=n) (r:=r)).2 w).le.trans hw.le⟩,?_⟩
  rintro c ⟨R,hR,hc⟩
  have hu (l : Fin n) : ∑ i, (R i l)^2 ≤ c := by
    obtain ⟨h₁,h₂⟩ := trace_axis ⟨0,hr⟩ l R
    rw [← h₂]
    exact hc _ h₁
  have hh := (trace_diagonal hR).trans (Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hu l))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hh : (n:ℝ)*1 ≤ n*c) (by positivity)

theorem trace_fewer {n r : ℕ} (hr : 0 < r) (h : r < n) :
    IsGreatest (blockGuarantees n r) 0 := by
  refine ⟨⟨testAxis ⟨0,hr⟩ ⟨0,hr.trans h⟩,
    (trace_axis _ _ (testEye n)).1,fun R _ => ?_⟩,?_⟩
  · unfold blockLoss
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  rintro c ⟨w,_,hc⟩
  obtain ⟨R,hR,he⟩ := trace_annihilator h w
  exact (hc _ hR).trans he.le

theorem trace_full {n : ℕ} (hn : 0 < n) :
    IsGreatest (blockGuarantees n n) 1 := by
  let p := 1 / Real.sqrt n
  have hp : p^2*(n:ℝ) = 1 := by
    rw [show p = 1 / Real.sqrt n from rfl, div_pow,one_pow,Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  let w := fun j i : Fin n => if i = j then p else 0
  refine ⟨⟨w,?_,?_⟩,?_⟩
  · simp [blockMass,w,ite_pow]
    linarith only [hp]
  · intro R hR
    have he : blockLoss R w = p^2 * ∑ j, ∑ i, R i j^2 := by
      simp [blockLoss,w,mul_ite,mul_pow,Finset.mul_sum,mul_comm]
    rw [he,← hp]
    exact mul_le_mul_of_nonneg_left (trace_diagonal hR) (sq_nonneg _)
  rintro c ⟨w',hw',hc⟩
  obtain ⟨ht,he⟩ := trace_identity (n:=n) (r:=n)
  exact (hc _ ht).trans ((he w').trans hw').le

theorem trace_two_blocks :
    IsGreatest (blockGuarantees 3 2) 0 ∧ IsLeast (blockCeilings 3 2) 1 ∧
      IsGreatest (blockGuarantees 3 3) 1 :=
  ⟨trace_fewer (by decide) (by decide),trace_fixed (by decide) (by decide),
    trace_full (by decide)⟩

/-! # Simultaneous test design under unequal fractional losses

The moment problem, Parseval construction, sharp directional constant
and planar tradeoff use the same pre-damage normalization. -/

/-! The fitted loss for any real block of test directions. -/

def momentEntry {n r : ℕ} (w : Fin r → Fin n → ℝ) (i k : Fin n) :=
  ∑ j, w j i * w j k

def momentSamples {n r : ℕ} (w : Fin r → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
  { toFun := fun v j => ∑ k, v k * w j k
    map_add' := by intros; funext; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [mul_assoc, Finset.mul_sum] }

def momentMap {n r : ℕ} (w : Fin r → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  { toFun := fun v i => ∑ k, v k * momentEntry w k i
    map_add' := by intros; funext; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [mul_assoc, Finset.mul_sum] }

def momentInverse {n r : ℕ} (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ) :=
  ∀ i, momentMap w (H i) = testEye n i

def momentTrace {n : ℕ} (H : Fin n → Fin n → ℝ) := ∑ i, H i i

def momentLosses {n r : ℕ} (w : Fin r → Fin n → ℝ) :=
  {c : ℝ | ∃ R, traceResidual R ∧ blockLoss R w = c}

def momentFit {n : ℕ} (H : Fin n → Fin n → ℝ) :=
  ((n:ℝ) / momentTrace H) • H

section ProbeBlock

variable {n r : ℕ} {w : Fin r → Fin n → ℝ} {H R : Fin n → Fin n → ℝ}

theorem moment_action (w : Fin r → Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    momentMap w v i = ∑ j, momentSamples w v j * w j i := by
  change (∑ k, v k * momentEntry w k i) = ∑ j, (∑ k, v k * w j k) * w j i
  simp_rw [momentEntry,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem moment_inner (w : Fin r → Fin n → ℝ) (v u : Fin n → ℝ) :
    ∑ j, momentSamples w v j * momentSamples w u j = ∑ i, v i * momentMap w u i := by
  simp_rw [moment_action, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k, v k * w i k) * momentSamples w u i = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem moment_entry_symm (w : Fin r → Fin n → ℝ) (i k : Fin n) :
    momentEntry w i k = momentEntry w k i := by
  simp only [momentEntry,mul_comm]

theorem moment_map_injective (hw : Function.Injective (momentSamples w)) :
    Function.Injective (momentMap w) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have h : ∑ j, (momentSamples w v j)^2 = 0 := by
    simp_rw [sq, moment_inner, hv]
    simp
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    sq_nonneg (momentSamples w v j)).mp h
  apply hw
  rw [map_zero]
  funext j
  simpa using h' j (Finset.mem_univ _)

theorem moment_exists_inverse (hw : Function.Injective (momentSamples w)) :
    ∃ H, momentInverse w H := by
  have hs := LinearMap.surjective_of_injective (moment_map_injective hw)
  exact Classical.axiomOfChoice (fun i => hs (testEye n i))

theorem moment_dual_row (hH : momentInverse w H) (v : Fin n → ℝ) (i : Fin n) :
    ∑ j, momentSamples w v j * momentSamples w (H i) j = v i := by
  rw [moment_inner,hH i]
  simp [testEye,mul_ite]

theorem moment_inverse_symm (hH : momentInverse w H) : ∀ i k, H i k = H k i := by
  intro i k
  rw [← moment_dual_row hH (H i) k,← moment_dual_row hH (H k) i]
  simp only [mul_comm]

theorem moment_inverse_injective (hH : momentInverse w H) :
    Function.Injective (momentSamples w) := by
  intro u v huv
  funext i
  rw [← moment_dual_row hH u i, ← moment_dual_row hH v i, huv]

theorem moment_inverse_diag (hH : momentInverse w H) (i : Fin n) :
    0 < H i i := by
  have h : ∑ j, (momentSamples w (H i) j)^2 = H i i := by
    simp_rw [sq]
    exact moment_dual_row hH (H i) i
  have hge : 0 ≤ H i i := h ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine lt_of_le_of_ne hge fun hz => ?_
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    sq_nonneg (momentSamples w (H i) j)).mp (h.trans hz.symm)
  have hv : momentSamples w (H i) = 0 := by
    funext j
    simpa using h' j (Finset.mem_univ _)
  have hi := moment_dual_row hH (testEye n i) i
  simp [hv,testEye] at hi

theorem moment_trace_pos (hn : 0 < n) (hH : momentInverse w H) :
    0 < momentTrace H := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact Finset.sum_pos (fun i _ => moment_inverse_diag hH i) Finset.univ_nonempty

theorem moment_loss_nonneg (R : Fin n → Fin n → ℝ) (w : Fin r → Fin n → ℝ) :
    0 ≤ blockLoss R w := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem moment_singular (hw : ¬ Function.Injective (momentSamples w)) :
    IsLeast (momentLosses w) 0 := by
  refine ⟨?_,?_⟩
  · have hk : LinearMap.ker (momentSamples w) ≠ ⊥ := mt LinearMap.ker_eq_bot.mp hw
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    let q := ∑ i, (v i)^2
    have hq : q ≠ 0 := by
      intro he
      have hu := (Finset.sum_eq_zero_iff_of_nonneg
        (s:=Finset.univ) (f:=fun i => (v i)^2) (fun i _ => sq_nonneg _)).mp he
      exact hn (funext fun i => by simpa using hu i (Finset.mem_univ _))
    refine ⟨fun i k => (n:ℝ)/q * v i * v k,⟨fun i k => by ring,?_⟩,?_⟩
    · simp_rw [mul_assoc,← sq,← Finset.mul_sum]
      exact div_mul_cancel₀ _ hq
    have ho (j : Fin r) : ∑ i, v i * w j i = 0 := congrFun (LinearMap.mem_ker.mp hv) j
    have he (j : Fin r) (i : Fin n) : ∑ k, (n:ℝ)/q * v i * v k * w j k = 0 := by
      simp_rw [mul_assoc,← Finset.mul_sum,ho,mul_zero]
    simp [blockLoss,he]
  rintro _ ⟨R,_,rfl⟩
  exact moment_loss_nonneg _ _

theorem moment_fit_admissible (hs : ∀ i k, H i k = H k i) (hp : 0 < momentTrace H) :
    traceResidual (momentFit H) := by
  refine ⟨fun i k => ?_,?_⟩
  · change (n:ℝ) / momentTrace H * H i k = (n:ℝ) / momentTrace H * H k i
    rw [hs i k]
  change ∑ i, (n:ℝ) / momentTrace H * H i i = n
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ hp.ne'

theorem moment_loss_rows (R : Fin n → Fin n → ℝ) (w : Fin r → Fin n → ℝ) :
    blockLoss R w = ∑ i, ∑ j, (momentSamples w (R i) j)^2 := by
  unfold blockLoss
  rw [Finset.sum_comm]
  rfl

theorem moment_scaled_row {c : ℝ} (h : ∀ i, momentMap w (H i) = fun k => c * testEye n i k)
    (i : Fin n) (v : Fin n → ℝ) :
    ∑ j, momentSamples w v j * momentSamples w (H i) j = v i * c := by
  rw [moment_inner,h i]
  simp [testEye,mul_ite]

theorem moment_scaled_expansion {c : ℝ} (h : ∀ i, momentMap w (H i) = fun k => c * testEye n i k)
    (R : Fin n → Fin n → ℝ) (b : ℝ) :
    blockLoss (R - b • H) w = blockLoss R w - 2 * b * (momentTrace R * c) +
      b^2 * (momentTrace H * c) := by
  rw [moment_loss_rows, moment_loss_rows]
  unfold momentTrace
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← moment_scaled_row h i (R i), ← moment_scaled_row h i (H i),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, smul_eq_mul]
  ring

theorem moment_scaled_gap {S : Fin n → Fin n → ℝ} {c : ℝ}
    (h : ∀ i, momentMap w (S i) = fun k => c * testEye n i k)
    (hp : 0 < momentTrace S) (hR : traceResidual R) :
    blockLoss R w = (n:ℝ)^2 * c / momentTrace S + blockLoss (R - momentFit S) w := by
  rw [momentFit,moment_scaled_expansion h,show momentTrace R = n from hR.2]
  field_simp
  ring

theorem moment_scaled_minimum {S : Fin n → Fin n → ℝ} {c : ℝ}
    (h : ∀ i, momentMap w (S i) = fun k => c * testEye n i k)
    (hs : ∀ i k, S i k = S k i) (hp : 0 < momentTrace S) :
    IsLeast (momentLosses w) ((n:ℝ)^2 * c / momentTrace S) := by
  have ht := moment_fit_admissible hs hp
  refine ⟨⟨momentFit S,ht,?_⟩,?_⟩
  · rw [moment_scaled_gap h hp ht]
    simp [blockLoss]
  rintro _ ⟨R,hR,rfl⟩
  rw [moment_scaled_gap h hp hR]
  exact le_add_of_nonneg_right (moment_loss_nonneg _ _)

theorem moment_minimum (hn : 0 < n) (hH : momentInverse w H) :
    IsLeast (momentLosses w) ((n:ℝ)^2 / momentTrace H) := by
  simpa only [mul_one] using moment_scaled_minimum (w:=w) (c:=1)
    (fun i => by simpa only [one_mul] using hH i) (moment_inverse_symm hH) (moment_trace_pos hn hH)

theorem moment_gap (hn : 0 < n) (hH : momentInverse w H) (hR : traceResidual R) :
    blockLoss R w = (n:ℝ)^2 / momentTrace H + blockLoss (R - momentFit H) w := by
  simpa only [mul_one] using moment_scaled_gap (S:=H) (w:=w) (c:=1)
    (fun i => by simpa only [one_mul] using hH i) (moment_trace_pos hn hH) hR

theorem moment_zero_iff (hw : Function.Injective (momentSamples w)) :
    blockLoss R w = 0 ↔ R = 0 := by
  rw [moment_loss_rows]
  constructor
  · intro he
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg (s:=Finset.univ) fun j _ =>
        sq_nonneg (momentSamples w (R i) j)).mp he
    funext i
    apply hw
    change momentSamples w (R i) = momentSamples w 0
    rw [map_zero]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (momentSamples w (R i) j)).mp (hi i (Finset.mem_univ _))
    funext j
    simpa using hj j (Finset.mem_univ _)
  rintro rfl
  simp

theorem moment_unique (hn : 0 < n) (hH : momentInverse w H) (hR : traceResidual R) :
    blockLoss R w = (n:ℝ)^2 / momentTrace H ↔ R = momentFit H := by
  rw [moment_gap hn hH hR,add_eq_left,moment_zero_iff (moment_inverse_injective hH),
    sub_eq_zero]

theorem moment_map_eye (w : Fin r → Fin n → ℝ) (i k : Fin n) :
    momentMap w (testEye n i) k = momentEntry w i k := by
  change (∑ j, testEye n i j * momentEntry w j k) = _
  simp [testEye,ite_mul]

theorem moment_optimal_iff (hn : 0 < n) (hw : blockMass w = 1) :
    IsLeast (momentLosses w) 1 ↔ ∀ i k, momentEntry w i k = testEye n i k / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro ht
    by_cases hi : Function.Injective (momentSamples w)
    · obtain ⟨H,hH⟩ := moment_exists_inverse hi
      have he := ht.unique (moment_minimum hn hH)
      have htH : momentTrace H = (n:ℝ)^2 := by
        simpa only [one_mul] using (eq_div_iff (moment_trace_pos hn hH).ne').mp he
      obtain ⟨hI,hL⟩ := trace_identity (n:=n) (r:=r)
      have hfit := (moment_unique hn hH hI).mp ((hL w).trans (hw.trans he))
      intro i k
      rw [← moment_map_eye]
      conv_lhs => rw [hfit]
      change momentMap w (((n:ℝ) / momentTrace H) • H i) k = _
      rw [map_smul, hH i, Pi.smul_apply,smul_eq_mul,htH]
      field_simp
    exact False.elim (one_ne_zero (ht.unique (moment_singular hi)))
  intro ht
  have heye : momentTrace (testEye n) = n := (trace_identity (n:=n) (r:=r)).1.2
  have he := moment_scaled_minimum (w:=w) (S:=testEye n) (c:=1 / (n:ℝ))
    (fun i => by
      funext k
      rw [moment_map_eye, ht]
      ring) (trace_identity (n:=n) (r:=r)).1.1 (heye.symm ▸ hn')
  rw [heye, show (n:ℝ)^2 * (1 / (n:ℝ)) / (n:ℝ) = 1 by field_simp] at he
  exact he

end ProbeBlock

/-! One partially observed direction. The parameter s ≥ 1 removes a fraction
1/s of that direction's squared contribution and leaves the others unchanged. -/

section FractionalRemoval

variable {n r : ℕ} {w : Fin r → Fin n → ℝ} {H : Fin n → Fin n → ℝ}

def attenuate (w : Fin r → Fin n → ℝ) (j : Fin r) (s : ℝ) (l : Fin r) (i : Fin n) :=
  if l = j then Real.sqrt (1 - 1 / s) * w j i else w l i

def dualProbe (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ) (j : Fin r) (i : Fin n) :=
  momentSamples w (H i) j

def leverage (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ) (j : Fin r) :=
  momentSamples w (dualProbe w H j) j

def dualMass (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ) (j : Fin r) :=
  ∑ i, (dualProbe w H j i)^2

theorem attenuation_entry (w : Fin r → Fin n → ℝ) (j : Fin r) {s : ℝ} (hs : 1 ≤ s)
    (i k : Fin n) :
    momentEntry (attenuate w j s) i k = momentEntry w i k - (w j i * w j k) / s := by
  have hp : 0 < s := by linarith
  have hh : 0 ≤ 1 - 1 / s := sub_nonneg.mpr ((div_le_one hp).mpr hs)
  have he (l : Fin r) : attenuate w j s l i * attenuate w j s l k =
      w l i * w l k - (if l = j then (w j i * w j k) / s else 0) := by
    by_cases hl : l = j
    · subst l
      simp only [attenuate, ite_true]
      rw [show ∀ a b c : ℝ, a * b * (a * c) = a^2 * b * c from fun a b c => by ring,
        Real.sq_sqrt hh]
      ring
    · simp [attenuate,hl]
  simp [momentEntry,he,Finset.sum_sub_distrib]

theorem attenuation_map (w : Fin r → Fin n → ℝ) (j : Fin r) {s : ℝ} (hs : 1 ≤ s)
    (v : Fin n → ℝ) (i : Fin n) :
    momentMap (attenuate w j s) v i =
    momentMap w v i - momentSamples w v j * w j i / s := by
  change (∑ k, v k * momentEntry (attenuate w j s) k i) =
    (∑ k, v k * momentEntry w k i) - (∑ k, v k * w j k) * w j i / s
  simp_rw [attenuation_entry w j hs, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.sum_div, mul_div_assoc, mul_assoc]

theorem attenuation_dual (hH : momentInverse w H) (j : Fin r) :
    momentMap w (dualProbe w H j) = w j := by
  have h : dualProbe w H j = ∑ i, w j i • H i := by
    ext l
    rw [Finset.sum_apply]
    change (∑ k, H l k * w j k) = ∑ k, w j k * H k l
    exact Finset.sum_congr rfl fun k _ => by rw [moment_inverse_symm hH l k, mul_comm]
  rw [h,map_sum]
  ext i
  simp [map_smul,hH _,Finset.sum_apply,testEye]

theorem attenuation_sum_leverage (hH : momentInverse w H) :
    ∑ j, leverage w H j = (n:ℝ) := by
  change (∑ j, ∑ i, momentSamples w (H i) j * w j i) = (n:ℝ)
  rw [Finset.sum_comm]
  simp_rw [← moment_action, show ∀ i, momentMap w (H i) = testEye n i from fun i => hH i]
  simp [testEye]

theorem attenuation_sum_dual (hH : momentInverse w H) :
    ∑ j, dualMass w H j = momentTrace H := by
  unfold dualMass momentTrace
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [dualProbe, pow_two, moment_inner, hH i]
  simp [testEye,mul_ite]

theorem attenuation_leverage_eq (hH : momentInverse w H) (j : Fin r) :
    ∑ l, (momentSamples w (dualProbe w H j) l)^2 = leverage w H j := by
  simp_rw [pow_two, moment_inner, attenuation_dual hH]
  rfl

theorem attenuation_leverage (hH : momentInverse w H) (j : Fin r) :
    leverage w H j ≤ 1 := by
  have hh : (leverage w H j)^2 ≤ leverage w H j :=
    (Finset.single_le_sum (f:=fun l => (momentSamples w (dualProbe w H j) l)^2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ j)).trans (attenuation_leverage_eq hH j).le
  nlinarith [sq_nonneg (leverage w H j-1)]

def attenuatedWitness (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ) (j : Fin r)
    (s : ℝ) (i k : Fin n) :=
  (s - leverage w H j) * H i k + dualProbe w H j i * dualProbe w H j k

def attenuatedTrace (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ) (j : Fin r)
    (s : ℝ) := (s - leverage w H j) * momentTrace H + dualMass w H j

theorem attenuation_trace (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (j : Fin r) (s : ℝ) : momentTrace (attenuatedWitness w H j s) = attenuatedTrace w H j s := by
  simp [momentTrace, attenuatedWitness, attenuatedTrace, dualMass, pow_two,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem attenuation_trace_pos (hH : momentInverse w H) (hT : 0 < momentTrace H)
    (j : Fin r) {s : ℝ} (hs : 1 ≤ s) : 0 < attenuatedTrace w H j s := by
  have hm : 0 ≤ dualMass w H j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := sub_nonneg.mpr ((attenuation_leverage hH j).trans hs)
  unfold attenuatedTrace
  rcases lt_or_eq_of_le hm with hb|hb
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hd hT.le) hb
  · have hu : dualProbe w H j = 0 := by
      apply funext
      intro k
      have he := (Finset.sum_eq_zero_iff_of_nonneg
        (f:=fun i => (dualProbe w H j i)^2) (fun _ _ => sq_nonneg _)).mp hb.symm
      simpa using he k (Finset.mem_univ _)
    have hz : leverage w H j = 0 := by simp [leverage, hu]
    rw [hz, sub_zero, ← hb, add_zero]
    exact mul_pos (by linarith) hT

theorem attenuation_equation (hH : momentInverse w H) (j : Fin r) {s : ℝ} (hs : 1 ≤ s)
    (i : Fin n) : momentMap (attenuate w j s) (attenuatedWitness w H j s i) =
      fun k => (s - leverage w H j) * testEye n i k := by
  have hp : 0 < s := by linarith
  have he : attenuatedWitness w H j s i = (s - leverage w H j) • H i +
      dualProbe w H j i • dualProbe w H j := rfl
  funext k
  rw [attenuation_map w j hs,he,map_add,map_smul,map_smul,hH i,
      attenuation_dual hH,map_add,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _ + _ - ((_ * dualProbe w H j i + _ * leverage w H j) * _) / s = _
  field_simp
  ring

def retainedValue (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (j : Fin r) (s : ℝ) :=
  (n:ℝ)^2 * (s - leverage w H j) / attenuatedTrace w H j s

theorem attenuation_value (hn : 0 < n) (hH : momentInverse w H)
    (j : Fin r) {s : ℝ} (hs : 1 ≤ s) :
    IsLeast (momentLosses (attenuate w j s)) (retainedValue w H j s) := by
  have he : ∀ i k, attenuatedWitness w H j s i k = attenuatedWitness w H j s k i := by
    intro i k
    unfold attenuatedWitness
    rw [moment_inverse_symm hH i k, mul_comm (dualProbe w H j i)]
  have hp := attenuation_trace_pos hH (moment_trace_pos hn hH) j hs
  rw [← attenuation_trace] at hp
  have hv := moment_scaled_minimum (attenuation_equation hH j hs) he hp
  rw [attenuation_trace] at hv
  exact hv

/-- The original unit budget is shared by the whole block. There is no rescaling
after a partial or complete loss. -/
def protects (w : Fin r → Fin n → ℝ) (s : Fin r → ℝ) (g : ℝ) :=
  ∀ j R, traceResidual R → g ≤ blockLoss R (attenuate w j (s j))

def designValues (n : ℕ) (s : Fin r → ℝ) : Set ℝ :=
  {g | ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧ protects w s g}

variable {s y : Fin r → ℝ} {M S g t : ℝ}

theorem attenuation_singular (hi : ¬ Function.Injective (momentSamples w))
    (j : Fin r) (z : ℝ) : IsLeast (momentLosses (attenuate w j z)) 0 := by
  apply moment_singular
  intro hinj
  apply hi
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  apply hinj
  rw [map_zero]
  funext l
  change ∑ k, v k * attenuate w j z l k = (0:ℝ)
  have hz (i : Fin r) : ∑ k, v k * w i k = 0 := congrFun hv i
  by_cases h : l = j
  · subst l
    simp only [attenuate,ite_true,mul_left_comm (v _) (Real.sqrt _),← Finset.mul_sum,hz,mul_zero]
  · simpa [attenuate,h] using hz l

theorem attenuation_injective (hr : 0 < r) (hg : 0 < g) (hp : protects w s g) :
    Function.Injective (momentSamples w) := by
  by_contra hi
  let j : Fin r := ⟨0,hr⟩
  obtain ⟨R,hR,hz⟩ := (attenuation_singular hi j (s j)).1
  exact hg.not_ge ((hp j R hR).trans hz.le)

theorem attenuation_criterion (hn : 0 < n) (hH : momentInverse w H)
    (hs : ∀ j, 1 ≤ s j) (hg : 0 < g) :
    protects w s g ↔ ∀ j, dualMass w H j ≤
      ((n:ℝ)^2/g - momentTrace H) * (s j - leverage w H j) := by
  have he (j : Fin r) : g ≤ retainedValue w H j (s j) ↔
      dualMass w H j ≤ ((n:ℝ)^2/g - momentTrace H) * (s j - leverage w H j) := by
    unfold retainedValue
    rw [le_div_iff₀ (attenuation_trace_pos hH (moment_trace_pos hn hH) j (hs j))]
    unfold attenuatedTrace
    conv_rhs => rw [← mul_le_mul_iff_right₀ hg]
    have hh : g * ((n:ℝ)^2/g) = (n:ℝ)^2 := by field_simp
    rw [← mul_assoc g (_ - _),mul_sub g ((n:ℝ)^2/g),hh]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro hp j
    apply (he j).mp
    obtain ⟨R,hR,hv⟩ := (attenuation_value hn hH j (hs j)).1
    exact (hp j R hR).trans hv.le
  intro h j R hR
  exact ((he j).mpr (h j)).trans ((attenuation_value hn hH j (hs j)).2 ⟨R,hR,rfl⟩)

theorem attenuation_budget (hH : momentInverse w H) (s : Fin r → ℝ) :
    ∑ j, (s j - leverage w H j) = (∑ j, s j) - (n:ℝ) := by
  rw [Finset.sum_sub_distrib,attenuation_sum_leverage hH]

theorem attenuation_cost (hn : 0 < n) (hH : momentInverse w H)
    (hs : ∀ j, 1 ≤ s j)
    (ht : ∀ j, dualMass w H j ≤ t * (s j - leverage w H j)) :
    0 < t ∧ (n:ℝ) < ∑ j, s j ∧ momentTrace H ≤ t * ((∑ j, s j) - (n:ℝ)) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ht j)
  rw [← Finset.mul_sum,attenuation_budget hH,attenuation_sum_dual hH] at he
  have hp := (moment_trace_pos hn hH).trans_le he
  have hd : 0 ≤ (∑ j, s j) - (n:ℝ) := by
    rw [← attenuation_budget hH]
    exact Finset.sum_nonneg (fun j _ => sub_nonneg.mpr ((attenuation_leverage hH j).trans (hs j)))
  have hh := pos_of_mul_pos_left hp hd
  exact ⟨hh,sub_pos.mp (pos_of_mul_pos_right hp hh.le),he⟩

theorem attenuation_no_reserve (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (he : (∑ j, s j) ≤ (n:ℝ)) : IsGreatest (designValues n s) 0 := by
  refine ⟨⟨testAxis ⟨0,hr⟩ ⟨0,hn⟩,(trace_axis _ _ (testEye n)).1,
    fun j R _ => moment_loss_nonneg _ _⟩,?_⟩
  rintro g ⟨w,_,hp⟩
  by_contra! hg
  obtain ⟨H,hH⟩ := moment_exists_inverse (attenuation_injective hr hg hp)
  exact he.not_gt (attenuation_cost hn hH hs ((attenuation_criterion hn hH hs hg).mp hp)).2.1

/-- Common upper multiplier and a nonnegative quadratic cost. Neither depends on W. -/
def probeSum (n : ℕ) (y : Fin r → ℝ) (M : ℝ) :=
  (n:ℝ)*M - ∑ j, (M - y j)

def probeCost (n : ℕ) (s y : Fin r → ℝ) (M : ℝ) :=
  (∑ j, (y j ^ 2 - 1) * (s j - 1)) + ((r:ℝ) - n) * (M^2 - 1)

def probeMass (w : Fin r → Fin n → ℝ) (j : Fin r) :=
  ∑ i, (w j i)^2

def probeGap (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (s y : Fin r → ℝ) (M S t : ℝ) (j : Fin r) :=
  (∑ i, (y j * dualProbe w H j i - S * w j i)^2) +
    (2*S*(M - y j) + t*(M^2 - y j^2)) * (1 - leverage w H j) +
    (y j^2 - 1) * (t * (s j - leverage w H j) - dualMass w H j)

theorem probe_square (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (j : Fin r) (z S : ℝ) :
    (∑ i, (z * dualProbe w H j i - S * w j i)^2) =
      z^2 * dualMass w H j - 2*S*z * leverage w H j + S^2 * probeMass w j := by
  change _ = z^2 * (∑ i, (dualProbe w H j i)^2) -
    2*S*z * (∑ i, dualProbe w H j i * w j i) + S^2 * ∑ i, (w j i)^2
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem probe_gap_row (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (s y : Fin r → ℝ) (M S t : ℝ) (j : Fin r) :
    probeGap w H s y M S t j =
      dualMass w H j + S^2 * probeMass w j + 2*S * (M - y j) -
        2*S*M * leverage w H j +
        t * ((y j^2 - 1) * (s j - 1)) +
        t * (M^2 - 1) * (1 - leverage w H j) := by
  unfold probeGap
  rw [probe_square]
  ring

theorem probe_gap_identity (hH : momentInverse w H) (hw : blockMass w = 1)
    (s y : Fin r → ℝ) (M t : ℝ) (hS : S = probeSum n y M) :
    momentTrace H + t - S^2 =
      (∑ j, probeGap w H s y M S t j) + t * (1 - probeCost n s y M) := by
  have hu : ∑ j, probeMass w j = 1 := hw
  have hd : (∑ j, (M - y j)) = (n:ℝ)*M-S := by unfold probeSum at hS; linarith
  unfold probeCost
  simp_rw [probe_gap_row,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    attenuation_sum_dual hH,hu,hd,Finset.sum_sub_distrib]
  simp only [attenuation_sum_leverage hH]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem probe_gap_nonneg (hH : momentInverse w H) (hy : ∀ j, 1 ≤ y j ∧ y j ≤ M)
    (hS : 0 < S) (ht : 0 < t)
    (hb : ∀ j, dualMass w H j ≤ t * (s j - leverage w H j)) (j : Fin r) :
    0 ≤ probeGap w H s y M S t j := by
  obtain ⟨hl,hu⟩ := hy j
  have hp : 0 ≤ y j := by linarith
  have hq : y j^2 ≤ M^2 := pow_le_pow_left₀ hp hu 2
  have hv : 0 ≤ y j^2 - 1 := by nlinarith
  exact add_nonneg (add_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    (mul_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
      (mul_nonneg ht.le (sub_nonneg.mpr hq))) (sub_nonneg.mpr (attenuation_leverage hH j))))
    (mul_nonneg hv (sub_nonneg.mpr (hb j)))

theorem probe_stability (hn : 0 < n) (hH : momentInverse w H)
    (hs : ∀ j, 1 ≤ s j) (hw : blockMass w = 1) (hg : 0 < g) (hp : protects w s g)
    (hy : ∀ j, 1 ≤ y j ∧ y j ≤ M) (hS : 0 < S) (he : S = probeSum n y M)
    (hc : probeCost n s y M ≤ 1) :
    (∑ j, ∑ i, (y j * dualProbe w H j i - S * w j i)^2) ≤ (n:ℝ)^2/g - S^2 := by
  let t := (n:ℝ)^2 / g - momentTrace H
  have hb := (attenuation_criterion hn hH hs hg).mp hp
  have ht : 0 < t := (attenuation_cost hn hH hs hb).1
  rw [show (n:ℝ)^2/g = momentTrace H + t by unfold t; ring,probe_gap_identity hH hw s y M t he]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hc)))
  have hl := (hy j).1
  have hu := (hy j).2
  have hp' : 0 ≤ y j := by linarith
  have hq := pow_le_pow_left₀ hp' hu 2
  have hv : 0 ≤ y j^2 - 1 := by nlinarith
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
      (mul_nonneg ht.le (sub_nonneg.mpr hq))) (sub_nonneg.mpr (attenuation_leverage hH j))))
    (le_add_of_nonneg_right (mul_nonneg hv (sub_nonneg.mpr (hb j))))

theorem probe_bound (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hy : ∀ j, 1 ≤ y j ∧ y j ≤ M) (hS : 0 < S) (he : S = probeSum n y M)
    (hc : probeCost n s y M ≤ 1) :
    ∀ g ∈ designValues n s, g ≤ (n:ℝ)^2/S^2 := by
  rintro g ⟨w,hw,hp⟩
  by_cases hg : 0 < g
  · obtain ⟨H,hH⟩ := moment_exists_inverse (attenuation_injective hr hg hp)
    have hl := probe_stability hn hH hs hw hg hp hy hS he hc
    have hv := sub_nonneg.mp (le_trans
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hl)
    rw [le_div_iff₀ (by positivity : 0 < S^2),mul_comm]
    exact (le_div_iff₀ hg).mp hv
  exact (not_lt.mp hg).trans (by positivity)

theorem probe_matching (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hy : ∀ j, 1 ≤ y j ∧ y j ≤ M) (hS : 0 < S) (he : S = probeSum n y M)
    (hc : probeCost n s y M ≤ 1)
    (hw : blockMass w = 1) (hH : momentInverse w H)
    (hb : ∀ j, dualMass w H j ≤ (S^2 - momentTrace H) * (s j - leverage w H j)) :
    IsGreatest (designValues n s) ((n:ℝ)^2/S^2) := by
  refine ⟨⟨w,hw,?_⟩,fun _ h => probe_bound hn hr hs hy hS he hc _ h⟩
  apply (attenuation_criterion hn hH hs (by positivity : 0 < (n:ℝ)^2/S^2)).mpr
  rwa [show (n:ℝ)^2/((n:ℝ)^2/S^2) = S^2 by field_simp]

theorem probe_uniform_bound (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hd : (n:ℝ) < ∑ j, s j) :
    ∀ g ∈ designValues n s, g ≤ ((∑ j, s j) - n)/((∑ j, s j) - n + 1) := by
  let d := (∑ j, s j) - n
  have hp : 0 < d := sub_pos.mpr hd
  let z := Real.sqrt ((d+1)/d)
  have hz : 1 ≤ z := by
    apply Real.one_le_sqrt.mpr
    rw [le_div_iff₀ hp]
    linarith
  have hq : z^2 = (d+1)/d := Real.sq_sqrt (by positivity)
  have hc : probeCost n s (fun _ => z) z = 1 := by
    unfold probeCost
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,hq]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [show ∑ j, s j = d + n by unfold d; ring]
    field_simp
    ring
  have hS : 0 < (n:ℝ)*z := mul_pos (by positivity) (by linarith)
  have he : (n:ℝ)*z = probeSum n (fun _ : Fin r => z) z := by simp [probeSum]
  have ha := probe_bound (y:=fun _ => z) hn hr hs (fun _ => ⟨hz,le_rfl⟩) hS he hc.le
  rw [mul_pow,hq,show (n:ℝ)^2/((n:ℝ)^2*((d+1)/d)) = d/(d+1) by field_simp] at ha
  exact ha

theorem frame_identity_inverse (hv : ∀ i k, momentEntry w i k = testEye n i k) :
    momentInverse w (testEye n) := by
  intro i
  funext k
  rw [moment_map_eye,hv]

theorem frame_unit_orthogonal (hv : ∀ i k, momentEntry w i k = testEye n i k)
    {j k : Fin r} (hj : probeMass w j = 1) (hne : j ≠ k) :
    (∑ i, w j i * w k i) = 0 := by
  have h := attenuation_leverage_eq (frame_identity_inverse hv) j
  have he : dualProbe w (testEye n) j = w j := by
    ext i
    simp [dualProbe,momentSamples,testEye,ite_mul]
  unfold leverage at h
  rw [he] at h
  have hu : momentSamples w (w j) j = 1 := by
    simpa [momentSamples,probeMass,sq] using hj
  have hl : (momentSamples w (w j) j)^2 + (momentSamples w (w j) k)^2 ≤
      ∑ l, (momentSamples w (w j) l)^2 := by
    rw [← Finset.sum_pair (f:=fun l => (momentSamples w (w j) l)^2) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [h,hu] at hl
  change momentSamples w (w j) k = 0
  nlinarith [sq_nonneg (momentSamples w (w j) k)]

def reserveProfile (n : ℕ) (s ell y : Fin r → ℝ) (M L : ℝ) :=
  (0 < L) ∧ (∑ j, ell j) = (n:ℝ) ∧ (∑ j, (y j ^ 2 - 1) * (s j - ell j)) = 1 ∧
  ∀ j, (0 < ell j ∧ ell j ≤ 1) ∧ (1 ≤ y j ∧ y j ≤ M) ∧
    (ell j = 1 ∨ y j = M) ∧ (L * ell j ≤ y j * (s j - ell j)) ∧
    (y j = 1 ∨ L * ell j = y j * (s j - ell j))

end FractionalRemoval

section

variable {n r : ℕ} {w v : Fin r → Fin n → ℝ} {H : Fin n → Fin n → ℝ}
    {s ell y : Fin r → ℝ} {M L S : ℝ}

theorem reserve_sum (hp : reserveProfile n s ell y M L) :
    probeSum n y M = ∑ j, y j * ell j := by
  have h (j : Fin r) : M - y j = M * ell j - y j * ell j := by
    rcases (hp.2.2.2 j).2.2.1 with hj|hj <;> simp [hj]
  unfold probeSum
  simp_rw [h,Finset.sum_sub_distrib,← Finset.mul_sum,hp.2.1]
  ring

theorem reserve_pos (hn : 0 < n) (hp : reserveProfile n s ell y M L) :
    0 < probeSum n y M := by
  rw [reserve_sum hp]
  have hh : (0:ℝ) < n := by positivity
  refine lt_of_lt_of_le hh ?_
  conv_lhs => rw [← hp.2.1]
  exact Finset.sum_le_sum fun j _ =>
    le_mul_of_one_le_left (hp.2.2.2 j).1.1.le (hp.2.2.2 j).2.1.1

theorem reserve_cost (hp : reserveProfile n s ell y M L) :
    probeCost n s y M = 1 := by
  have h (j : Fin r) : (y j ^ 2 - 1) * (s j - ell j) =
      (y j ^ 2 - 1) * (s j - 1) + (M^2-1) * (1 - ell j) := by
    rcases (hp.2.2.2 j).2.2.1 with hj|hj <;> rw [hj] <;> ring
  have hh := hp.2.2.1
  simp_rw [h, Finset.sum_add_distrib,← Finset.mul_sum] at hh
  rw [Finset.sum_sub_distrib,hp.2.1] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  unfold probeCost
  rw [mul_comm ((r:ℝ)-n)]
  exact hh

theorem reserve_balance (hp : reserveProfile n s ell y M L) :
    L * (probeSum n y M - ∑ j, ell j / y j) = 1 := by
  rw [reserve_sum hp,← Finset.sum_sub_distrib,Finset.mul_sum,← hp.2.2.1]
  apply Finset.sum_congr rfl
  intro j _
  have hy : 0 < y j := lt_of_lt_of_le zero_lt_one (hp.2.2.2 j).2.1.1
  rcases (hp.2.2.2 j).2.2.2.2 with hj | hj
  · rw [hj]
    ring
  field_simp
  linear_combination (y j^2 - 1) * hj

/-- A Parseval family has unit second moment. Every leverage below one
belongs to the common multiplier level. -/
def levelProbe (v : Fin r → Fin n → ℝ) (y : Fin r → ℝ) (S : ℝ) (j : Fin r) (i : Fin n) :=
  Real.sqrt (y j / S) * v j i

theorem level_mass (hS : 0 < S) (hy : ∀ j, 1 ≤ y j) (v : Fin r → Fin n → ℝ)
    (j : Fin r) : probeMass (levelProbe v y S) j = (y j / S) * probeMass v j := by
  have hz : 0 < y j := lt_of_lt_of_le zero_lt_one (hy j)
  simp [probeMass,levelProbe,mul_pow,Real.sq_sqrt (show 0 ≤ y j / S by positivity),Finset.mul_sum]

theorem level_unit (hp : reserveProfile n s ell y M L) (hs : 0 < S)
    (he : S = probeSum n y M) (hm : ∀ j, probeMass v j = ell j) :
    blockMass (levelProbe v y S) = 1 := by
  have hy : ∀ j, 1 ≤ y j := fun j => (hp.2.2.2 j).2.1.1
  change ∑ j, probeMass (levelProbe v y S) j = 1
  simp_rw [level_mass hs hy v,hm,div_mul_eq_mul_div,← Finset.sum_div,← reserve_sum hp,← he]
  exact div_self hs.ne'

theorem level_separation (hp : reserveProfile n s ell y M L)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    {j k : Fin r} (h : y j ≠ y k) : momentSamples v (v j) k = 0 := by
  have hjk : j ≠ k := fun e => h (congrArg y e)
  rcases (hp.2.2.2 j).2.2.1 with hj | hj
  · exact frame_unit_orthogonal hv ((hm j).trans hj) hjk
  have hk := (hp.2.2.2 k).2.2.1.resolve_right (fun e => h (hj.trans e.symm))
  change ∑ i, v j i * v k i = 0
  simpa only [mul_comm] using frame_unit_orthogonal hv ((hm k).trans hk) hjk.symm

theorem level_spans (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (hy : ∀ j, 1 ≤ y j) (hs : 0 < S) :
    Function.Injective (momentSamples (levelProbe v y S)) := by
  have hinj := moment_inverse_injective (frame_identity_inverse hv)
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  apply hinj
  rw [map_zero]
  funext j
  have hj : ∑ k, u k * (Real.sqrt (y j / S) * v j k) = 0 := congrFun hu j
  simp_rw [mul_left_comm (u _) (Real.sqrt _), ← Finset.mul_sum] at hj
  have hz : 0 < y j := lt_of_lt_of_le zero_lt_one (hy j)
  exact (mul_eq_zero.mp hj).resolve_left (by positivity)

theorem level_action (hp : reserveProfile n s ell y M L) (hs : 0 < S)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    (j : Fin r) :
    momentMap (levelProbe v y S) (v j) = (y j / S) • v j := by
  have hr (k : Fin r) (i : Fin n) :
      momentSamples (levelProbe v y S) (v j) k * levelProbe v y S k i =
      (y j / S) * (momentSamples v (v j) k * v k i) := by
    have hh : momentSamples (levelProbe v y S) (v j) k =
        Real.sqrt (y k / S) * momentSamples v (v j) k := by
      simp only [momentSamples,LinearMap.coe_mk,AddHom.coe_mk, levelProbe,
        mul_left_comm (v j _) (Real.sqrt _),Finset.mul_sum]
    rw [hh]
    by_cases he : y j = y k
    · have hy : 0 < y k := lt_of_lt_of_le zero_lt_one (hp.2.2.2 k).2.1.1
      rw [levelProbe,he]
      linear_combination (momentSamples v (v j) k * v k i) *
        Real.sq_sqrt (show 0 ≤ y k / S by positivity)
    · simp [level_separation hp hv hm he]
  funext i
  rw [moment_action]
  simp_rw [hr,← Finset.mul_sum,← moment_action]
  change _ * ∑ k, v j k * momentEntry v k i = _ * v j i
  simp [hv,testEye,mul_ite]

theorem level_dual (hp : reserveProfile n s ell y M L) (hs : 0 < S)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    (hH : momentInverse (levelProbe v y S) H) (j : Fin r) :
    dualProbe (levelProbe v y S) H j = (S / y j) • levelProbe v y S j := by
  apply moment_map_injective (moment_inverse_injective hH)
  rw [attenuation_dual hH,map_smul]
  have he : levelProbe v y S j = Real.sqrt (y j / S) • v j := rfl
  rw [he,map_smul,level_action hp hs hv hm]
  have hy : 0 < y j := lt_of_lt_of_le zero_lt_one (hp.2.2.2 j).2.1.1
  ext i
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp

theorem level_statistics (hp : reserveProfile n s ell y M L) (hs : 0 < S)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    (hH : momentInverse (levelProbe v y S) H) (j : Fin r) :
    leverage (levelProbe v y S) H j = ell j ∧
    dualMass (levelProbe v y S) H j = S * (ell j / y j) := by
  have he := level_dual hp hs hv hm hH j
  have hy : 0 < y j := lt_of_lt_of_le zero_lt_one (hp.2.2.2 j).2.1.1
  have hh := level_mass hs (fun k => (hp.2.2.2 k).2.1.1) v j
  rw [hm] at hh
  constructor
  · unfold leverage
    rw [he,map_smul,Pi.smul_apply,smul_eq_mul]
    have hj : momentSamples (levelProbe v y S) (levelProbe v y S j) j =
        probeMass (levelProbe v y S) j := by simp [momentSamples,probeMass,sq]
    rw [hj,hh]
    field_simp
  · unfold dualMass
    simp_rw [he,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    unfold probeMass at hh
    rw [hh]
    field_simp

theorem reserve_short (hn : 0 < n) (hr : 0 < r) (s : Fin r → ℝ) (h : r < n ∨
    (r = n ∧ ∃ j, s j = 1)) : IsGreatest (designValues n s) 0 := by
  refine ⟨⟨testAxis ⟨0,hr⟩ ⟨0,hn⟩,(trace_axis _ _ (testEye n)).1,
    fun _ _ _ => moment_loss_nonneg _ _⟩,?_⟩
  rintro g ⟨w,_,hp⟩
  by_contra! hg
  rcases h with hd | ⟨rfl,j,hj⟩
  · have hk : LinearMap.ker (momentSamples w) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt
        (by simpa only [Module.finrank_pi,Fintype.card_fin] using hd)
    exact hk (LinearMap.ker_eq_bot.mpr (attenuation_injective hr hg hp))
  let a := attenuate w j (s j)
  have hi : Function.Injective (momentSamples a) := by
    by_contra hz
    obtain ⟨R,hR,hv⟩ := (moment_singular hz).1
    exact hg.not_ge ((hp j R hR).trans hv.le)
  obtain ⟨H,hH⟩ := moment_exists_inverse hi
  have he : ∑ i, leverage a H i = ∑ _ : Fin r, (1:ℝ) := by
    simp [attenuation_sum_leverage hH]
  have hu := (Finset.sum_eq_sum_iff_of_le (fun i _ => attenuation_leverage hH i)).mp he j
    (Finset.mem_univ _)
  have hz : leverage a H j = 0 := by simp [leverage,momentSamples,a,attenuate,hj]
  exact zero_ne_one (hz.symm.trans hu)

/-! Necessity of the allocation, with arbitrary multiplicities of a level. -/

theorem reserve_above_one (hp : reserveProfile n s ell y M L) : 1 < M := by
  by_contra! h
  have hy (j : Fin r) : y j = 1 :=
    ((hp.2.2.2 j).2.1.2.trans h).antisymm (hp.2.2.2 j).2.1.1
  simpa [hy] using hp.2.2.1

theorem reserve_zero_gap (hn : 0 < n) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L) (he : S = probeSum n y M)
    (hw : blockMass w = 1) (hH : momentInverse w H)
    (hg : protects w s ((n:ℝ)^2/S^2)) :
    0 < S^2 - momentTrace H ∧
    ∀ j, probeGap w H s y M S (S^2 - momentTrace H) j = 0 := by
  have hS : 0 < S := he.symm ▸ reserve_pos hn hp
  have hb := (attenuation_criterion hn hH hs (by positivity : 0 < (n:ℝ)^2/S^2)).mp hg
  rw [show (n:ℝ)^2/((n:ℝ)^2/S^2) = S^2 by field_simp] at hb
  have ht := (attenuation_cost hn hH hs hb).1
  have hd := probe_gap_identity hH hw s y M (S^2 - momentTrace H) he
  rw [reserve_cost hp,sub_self,mul_zero,add_zero] at hd
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (fun j _ => probe_gap_nonneg hH (fun i => (hp.2.2.2 i).2.1) hS ht hb j)).mp
    (hd.symm.trans (by ring))
  exact ⟨ht,fun j => h0 j (Finset.mem_univ _)⟩

theorem reserve_stationary (hn : 0 < n) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L) (he : S = probeSum n y M)
    (hw : blockMass w = 1) (hH : momentInverse w H)
    (hg : protects w s ((n:ℝ)^2/S^2)) (j : Fin r) :
    (∀ i, y j * dualProbe w H j i = S * w j i) ∧
    (y j < M → leverage w H j = 1) ∧
    (1 < y j → dualMass w H j = (S^2 - momentTrace H) * (s j - leverage w H j)) := by
  obtain ⟨ht,hz⟩ := reserve_zero_gap hn hs hp he hw hH hg
  have hS : 0 < S := he.symm ▸ reserve_pos hn hp
  have hb := (attenuation_criterion hn hH hs (by positivity : 0 < (n:ℝ)^2/S^2)).mp hg j
  rw [show (n:ℝ)^2/((n:ℝ)^2/S^2) = S^2 by field_simp] at hb
  obtain ⟨hl,hu⟩ := (hp.2.2.2 j).2.1
  have hq := pow_le_pow_left₀ (le_trans zero_le_one hl) hu 2
  have ha := sub_nonneg.mpr (attenuation_leverage hH j)
  have hb' := sub_nonneg.mpr hb
  have hc := mul_nonneg ht.le (sub_nonneg.mpr hq)
  have hd := mul_nonneg (by positivity : 0 ≤ 2*S) (sub_nonneg.mpr hu)
  have hf := mul_nonneg (add_nonneg hd hc) ha
  have hi := mul_nonneg (by nlinarith : 0 ≤ y j^2 - 1) hb'
  have hj : 0 ≤ ∑ i, (y j * dualProbe w H j i - S * w j i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzj := hz j
  unfold probeGap at hzj
  refine ⟨?_,?_,?_⟩
  · have hv := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (f:=fun i => (y j * dualProbe w H j i - S * w j i)^2) (fun _ _ => sq_nonneg _)).mp
      (le_antisymm (by linarith only [hzj,hf,hi]) hj)
    intro i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hv i (Finset.mem_univ _)))
  · intro hm
    refine (attenuation_leverage hH j).eq_of_not_lt fun h => ?_
    have hp' := mul_pos (add_pos_of_pos_of_nonneg
      (mul_pos (by positivity : 0 < 2*S) (sub_pos.mpr hm)) hc) (sub_pos.mpr h)
    linarith only [hzj,hj,hi,hp']
  intro hm
  refine hb.eq_of_not_lt fun h => ?_
  have hp' := mul_pos (by nlinarith : 0 < y j^2 - 1) (sub_pos.mpr h)
  linarith only [hzj,hj,hf,hp']

theorem reserve_mass_relations {j : Fin r} (hs : ∀ i, y j * dualProbe w H j i = S * w j i) :
    S * leverage w H j = y j * dualMass w H j ∧
    S * probeMass w j = y j * leverage w H j := by
  change S * (∑ i, dualProbe w H j i * w j i) = y j * (∑ i, (dualProbe w H j i)^2) ∧
    S * (∑ i, (w j i)^2) = y j * (∑ i, dualProbe w H j i * w j i)
  simp_rw [Finset.mul_sum]
  constructor
  · exact Finset.sum_congr rfl fun i _ => by
      rw [sq,← mul_assoc (y j),hs]
      ring
  exact Finset.sum_congr rfl fun i _ => by rw [sq,← mul_assoc (y j),hs,mul_assoc]

theorem reserve_leverage (hn : 0 < n) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L) (he : S = probeSum n y M)
    (hw : blockMass w = 1) (hH : momentInverse w H)
    (hg : protects w s ((n:ℝ)^2/S^2)) (j : Fin r) : leverage w H j = ell j := by
  have hS : 0 < S := he.symm ▸ reserve_pos hn hp
  let t := S^2 - momentTrace H
  have ht : 0 < t := (reserve_zero_gap hn hs hp he hw hH hg).1
  have hM := reserve_above_one hp
  have hz : 0 < S + M * t := by
    have h0 : 0 < M := by linarith
    positivity
  have ha (k : Fin r) : leverage w H k = ell k ∨
      (S + M * t) * (leverage w H k - ell k) = (L*t - S)*ell k := by
    obtain ⟨hu,h1,h2⟩ := reserve_stationary hn hs hp he hw hH hg k
    rcases (hp.2.2.2 k).2.1.2.eq_or_lt with hy|hy
    · have hv := (reserve_mass_relations hu).1
      rw [h2 (hy.symm ▸ hM),hy] at hv
      have hl := (hp.2.2.2 k).2.2.2.2.resolve_left (by linarith)
      rw [hy] at hl
      right
      change S * leverage w H k = M * (t * (s k - leverage w H k)) at hv
      linear_combination hv - t * hl
    · exact Or.inl ((h1 hy).trans ((hp.2.2.2 k).2.2.1.resolve_right hy.ne).symm)
  have hsum := (attenuation_sum_leverage hH).trans hp.2.1.symm
  rcases le_total (L*t) S with h|h
  · have hl (k : Fin r) : leverage w H k ≤ ell k := by
      rcases ha k with e|e
      · exact e.le
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ hz
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hp.2.2.2 k).1.1.le
    exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hl k)).mp hsum j (Finset.mem_univ _)
  have hl (k : Fin r) : ell k ≤ leverage w H k := by
    rcases ha k with e|e
    · exact e.ge
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hz
    rw [e]
    exact mul_nonneg (sub_nonneg.mpr h) (hp.2.2.2 k).1.1.le
  exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => hl k)).mp hsum.symm j (Finset.mem_univ _)).symm

theorem reserve_unique_masses (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L) (he : S = probeSum n y M)
    (hw : blockMass w = 1) (hg : protects w s ((n:ℝ)^2/S^2)) (j : Fin r) :
    probeMass w j = y j * ell j / S := by
  have hS : 0 < S := he.symm ▸ reserve_pos hn hp
  obtain ⟨H,hH⟩ := moment_exists_inverse (attenuation_injective hr (by positivity) hg)
  have hv := reserve_mass_relations (reserve_stationary hn hs hp he hw hH hg j).1
  rw [eq_div_iff hS.ne', mul_comm, hv.2, reserve_leverage hn hs hp he hw hH hg]

/-- Every optimal block factors through the same prescribed-norm problem.
The frame itself is free up to its Parseval and row mass constraints. -/
theorem reserve_all_designs (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L) (he : S = probeSum n y M) :
    blockMass w = 1 ∧ protects w s ((n:ℝ)^2/S^2) ↔
      ∃ v : Fin r → Fin n → ℝ, (∀ i k, momentEntry v i k = testEye n i k) ∧
        (∀ j, probeMass v j = ell j) ∧ w = levelProbe v y S := by
  have hS : 0 < S := he.symm ▸ reserve_pos hn hp
  have hy (j : Fin r) : 0 < y j := lt_of_lt_of_le zero_lt_one (hp.2.2.2 j).2.1.1
  constructor
  · rintro ⟨hw,hg⟩
    obtain ⟨H,hH⟩ := moment_exists_inverse (attenuation_injective hr (by positivity) hg)
    let v (j : Fin r) (i : Fin n) := Real.sqrt (S / y j) * w j i
    have hv (j : Fin r) (i k : Fin n) :
        v j i * v j k = dualProbe w H j i * w j k := by
      have hz := hy j
      have hm := (reserve_stationary hn hs hp he hw hH hg j).1 i
      have hd : S / y j * w j i = dualProbe w H j i := by
        rw [div_mul_eq_mul_div,div_eq_iff hz.ne',mul_comm (dualProbe _ _ _ _),hm]
      unfold v
      rw [show ∀ a b c : ℝ, a*b*(a*c) = a^2*b*c from fun a b c => by ring,
        Real.sq_sqrt (by positivity),hd]
    refine ⟨v,?_,?_,?_⟩
    · intro i k
      unfold momentEntry
      simp_rw [hv,dualProbe,← moment_action,hH i]
    · intro j
      rw [← reserve_leverage hn hs hp he hw hH hg j]
      change (∑ i, v j i ^ 2) = ∑ i, dualProbe w H j i * w j i
      simp_rw [sq,hv]
    funext j i
    have hz := hy j
    unfold levelProbe v
    rw [← mul_assoc,← Real.sqrt_mul (by positivity),
      show y j / S * (S / y j) = 1 by field_simp,Real.sqrt_one,one_mul]
  rintro ⟨v,hv,hm,rfl⟩
  have hw := level_unit hp hS he hm
  obtain ⟨H,hH⟩ := moment_exists_inverse
    (level_spans hv (fun j => (hp.2.2.2 j).2.1.1) hS)
  have hh := level_statistics hp hS hv hm hH
  have hT : momentTrace H = S * ∑ j, ell j / y j := by
    rw [← attenuation_sum_dual hH]
    simp_rw [fun j => (hh j).2,← Finset.mul_sum]
  have ht : S^2 - momentTrace H = S/L := by
    rw [hT]
    have hl := hp.1
    rw [eq_div_iff hl.ne']
    subst S
    linear_combination probeSum n y M * reserve_balance hp
  refine ⟨hw,(attenuation_criterion hn hH hs (by positivity : 0 < (n:ℝ)^2/S^2)).mpr ?_⟩
  rw [show (n:ℝ)^2/((n:ℝ)^2/S^2) = S^2 by field_simp, ht]
  intro j
  rw [(hh j).1,(hh j).2,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (hy j) hp.1]
  nlinarith only [mul_le_mul_of_nonneg_left (hp.2.2.2 j).2.2.2.1 hS.le]

theorem level_attains (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j) :
    IsGreatest (designValues n s) ((n:ℝ)^2/(probeSum n y M)^2) := by
  have hu := probe_bound hn hr hs (fun j => (hp.2.2.2 j).2.1)
    (reserve_pos hn hp) rfl (reserve_cost hp).le
  exact ⟨⟨levelProbe v y (probeSum n y M),
    (reserve_all_designs hn hr hs hp rfl).mpr ⟨v,hv,hm,rfl⟩⟩,fun _ h => hu _ h⟩

/-! The least observed direction of an arbitrary real reaction map. -/

def vectorMass (x : Fin n → ℝ) := ∑ i, (x i)^2

def samplePower (w : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :=
  vectorMass (momentSamples w x)

def directionSafe (w : Fin r → Fin n → ℝ) (s : Fin r → ℝ) (d : ℝ) :=
  ∀ j x, d * vectorMass x ≤ samplePower (attenuate w j (s j)) x

def floorValues (n : ℕ) (s : Fin r → ℝ) : Set ℝ :=
  {d | ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧ directionSafe w s d}

def floorTerm (z a : ℝ) := z * a / (z - a)

def floorTotal (s ell : Fin r → ℝ) := ∑ j, floorTerm (s j) (ell j)

def floorLevel (n : ℕ) (s ell : Fin r → ℝ) (q : ℝ) :=
  1 < q ∧ (∑ j, ell j) = (n:ℝ) ∧ ∀ j, ell j = min 1 (s j / q)

theorem sample_pair (w : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    samplePower w x = ∑ i, x i * momentMap w x i := by
  simp only [samplePower,vectorMass,pow_two,moment_inner]

theorem sample_loss (w : Fin r → Fin n → ℝ) (x : Fin n → ℝ)
    (j : Fin r) {z : ℝ} (hz : 1 ≤ z) :
    samplePower (attenuate w j z) x =
    samplePower w x - (momentSamples w x j)^2/z := by
  rw [sample_pair,sample_pair]
  simp_rw [attenuation_map w j hz,mul_sub,Finset.sum_sub_distrib]
  congr 1
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  congr 1
  rw [sq]
  conv_rhs => rhs; change (∑ k, x k * w j k)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem floor_basic {q : ℝ} (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q) (j : Fin r) :
    (0 < ell j ∧ ell j ≤ 1) ∧ ell j < s j ∧
    (ell j = 1 ∨ s j = q * ell j) ∧ q * ell j ≤ s j := by
  have hq := hl.1
  have hq' : 0 < q := by linarith
  have hj := hs j
  have ht : 0 < s j := by linarith
  have hh : s j / q < s j := (div_lt_self ht hq)
  rw [hl.2.2 j]
  rcases le_total (s j / q) 1 with h|h
  · rw [min_eq_right h]
    have he : q * (s j / q) = s j := by field_simp
    exact ⟨⟨by positivity,h⟩,hh,Or.inr he.symm,he.le⟩
  rw [min_eq_left h]
  exact ⟨⟨by norm_num,le_rfl⟩,h.trans_lt hh,Or.inl rfl,by simpa using (le_div_iff₀ hq').mp h⟩

variable {q d : ℝ}

theorem floor_total_pos (hn : 0 < n) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q) :
    0 < floorTotal s ell := by
  have hp (j : Fin r) : 0 < floorTerm (s j) (ell j) := by
    have he := floor_basic hs hl j
    exact div_pos (mul_pos (lt_of_lt_of_le zero_lt_one (hs j)) he.1.1) (sub_pos.mpr he.2.1)
  have hn' : (0:ℝ) < n := by positivity
  have he := hl.2.1
  rw [← he] at hn'
  have hr : 0 < r := by
    by_contra! h
    have hz : r = 0 := Nat.eq_zero_of_le_zero h
    subst r
    simp at hn'
  exact Finset.sum_pos' (fun i _ => (hp i).le) ⟨⟨0,hr⟩,Finset.mem_univ _,hp _⟩

theorem floor_direction_spans (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hd : 0 < d) (hw : directionSafe w s d) :
    Function.Injective (momentSamples w) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  let j : Fin r := ⟨0,hr⟩
  have hj := hw j x
  rw [sample_loss w x j (hs j),hx] at hj
  have hz : samplePower w x = 0 := by simp [samplePower,hx,vectorMass]
  have he : vectorMass x ≤ 0 := by
    have ht : d * vectorMass x ≤ 0 := by simpa [hz] using hj
    exact nonpos_of_mul_nonpos_right ht hd
  have h0 : vectorMass x = 0 := he.antisymm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  funext k
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _)).mp h0 k (Finset.mem_univ _)
  simpa using ha

theorem floor_cauchy (w : Fin r → Fin n → ℝ) (H : Fin n → Fin n → ℝ) (j : Fin r) :
    leverage w H j ^ 2 ≤ dualMass w H j * probeMass w j :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (dualProbe w H j) (w j)

theorem floor_probe_necessary (hs : ∀ j, 1 ≤ s j) (hd : 0 < d)
    (hw : directionSafe w s d) (hH : momentInverse w H) (j : Fin r) :
    leverage w H j < s j ∧
      d * floorTerm (s j) (leverage w H j) ≤ probeMass w j := by
  let a := leverage w H j
  let b := dualMass w H j
  let p := probeMass w j
  have hz : 0 < s j := lt_of_lt_of_le zero_lt_one (hs j)
  have ha : 0 ≤ a := by
    unfold a
    rw [← attenuation_leverage_eq hH j]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : a^2 ≤ b * p := floor_cauchy w H j
  have hu := hw j (dualProbe w H j)
  rw [sample_loss _ _ _ (hs j)] at hu
  have he : samplePower w (dualProbe w H j) = a := attenuation_leverage_eq hH j
  rw [he] at hu
  change d * b ≤ a - a^2 / s j at hu
  change a < s j ∧ d * floorTerm (s j) a ≤ p
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    simpa [floorTerm] using And.intro hz hm
  have hb : 0 < b := pos_of_mul_pos_left ((sq_pos_of_pos h).trans_le hc) hm
  have ht : d * b * s j ≤ a * (s j - a) := by
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ hz] at hu
    linarith only [hu]
  have ht' := pos_of_mul_pos_right ((mul_pos (mul_pos hd hb) hz).trans_le ht) h.le
  refine ⟨sub_pos.mp ht',?_⟩
  rw [floorTerm,← mul_div_assoc,div_le_iff₀ ht']
  apply le_of_mul_le_mul_left _ h
  calc
    a * (d * (s j * a)) = d * s j * a^2 := by ring
    _ ≤ d * s j * (b * p) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = d * b * s j * p := by ring
    _ ≤ a * (s j - a) * p := mul_le_mul_of_nonneg_right ht hm
    _ = a * (p * (s j - a)) := by ring

def floorConvexityGap (z l a : ℝ) := z^2 * (a-l)^2 / ((z-l)^2*(z-a))

theorem floor_square {z l a : ℝ} (hl : l < z) (ha : a < z) :
    floorTerm z a = floorTerm z l + (z/(z-l))^2 * (a-l) + floorConvexityGap z l a := by
  have h1 := sub_pos.mpr hl
  have h2 := sub_pos.mpr ha
  unfold floorTerm floorConvexityGap
  field_simp
  ring

theorem floor_support {z l a : ℝ} (hq : 1 < q) (hz : 0 < z) (hl : l < z)
    (ha : a < z) (hu : a ≤ 1) (hv : q * l ≤ z) (hc : l = 1 ∨ z = q * l) :
    floorTerm z l + (q/(q-1))^2 * (a-l) + floorConvexityGap z l a ≤ floorTerm z a := by
  rw [floor_square hl ha]
  have hq' := sub_pos.mpr hq
  have h1 := sub_pos.mpr hl
  rcases hc with he|he
  · have hle : z / (z-l) ≤ q / (q-1) := by
      rw [div_le_div_iff₀ h1 hq']
      linarith only [hv]
    have hpow := pow_le_pow_left₀ (by positivity) hle 2
    have hneg : a-l ≤ 0 := by rw [he]; linarith
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonpos_right hpow hneg) _) _
  have hratio : z/(z-l) = q/(q-1) := by
    rw [div_eq_div_iff h1.ne' hq'.ne']
    linarith only [he]
  rw [hratio]

theorem floor_support_total (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hH : momentInverse w H) (ha : ∀ j, leverage w H j < s j) :
    floorTotal s ell + ∑ j, floorConvexityGap (s j) (ell j) (leverage w H j) ≤
      floorTotal s (leverage w H) := by
  have hk (j : Fin r) := floor_support hl.1 (lt_of_lt_of_le zero_lt_one (hs j))
    (floor_basic hs hl j).2.1 (ha j) (attenuation_leverage hH j)
    (floor_basic hs hl j).2.2.2 (floor_basic hs hl j).2.2.1
  have he := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hk j
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib,
      attenuation_sum_leverage hH,hl.2.1,sub_self,mul_zero,add_zero] at he
  exact he

theorem floor_budget (hs : ∀ j, 1 ≤ s j) (hd : 0 < d)
    (hw : directionSafe w s d) (hH : momentInverse w H) (hu : blockMass w = 1) :
    d * floorTotal s (leverage w H) ≤ 1 := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    (floor_probe_necessary hs hd hw hH j).2
  rw [← Finset.mul_sum] at he
  exact he.trans hu.le

theorem floor_stability (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hd : 0 < d) (hw : directionSafe w s d) (hH : momentInverse w H)
    (hu : blockMass w = 1) :
    (∑ j, floorConvexityGap (s j) (ell j) (leverage w H j)) ≤ 1/d - floorTotal s ell := by
  have ht := floor_support_total hs hl hH fun j => (floor_probe_necessary hs hd hw hH j).1
  rw [le_sub_iff_add_le,add_comm,le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_left ht hd.le).trans (floor_budget hs hd hw hH hu)

theorem floor_bound (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) : ∀ d ∈ floorValues n s, d ≤ 1/floorTotal s ell := by
  rintro d ⟨w,hu,hw⟩
  have hp := floor_total_pos hn hs hl
  by_cases hd : 0 < d
  · obtain ⟨H,hH⟩ := moment_exists_inverse (floor_direction_spans hr hs hd hw)
    have ht := floor_stability hs hl hd hw hH hu
    have h0 (j : Fin r) : 0 ≤ floorConvexityGap (s j) (ell j) (leverage w H j) := by
      have hh := sub_pos.mpr (floor_probe_necessary hs hd hw hH j).1
      unfold floorConvexityGap
      positivity
    have hb := sub_nonneg.mp ((Finset.sum_nonneg fun j _ => h0 j).trans ht)
    rw [le_div_iff₀ hp,mul_comm]
    exact (le_div_iff₀ hd).mp hb
  exact (not_lt.mp hd).trans (by positivity)

theorem floor_unique_masses (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hu : blockMass w = 1)
    (hw : directionSafe w s (1/floorTotal s ell)) (j : Fin r) :
    probeMass w j = 1/floorTotal s ell * floorTerm (s j) (ell j) := by
  have hD := floor_total_pos hn hs hl
  have hd : 0 < 1/floorTotal s ell := by positivity
  obtain ⟨H,hH⟩ := moment_exists_inverse (floor_direction_spans hr hs hd hw)
  have hb := floor_probe_necessary hs hd hw hH
  have ht := floor_stability hs hl hd hw hH hu
  rw [one_div,one_div,inv_inv,sub_self] at ht
  have hpos (k : Fin r) : 0 ≤ floorConvexityGap (s k) (ell k) (leverage w H k) := by
    have hh := sub_pos.mpr (hb k).1
    unfold floorConvexityGap
    positivity
  have ha (k : Fin r) : leverage w H k = ell k := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp
      (ht.antisymm (Finset.sum_nonneg fun i _ => hpos i)) k (Finset.mem_univ _)
    have hk := lt_of_lt_of_le zero_lt_one (hs k)
    have hv := sub_pos.mpr (hb k).1
    have hz := sub_pos.mpr (floor_basic hs hl k).2.1
    by_contra hne
    have hc := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    unfold floorConvexityGap at he
    exact (show 0 < (s k)^2 * (leverage w H k - ell k)^2 /
        ((s k - ell k)^2 * (s k - leverage w H k)) by positivity).ne he.symm
  have hle (i : Fin r) : 1/floorTotal s ell * floorTerm (s i) (ell i) ≤ probeMass w i := by
    rw [← ha i]
    exact (hb i).2
  have he : (∑ i, 1/floorTotal s ell * floorTerm (s i) (ell i)) = ∑ i, probeMass w i := by
    rw [← Finset.mul_sum]
    change 1 / floorTotal s ell * floorTotal s ell = blockMass w
    exact (div_mul_cancel₀ _ hD.ne').trans hu.symm
  exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp he j (Finset.mem_univ _)).symm

theorem floor_short (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (h : r < n ∨ (r = n ∧ ∃ j, s j = 1)) : IsGreatest (floorValues n s) 0 := by
  refine ⟨⟨testAxis ⟨0,hr⟩ ⟨0,hn⟩,(trace_axis _ _ (testEye n)).1,?_⟩,?_⟩
  · intro j x
    rw [zero_mul]
    unfold samplePower vectorMass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rintro d ⟨w,hu,hw⟩
  by_contra! hd
  have hi := floor_direction_spans hr hs hd hw
  rcases h with hl | ⟨rfl,j,hj⟩
  · have hk : LinearMap.ker (momentSamples w) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt
        (by simpa only [Module.finrank_pi,Fintype.card_fin] using hl)
    exact hk (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨H,hH⟩ := moment_exists_inverse hi
  have he : ∑ i, leverage w H i = ∑ _ : Fin r, (1:ℝ) := by
    simp [attenuation_sum_leverage hH]
  have ha := (Finset.sum_eq_sum_iff_of_le (fun i _ => attenuation_leverage hH i)).mp he j
    (Finset.mem_univ _)
  exact (floor_probe_necessary hs hd hw hH j).1.ne (ha.trans hj.symm)

end

section

/-! Finite real Parseval frames with prescribed squared row lengths. -/

section PrescribedLengths

variable {n r : ℕ}

def frameInterior (ell : Fin r → ℝ) :=
  Finset.univ.filter fun j => 0 < ell j ∧ ell j < 1

theorem frame_interior_iff (ell : Fin r → ℝ) (j : Fin r) :
    j ∈ frameInterior ell ↔ 0 < ell j ∧ ell j < 1 := by
  simp [frameInterior]

theorem frame_binary_count (ell : Fin r → ℝ) :
    (∑ j, if ell j = 1 then (1:ℝ) else 0) =
      ((Finset.univ.filter fun j => ell j = 1).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

theorem frame_binary (ell : Fin r → ℝ) (hb : ∀ j, ell j = 0 ∨ ell j = 1)
    (he : ∑ j, ell j = (n:ℝ)) :
    ∃ v : Fin r → Fin n → ℝ, (∀ i k, momentEntry v i k = testEye n i k) ∧
      ∀ j, probeMass v j = ell j := by
  let S := Finset.univ.filter fun j => ell j = 1
  have hc : (S.card : ℝ) = n := by
    rw [← he]
    refine (frame_binary_count ell).symm.trans (Finset.sum_congr rfl ?_)
    intro j _
    rcases hb j with hj|hj <;> simp [hj]
  have hs : S.card = n := by exact_mod_cast hc
  let e : Fin n ≃ ↥S := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hs])
  let f := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let v := fun (j : Fin r) (i : Fin n) => if f i = j then (1:ℝ) else 0
  refine ⟨v,?_,?_⟩
  · intro i k
    simp [momentEntry,v,testEye,hf.eq_iff,eq_comm]
  intro j
  rcases hb j with hj|hj
  · have hx (i : Fin n) : f i ≠ j := by
      intro h
      have hi : ell (f i) = 1 := (Finset.mem_filter.mp (e i).property).2
      rw [h,hj] at hi
      exact zero_ne_one hi
    simp [probeMass,v,hx,hj]
  · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hmem⟩
    have hji : f i = j := congrArg Subtype.val hi
    rw [hj,← hji]
    simp [probeMass,v,hf.eq_iff,ite_pow]

theorem frame_fractional_pair (ell : Fin r → ℝ)
    (hb : ∀ j, 0 ≤ ell j ∧ ell j ≤ 1) (he : ∑ j, ell j = (n:ℝ)) :
    (∀ j, ell j = 0 ∨ ell j = 1) ∨
      ∃ j k, j ≠ k ∧ j ∈ frameInterior ell ∧ k ∈ frameInterior ell := by
  by_cases h : ∀ j, ell j = 0 ∨ ell j = 1
  · exact Or.inl h
  right
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hj₀ := (hb j).1.lt_of_ne (Ne.symm fun h' => hj (Or.inl h'))
  have hj₁ := (hb j).2.lt_of_ne (fun h' => hj (Or.inr h'))
  by_cases h' : ∀ k, j ≠ k → ell k = 0 ∨ ell k = 1
  · let S := Finset.univ.filter fun k => ell k = 1
    have hs : (n:ℝ) = S.card + ell j := by
      calc
        (n:ℝ) = ∑ k, ell k := he.symm
        _ = ∑ k, ((if ell k = 1 then (1:ℝ) else 0) +
             (if k = j then ell j else 0)) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : j = k
          · subst k
            simp [hj₁.ne]
          rcases h' k hk with hv|hv <;> simp [hv,Ne.symm hk]
        _ = _ := by rw [Finset.sum_add_distrib,frame_binary_count]; simp [S]
    have hlt : (S.card:ℝ) < n := by linarith only [hs,hj₀]
    have hnat : S.card < n := by exact_mod_cast hlt
    have hle : (S.card:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hnat
    linarith only [hle,hs,hj₁]
  obtain ⟨k,hk⟩ := not_forall.mp h'
  have hne : j ≠ k := fun heq => hk (fun hne => False.elim (hne heq))
  have hk₀ := (hb k).1.lt_of_ne (Ne.symm fun h0 => hk (fun _ => Or.inl h0))
  have hk₁ := (hb k).2.lt_of_ne (fun h1 => hk (fun _ => Or.inr h1))
  exact ⟨j,k,hne,(frame_interior_iff _ _).mpr ⟨hj₀,hj₁⟩,
    (frame_interior_iff _ _).mpr ⟨hk₀,hk₁⟩⟩

theorem frame_pair_sum {j k : Fin r} (hne : j ≠ k) {f g : Fin r → ℝ}
    (hoff : ∀ l, l ≠ j → l ≠ k → f l = g l) (hs : f j + f k = g j + g k) :
    ∑ l, f l = ∑ l, g l := by
  calc
    _ = ∑ l, (g l + (if l = j then f j - g j else 0) +
        (if l = k then f k - g k else 0)) := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hj : l = j
      · subst l
        simp [hne]
      by_cases hk : l = k
      · subst l
        simp [hne.symm]
      simp [hj,hk,hoff l hj hk]
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      linarith only [hs]

theorem frame_boundary_values {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    ∃ X Y : ℝ, (0 ≤ Y ∧ Y < x) ∧ (x < X ∧ X ≤ 1) ∧ X + Y = x + y ∧ (X = 1 ∨ Y = 0) := by
  by_cases h : x + y ≤ 1
  · exact ⟨x+y,0,⟨le_rfl,hx.1⟩,⟨lt_add_of_pos_right _ hy.1,h⟩,add_zero _,Or.inr rfl⟩
  exact ⟨1,x+y-1,⟨by linarith,by linarith [hy.2]⟩,⟨hx.2,le_rfl⟩,by ring,Or.inl rfl⟩

theorem frame_mix_coefficients {x y X Y : ℝ} (hy : Y < x) (hx : x < X) (hs : X + Y = x + y) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ a^2 * X + b^2 * Y = x ∧ b^2 * X + a^2 * Y = y := by
  have h : 0 < X - Y := sub_pos.mpr (hy.trans hx)
  let t := (x - Y) / (X - Y)
  have ht : 0 ≤ t := div_nonneg (sub_pos.mpr hy).le h.le
  have hu : 0 ≤ 1 - t := by
    rw [sub_nonneg, show t = (x - Y) / (X - Y) from rfl, div_le_iff₀ h]
    linarith
  have he : t * (X - Y) = x - Y := div_mul_cancel₀ _ h.ne'
  refine ⟨Real.sqrt t,Real.sqrt (1-t),?_⟩
  rw [Real.sq_sqrt ht,Real.sq_sqrt hu]
  exact ⟨by ring,by linarith only [he],by linarith only [hs,he]⟩

theorem frame_boundary_orthogonal {v : Fin r → Fin n → ℝ}
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    {j k : Fin r} (hne : j ≠ k) (h : probeMass v j = 1 ∨ probeMass v k = 0) :
    ∑ i, v j i * v k i = 0 := by
  rcases h with h|h
  · exact frame_unit_orthogonal hv h hne
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (f:=fun i => (v k i)^2) fun i _ => sq_nonneg _).mp h
  have he (i : Fin n) : v k i = 0 := by simpa using hz i (Finset.mem_univ _)
  simp [he]

theorem frame_mix_mass {u v : Fin n → ℝ} (ho : ∑ i, u i * v i = 0) (a b : ℝ) :
    ∑ i, (a * u i + b * v i)^2 = a^2 * (∑ i, (u i)^2) + b^2 * (∑ i, (v i)^2) := by
  calc
    _ = a^2 * (∑ i, (u i)^2) + b^2 * (∑ i, (v i)^2) +
        2 * a * b * (∑ i, u i * v i) := by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [ho,mul_zero,add_zero]

def frameMix (v : Fin r → Fin n → ℝ) (j k : Fin r) (a b : ℝ) (p : Fin r) (i : Fin n) :=
  if p = j then a * v j i + b * v k i
  else if p = k then -b * v j i + a * v k i
  else v p i

theorem frame_mix_preserves {v : Fin r → Fin n → ℝ}
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    {j k : Fin r} (hne : j ≠ k) {a b : ℝ} (hab : a^2 + b^2 = 1) (i l : Fin n) :
    momentEntry (frameMix v j k a b) i l = testEye n i l := by
  rw [← hv i l]
  unfold momentEntry
  refine frame_pair_sum hne (fun p hp hq => by simp [frameMix,hp,hq]) ?_
  simp only [frameMix,ite_true,ite_false,hne.symm]
  linear_combination (v j i * v j l + v k i * v k l) * hab

theorem frame_boundary_shrink {ell t : Fin r → ℝ} {j k : Fin r}
    (hj : j ∈ frameInterior ell) (hk : k ∈ frameInterior ell)
    (hoff : ∀ p, p ≠ j → p ≠ k → t p = ell p) (hb : t j = 1 ∨ t k = 0) :
    (frameInterior t).card < (frameInterior ell).card := by
  have hsub : frameInterior t ⊆ frameInterior ell := by
    intro p hp
    by_cases h : p = j
    · exact h.symm ▸ hj
    by_cases h' : p = k
    · exact h'.symm ▸ hk
    rw [frame_interior_iff] at hp ⊢
    rwa [hoff p h h'] at hp
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  rcases hb with hb|hb
  · exact ⟨j,hj,by simp [frame_interior_iff,hb]⟩
  exact ⟨k,hk,by simp [frame_interior_iff,hb]⟩

theorem frame_mix_restore {ell t : Fin r → ℝ} {j k : Fin r} (hne : j ≠ k)
    (hoff : ∀ p, p ≠ j → p ≠ k → t p = ell p)
    (hs : t j + t k = ell j + ell k) (hb : t j = 1 ∨ t k = 0)
    (hlo : t k < ell j) (hhi : ell j < t j)
    {v : Fin r → Fin n → ℝ} (hv : ∀ i l, momentEntry v i l = testEye n i l)
    (hm : ∀ p, probeMass v p = t p) :
    ∃ u : Fin r → Fin n → ℝ, (∀ i l, momentEntry u i l = testEye n i l) ∧
      ∀ p, probeMass u p = ell p := by
  obtain ⟨a,b,hab,hx,hy⟩ := frame_mix_coefficients hlo hhi hs
  have ho := frame_boundary_orthogonal hv hne (by rw [hm,hm]; exact hb)
  refine ⟨frameMix v j k a b,frame_mix_preserves hv hne hab,?_⟩
  intro p
  by_cases hp : p = j
  · subst p
    simp only [probeMass,frameMix,ite_true]
    rw [frame_mix_mass ho]
    change a^2 * probeMass v j + b^2 * probeMass v k = ell j
    rw [hm,hm,hx]
  by_cases hq : p = k
  · subst p
    simp only [probeMass,frameMix,ite_true,ite_false,hne.symm]
    rw [frame_mix_mass ho,neg_sq]
    change b^2 * probeMass v j + a^2 * probeMass v k = ell k
    rw [hm,hm,hy]
  simp only [probeMass,frameMix,hp,hq,ite_false]
  exact (hm p).trans (hoff p hp hq)

/-- The diagonal of a real projection of rank n can be prescribed anywhere
in the unit cube on the hyperplane of coordinate sum n. -/
theorem frame_realization {n r : ℕ} (ell : Fin r → ℝ)
    (hb : ∀ j, 0 ≤ ell j ∧ ell j ≤ 1) (he : ∑ j, ell j = (n:ℝ)) :
    ∃ v : Fin r → Fin n → ℝ, (∀ i k, momentEntry v i k = testEye n i k) ∧
      ∀ j, probeMass v j = ell j := by
  generalize hd : (frameInterior ell).card = d
  induction d using Nat.strong_induction_on generalizing ell with
  | ind d ih =>
    rcases frame_fractional_pair ell hb he with h|⟨j,k,hne,hj,hk⟩
    · exact frame_binary ell h he
    obtain ⟨X,Y,⟨hY,hlo⟩,⟨hhi,hX⟩,hs,hw⟩ :=
      frame_boundary_values ((frame_interior_iff _ _).mp hj) ((frame_interior_iff _ _).mp hk)
    let t := fun p => if p = j then X else if p = k then Y else ell p
    have htj : t j = X := by simp [t]
    have htk : t k = Y := by simp [t,hne.symm]
    have hoff (p : Fin r) (hp : p ≠ j) (hq : p ≠ k) : t p = ell p := by simp [t,hp,hq]
    have hsum : t j + t k = ell j + ell k := by rwa [htj,htk]
    have hbound : t j = 1 ∨ t k = 0 := by rwa [htj,htk]
    have hcard := frame_boundary_shrink hj hk hoff hbound
    have htb (p : Fin r) : 0 ≤ t p ∧ t p ≤ 1 := by
      by_cases hp : p = j
      · rw [hp,htj]
        exact ⟨(hb j).1.trans hhi.le,hX⟩
      by_cases hq : p = k
      · rw [hq,htk]
        exact ⟨hY,hlo.le.trans (hb j).2⟩
      rw [hoff p hp hq]
      exact hb p
    obtain ⟨v,hv,hm⟩ := ih _ (hcard.trans_le hd.le) t htb
      ((frame_pair_sum hne hoff hsum).trans he) rfl
    exact frame_mix_restore hne hoff hsum hbound (by rwa [htk]) (by rwa [htj]) hv hm

end PrescribedLengths

/-! A five-probe family in dimension four. The first reserve x is variable. -/

def quadProfile (x : ℝ) : Fin 5 → ℝ := ![x,11/6,22/15,1,1]

def quadLeverage : Fin 5 → ℝ := ![1,1,11/13,15/26,15/26]

def quadWeights (u L : ℝ) : Fin 5 → ℝ :=
  ![u,L/(5/6),L/(11/15),L/(11/15),L/(11/15)]

def quadScore (x : ℝ) :=
  16 / ((1 + (x-1) + 5/6 + 2*(11/15)) * (1/(x-1) + 1/(5/6) + 2/(11/15)))

theorem design_quad_admissible {x : ℝ} (hx : 11/6 ≤ x) (j : Fin 5) :
    1 ≤ quadProfile x j := by
  suffices ∀ k, 1 ≤ quadProfile x k from this j
  norm_num [Fin.forall_fin_succ,quadProfile]
  linarith

theorem design_quad_sum (u L : ℝ) :
    probeSum 4 (quadWeights u L) (L/(11/15)) = u + (216/55) * L := by
  norm_num [probeSum,quadWeights,Fin.sum_univ_succ]
  ring

theorem design_quad_budget (x u L : ℝ) :
    (∑ j, (quadWeights u L j ^ 2 - 1) * (quadProfile x j - quadLeverage j)) =
       (x-1) * (u^2-1) + (216/55) * L^2 - 23/10 := by
  norm_num [quadWeights,quadProfile,quadLeverage,Fin.sum_univ_succ]
  ring

theorem design_quad_profile {x u L : ℝ} (hl : 5/6 ≤ L)
    (hy : 1 ≤ u) (hu : u ≤ L/(11/15))
    (hineq : L ≤ u * (x-1)) (heq : u = 1 ∨ L = u * (x-1))
    (hc : (x-1) * (u^2-1) + (216/55) * L^2 = 33/10) :
    reserveProfile 4 (quadProfile x) quadLeverage (quadWeights u L) (L/(11/15)) L := by
  refine ⟨by linarith,?_,?_,?_⟩
  · norm_num [quadLeverage,Fin.sum_univ_succ]
  · rw [design_quad_budget,hc]
    norm_num
  norm_num [Fin.forall_fin_succ,quadLeverage,quadWeights,quadProfile]
  have hd := hy.trans hu
  have h₃ : L * (11/13) = L / (11/15) * (121/195) := by ring
  have h₄ : L * (15/26) = L / (11/15) * (11/26) := by ring
  exact ⟨⟨⟨hy,hu⟩,hineq,heq⟩,⟨by linarith only [hl],by linarith only [hl]⟩,
    ⟨hd,h₃.le,Or.inr h₃⟩,hd,h₄.le,Or.inr h₄⟩

def quadLevel (x : ℝ) := Real.sqrt ((33/10 + (x-1)) / (1/(x-1) + 216/55))

theorem design_quad_level {x : ℝ} (hx : 11/6 ≤ x) (hu : x ≤ 23/12) :
    x-1 ≤ quadLevel x ∧
    (quadLevel x)^2 * (1/(x-1) + 216/55) = 33/10 + (x-1) := by
  have ha : 0 < x-1 := by linarith only [hx]
  have hc : 0 < 1/(x-1) + 216/55 := by positivity
  have ht : (quadLevel x)^2 * (1/(x-1) + 216/55) = 33/10 + (x-1) := by
    rw [quadLevel,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hc.ne']
  refine ⟨?_,ht⟩
  have hsq : (x-1)^2 * (1/(x-1) + 216/55) ≤ 33/10 + (x-1) := by
    rw [mul_add,show (x-1)^2 * (1/(x-1)) = x-1 by field_simp]
    nlinarith only [mul_nonneg (show 0 ≤ 11/12 - (x-1) by linarith only [hu])
      (show 0 ≤ 11/12 + (x-1) by positivity)]
  have hs := le_of_mul_le_mul_right (hsq.trans ht.ge) hc
  nlinarith only [hs, show 0 ≤ quadLevel x from Real.sqrt_nonneg _]

theorem design_quad_active {x : ℝ} (hx : 11/6 ≤ x) (hu : x ≤ 23/12) :
    reserveProfile 4 (quadProfile x) quadLeverage (quadWeights (quadLevel x/(x-1)) (quadLevel x))
      (quadLevel x/(11/15)) (quadLevel x) := by
  obtain ⟨ht,he⟩ := design_quad_level hx hu
  have ha : 0 < x-1 := by linarith only [hx]
  have hL := ha.trans_le ht
  have hk : quadLevel x / (x-1) * (x-1) = quadLevel x := div_mul_cancel₀ _ ha.ne'
  refine design_quad_profile (by linarith only [hx,ht]) ((le_div_iff₀ ha).mpr (by rwa [one_mul]))
    (div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith only [hx])) hk.ge (Or.inr hk.symm) ?_
  have hv : (x-1) * (quadLevel x / (x-1))^2 = (quadLevel x)^2 * (1/(x-1)) := by field_simp
  rw [mul_sub,hv]
  linarith only [he]

theorem design_quad_lower {x : ℝ} (hx : 11/6 ≤ x) (hu : x ≤ 23/12) :
    ∃ (ell y : Fin 5 → ℝ) (M L : ℝ),
      reserveProfile 4 (quadProfile x) ell y M L ∧
      (4:ℝ)^2 / (probeSum 4 y M)^2 = quadScore x := by
  refine ⟨_,_,_,_,design_quad_active hx hu,?_⟩
  rw [design_quad_sum,quadScore,show (4:ℝ)^2 = 16 by norm_num]
  congr 1
  calc
    _ = (quadLevel x * (1/(x-1) + 216/55))^2 := by ring
    _ = (quadLevel x)^2 * (1/(x-1) + 216/55) * (1/(x-1) + 216/55) := by ring
    _ = _ := by rw [(design_quad_level hx hu).2]; ring

theorem design_quad_plateau {x : ℝ} (hx : 23/12 ≤ x) :
    reserveProfile 4 (quadProfile x) quadLeverage (quadWeights 1 (11/12))
      ((11/12)/(11/15)) (11/12) := by
  exact design_quad_profile (by norm_num) le_rfl (by norm_num) (by linarith)
    (Or.inl rfl) (by norm_num)

theorem design_quad_upper {x : ℝ} (hx : 23/12 ≤ x) :
    ∃ (ell y : Fin 5 → ℝ) (M L : ℝ),
      reserveProfile 4 (quadProfile x) ell y M L ∧
      (4:ℝ)^2 / (probeSum 4 y M)^2 = 400/529 := by
  refine ⟨_,_,_,_,design_quad_plateau hx,?_⟩
  rw [design_quad_sum]
  norm_num

/-- Fractions of the total probe mass carried by the five directions. -/
def quadMass (p : ℝ) (j : Fin 5) :=
  ![p,6/5,15/13,225/286,225/286] j / (p + 216/55)

theorem design_quad_masses {x u L p : ℝ} {v : Fin 5 → Fin 4 → ℝ}
    (hp : reserveProfile 4 (quadProfile x) quadLeverage (quadWeights u L) (L/(11/15)) L)
    (hm : ∀ j, probeMass v j = quadLeverage j) (hu : u = L * p) :
    probeMass (levelProbe v (quadWeights u L) (probeSum 4 (quadWeights u L) (L/(11/15)))) =
      quadMass p := by
  have hS := reserve_pos (by decide) hp
  have hL := hp.1
  funext j
  rw [level_mass hS (fun k => (hp.2.2.2 k).2.1.1),hm,design_quad_sum,hu,
    show L*p+216/55*L = L*(p+216/55) by ring]
  rw [quadMass,div_mul_eq_mul_div]
  have hh (i : Fin 5) : quadWeights (L * p) L i * quadLeverage i =
      L * ![p,6/5,15/13,225/286,225/286] i := by
    suffices ∀ i, quadWeights (L * p) L i * quadLeverage i =
      L * ![p,6/5,15/13,225/286,225/286] i from this i
    norm_num [Fin.forall_fin_succ,quadWeights,quadLeverage]
    exact ⟨by ring,by ring,by ring⟩
  rw [hh,mul_div_mul_left _ _ hL.ne']

theorem design_quad_active_masses {x : ℝ} (hx : 11/6 ≤ x) (hu : x ≤ 23/12)
    {v : Fin 5 → Fin 4 → ℝ} (hm : ∀ j, probeMass v j = quadLeverage j) :
    let L := quadLevel x
    let y := quadWeights (L/(x-1)) L
    probeMass (levelProbe v y (probeSum 4 y (L/(11/15)))) = quadMass (1/(x-1)) :=
  design_quad_masses (design_quad_active hx hu) hm (by ring)

theorem design_quad_plateau_masses {v : Fin 5 → Fin 4 → ℝ}
    (hm : ∀ j, probeMass v j = quadLeverage j) :
    probeMass (levelProbe v (quadWeights 1 (11/12)) (23/5)) =
      ![5/23,11/46,275/1196,375/2392,375/2392] := by
  have h := design_quad_masses (design_quad_plateau (x:=23/12) le_rfl)
    hm (p:=12/11) (by norm_num)
  rw [design_quad_sum,show (1:ℝ)+216/55*(11/12) = 23/5 by norm_num] at h
  rw [h]
  funext j
  suffices ∀ i, quadMass (12/11) i =
      ![(5:ℝ)/23,11/46,275/1196,375/2392,375/2392] i from this j
  norm_num [Fin.forall_fin_succ,quadMass]

/-! A simultaneous distribution of one attenuation budget. -/

section SpreadBudget

variable {n r : ℕ} {s θ : Fin r → ℝ} {w : Fin r → Fin n → ℝ} {g : ℝ}

def spreadBudget (θ : Fin r → ℝ) := (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j) ≤ 1

def spreadBlock (w : Fin r → Fin n → ℝ) (s θ : Fin r → ℝ) (j : Fin r) (i : Fin n) :=
  Real.sqrt (1 - θ j / s j) * w j i

def protectsSpread (w : Fin r → Fin n → ℝ) (s : Fin r → ℝ) (g : ℝ) :=
  ∀ θ, spreadBudget θ → ∀ R, traceResidual R → g ≤ blockLoss R (spreadBlock w s θ)

def spreadValues (n : ℕ) (s : Fin r → ℝ) : Set ℝ :=
  {g | ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧ protectsSpread w s g}

def spreadContribution (R : Fin n → Fin n → ℝ) (w : Fin r → Fin n → ℝ) (j : Fin r) :=
  ∑ i, (∑ k, R i k * w j k)^2

theorem spread_vertex (w : Fin r → Fin n → ℝ) (s : Fin r → ℝ) (j : Fin r) :
    spreadBudget (testEye r j) ∧ spreadBlock w s (testEye r j) = attenuate w j (s j) := by
  refine ⟨⟨fun k => ?_,?_⟩,?_⟩
  · unfold testEye
    split <;> norm_num
  · simp [testEye]
  funext k i
  by_cases h : k = j
  · subst k
    simp [spreadBlock,testEye,attenuate]
  simp [spreadBlock,testEye,attenuate,h,Ne.symm h]

theorem spread_loss (hs : ∀ j, 1 ≤ s j) (ht : spreadBudget θ)
    (w : Fin r → Fin n → ℝ) (R : Fin n → Fin n → ℝ) :
    blockLoss R (spreadBlock w s θ) = blockLoss R w -
      ∑ j, θ j * (spreadContribution R w j / s j) := by
  change (∑ j, spreadContribution R (spreadBlock w s θ) j) =
    (∑ j, spreadContribution R w j) - _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hj : θ j ≤ 1 := (Finset.single_le_sum (f:=θ) (fun k _ => ht.1 k)
    (Finset.mem_univ j)).trans ht.2
  have hz : 0 ≤ 1 - θ j / s j := sub_nonneg.mpr
    ((div_le_one (zero_lt_one.trans_le (hs j))).mpr (hj.trans (hs j)))
  unfold spreadContribution
  simp_rw [spreadBlock,mul_left_comm (R _ _) (Real.sqrt _),← Finset.mul_sum,mul_pow,
    Real.sq_sqrt hz,← Finset.mul_sum]
  ring

theorem spread_vertex_loss (hs : ∀ j, 1 ≤ s j) (w : Fin r → Fin n → ℝ)
    (R : Fin n → Fin n → ℝ) (j : Fin r) :
    blockLoss R (attenuate w j (s j)) =
      blockLoss R w - spreadContribution R w j / s j := by
  obtain ⟨ht,hv⟩ := spread_vertex w s j
  rw [← hv,spread_loss hs ht]
  simp [testEye,ite_mul]

/-- At a fixed residual the loss is the barycentric average over the
original block and the single-direction defects. -/
theorem spread_affine (hs : ∀ j, 1 ≤ s j) (ht : spreadBudget θ)
    (w : Fin r → Fin n → ℝ) (R : Fin n → Fin n → ℝ) :
    blockLoss R (spreadBlock w s θ) =
      (1 - ∑ j, θ j) * blockLoss R w +
        ∑ j, θ j * blockLoss R (attenuate w j (s j)) := by
  rw [spread_loss hs ht]
  simp_rw [spread_vertex_loss hs,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

theorem spread_protects_iff (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) :
    protectsSpread w s g ↔ protects w s g := by
  constructor
  · intro h j R hR
    obtain ⟨ht,hv⟩ := spread_vertex w s j
    rw [← hv]
    exact h _ ht R hR
  intro h θ ht R hR
  let i : Fin r := ⟨0,hr⟩
  have hg : g ≤ blockLoss R w := by
    refine (h i R hR).trans ?_
    rw [spread_vertex_loss hs]
    exact sub_le_self _ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (zero_le_one.trans (hs i)))
  rw [spread_affine hs ht]
  calc
    g = (1 - ∑ j, θ j) * g + ∑ j, θ j * g := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht.2))
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j R hR) (ht.1 j))

theorem spread_values (n : ℕ) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) :
    spreadValues n s = designValues n s := by
  ext g
  simp only [spreadValues,designValues,Set.mem_ofPred_eq,spread_protects_iff hr hs]

end SpreadBudget

/-! An exact sum of squares for the least tested direction. -/

section DirectionWitness

variable {n r : ℕ} {s ell : Fin r → ℝ} {q d : ℝ} {v : Fin r → Fin n → ℝ}

def floorWeight (s ell : Fin r → ℝ) (j : Fin r) := ell j / (s j - ell j)

def floorFrame (v : Fin r → Fin n → ℝ) (s ell : Fin r → ℝ) (d : ℝ) (j : Fin r) (i : Fin n) :=
  Real.sqrt (d * s j / (s j - ell j)) * v j i

def floorRemainder (v : Fin r → Fin n → ℝ) (s ell : Fin r → ℝ)
    (k : Fin r) (x : Fin n → ℝ) :=
  ∑ j, floorWeight s ell j *
    (momentSamples v x j - (momentSamples v x k / ell k) * momentSamples v (v k) j)^2

theorem floor_frame_dot (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (x y : Fin n → ℝ) :
    ∑ j, momentSamples v x j * momentSamples v y j = ∑ i, x i * y i := by
  have h (i : Fin n) : momentMap v y i = y i := by
    change (∑ k, y k * momentEntry v k i) = _
    simp [hv,testEye,mul_ite]
  rw [moment_inner]
  simp_rw [h]

theorem floor_frame_diag (hm : ∀ j, probeMass v j = ell j) (k : Fin r) :
    momentSamples v (v k) k = ell k := by
  change ∑ i, v k i * v k i = ell k
  simp_rw [← sq]
  exact hm k

theorem floor_frame_weight (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (hm : ∀ j, probeMass v j = ell j) (k j : Fin r) :
    floorWeight s ell j * momentSamples v (v k) j =
    floorWeight s ell k * momentSamples v (v k) j := by
  by_cases h : k = j
  · rw [h]
  rcases (floor_basic hs hl k).2.2.1 with hk|hk
  · have hz : momentSamples v (v k) j = 0 :=
      frame_unit_orthogonal hv ((hm k).trans hk) h
    simp [hz]
  rcases (floor_basic hs hl j).2.2.1 with hj|hj
  · have hz : momentSamples v (v k) j = 0 := by
      change ∑ i, v k i * v j i = 0
      simpa only [mul_comm] using frame_unit_orthogonal hv ((hm j).trans hj) (Ne.symm h)
    simp [hz]
  have he : floorWeight s ell j = floorWeight s ell k := by
    rw [floorWeight,floorWeight,div_eq_div_iff (sub_pos.mpr (floor_basic hs hl j).2.1).ne'
      (sub_pos.mpr (floor_basic hs hl k).2.1).ne',hj,hk]
    ring
  rw [he]

theorem floor_frame_pair (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (hm : ∀ j, probeMass v j = ell j) (k : Fin r) (x : Fin n → ℝ) :
    ∑ j, floorWeight s ell j * (momentSamples v x j * momentSamples v (v k) j) =
      floorWeight s ell k * momentSamples v x k := by
  calc
    _ = floorWeight s ell k * ∑ j, momentSamples v x j * momentSamples v (v k) j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm, floor_frame_weight hs hl hv hm k j,mul_left_comm]
    _ = _ := by rw [floor_frame_dot hv]; rfl

theorem floor_frame_remainder (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (hm : ∀ j, probeMass v j = ell j) (k : Fin r) (x : Fin n → ℝ) :
    floorRemainder v s ell k x =
      (∑ j, floorWeight s ell j * (momentSamples v x j)^2) -
        (momentSamples v x k)^2 / (s k - ell k) := by
  let c := momentSamples v x k / ell k
  calc
    _ = (∑ j, floorWeight s ell j * (momentSamples v x j)^2) -
        2*c*(∑ j, floorWeight s ell j * (momentSamples v x j * momentSamples v (v k) j)) +
        c^2*(∑ j, floorWeight s ell j * (momentSamples v (v k) j * momentSamples v (v k) j)) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      unfold floorRemainder c
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [floor_frame_pair hs hl hv hm k x, floor_frame_pair hs hl hv hm k (v k),
        floor_frame_diag hm k]
      have hk := (floor_basic hs hl k).1.1
      have hd := sub_pos.mpr (floor_basic hs hl k).2.1
      unfold c floorWeight
      field_simp
      ring

theorem floor_frame_scale (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hd : 0 < d) (k : Fin r) :
    (Real.sqrt (d * s k / (s k - ell k)))^2 = d * s k / (s k - ell k) := by
  have hp := zero_lt_one.trans_le (hs k)
  have he := sub_pos.mpr (floor_basic hs hl k).2.1
  exact Real.sq_sqrt (by positivity)

theorem floor_frame_mass (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hm : ∀ j, probeMass v j = ell j) (hd : 0 < d) (j : Fin r) :
    probeMass (floorFrame v s ell d) j = d * floorTerm (s j) (ell j) := by
  simp only [probeMass,floorFrame,mul_pow,floor_frame_scale hs hl hd,← Finset.mul_sum]
  change d * s j / (s j - ell j) * probeMass v j = _
  rw [hm,floorTerm]
  ring

theorem floor_frame_sample (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hd : 0 < d) (v : Fin r → Fin n → ℝ) (k : Fin r) (x : Fin n → ℝ) :
    (momentSamples (floorFrame v s ell d) x k)^2 =
      d * s k / (s k - ell k) * (momentSamples v x k)^2 := by
  have h : momentSamples (floorFrame v s ell d) x k =
      Real.sqrt (d * s k / (s k - ell k)) * momentSamples v x k := by
    change (∑ i, x i * floorFrame v s ell d k i) =
      _ * (∑ i, x i * v k i)
    simp_rw [floorFrame,mul_left_comm (x _) (Real.sqrt _),← Finset.mul_sum]
  rw [h,mul_pow,floor_frame_scale hs hl hd]

theorem floor_frame_power (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hd : 0 < d) (x : Fin n → ℝ) :
    samplePower (floorFrame v s ell d) x =
      d * vectorMass x + d * ∑ j, floorWeight s ell j * (momentSamples v x j)^2 := by
  have he : vectorMass x = ∑ j, (momentSamples v x j)^2 := by
    simpa only [vectorMass,← sq] using (floor_frame_dot hv x x).symm
  rw [he,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold samplePower vectorMass
  apply Finset.sum_congr rfl
  intro j _
  rw [floor_frame_sample hs hl hd,floorWeight]
  have hp := sub_pos.mpr (floor_basic hs hl j).2.1
  field_simp
  ring

/-- The energy above the floor is an exact weighted sum of squares. -/
theorem floor_frame_gap (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (hm : ∀ j, probeMass v j = ell j) (hd : 0 < d) (k : Fin r) (x : Fin n → ℝ) :
    samplePower (attenuate (floorFrame v s ell d) k (s k)) x =
      d * vectorMass x + d * floorRemainder v s ell k x := by
  rw [sample_loss _ _ _ (hs k),floor_frame_power hs hl hv hd,floor_frame_sample hs hl hd,
    floor_frame_remainder hs hl hv hm]
  have hp := zero_lt_one.trans_le (hs k)
  have he : d * s k / (s k - ell k) * (momentSamples v x k)^2 / s k =
      d * ((momentSamples v x k)^2 / (s k - ell k)) := by field_simp
  rw [he,mul_sub,add_sub_assoc]

theorem floor_frame_safe (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (hm : ∀ j, probeMass v j = ell j) (hd : 0 < d) :
    directionSafe (floorFrame v s ell d) s d := by
  intro k x
  rw [floor_frame_gap hs hl hv hm hd]
  refine le_add_of_nonneg_right (mul_nonneg hd.le (Finset.sum_nonneg fun j _ => ?_))
  have he := floor_basic hs hl j
  exact mul_nonneg (div_nonneg he.1.1.le (sub_pos.mpr he.2.1).le) (sq_nonneg _)

theorem floor_frame_equal (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hv : ∀ i k, momentEntry v i k = testEye n i k)
    (hm : ∀ j, probeMass v j = ell j) (hd : 0 < d) (k : Fin r) :
    0 < vectorMass (v k) ∧
    samplePower (attenuate (floorFrame v s ell d) k (s k)) (v k) =
      d * vectorMass (v k) := by
  have he := (floor_basic hs hl k).1.1
  refine ⟨(show vectorMass (v k) = ell k from hm k).symm ▸ he,?_⟩
  rw [floor_frame_gap hs hl hv hm hd]
  simp [floorRemainder,floor_frame_diag hm,div_self he.ne']

theorem floor_attains {n r : ℕ} {s ell : Fin r → ℝ} {q : ℝ}
    (hn : 0 < n) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q) :
    1 / floorTotal s ell ∈ floorValues n s := by
  obtain ⟨v,hv,hm⟩ := frame_realization ell
    (fun j => ⟨(floor_basic hs hl j).1.1.le,(floor_basic hs hl j).1.2⟩) hl.2.1
  have ht := floor_total_pos hn hs hl
  have hd := div_pos zero_lt_one ht
  refine ⟨_,?_,floor_frame_safe hs hl hv hm hd⟩
  change ∑ j, probeMass (floorFrame v s ell (1 / floorTotal s ell)) j = 1
  simp_rw [floor_frame_mass hs hl hm hd,← Finset.mul_sum]
  exact div_mul_cancel₀ _ ht.ne'

end DirectionWitness

/-! Directional floors and squared row lengths for two reserve families. -/

def floorPlaneLow (x : ℝ) (j : Fin 3) := ![x,9/7,1] j / ((x+16/7)/2)

theorem floor_plane_term {z q : ℝ} (hz : 0 < z) (hq : 1 < q) :
    floorTerm z (z/q) = z/(q-1) := by
  have hp := zero_lt_one.trans hq
  have ha := sub_pos.mpr (div_lt_self hz hq)
  rw [floorTerm,div_eq_div_iff ha.ne' (sub_pos.mpr hq).ne']
  field_simp

theorem floor_plane_low {x : ℝ} (hx : 9/7 ≤ x) (hu : x ≤ 16/7) :
    floorLevel 2 ![x,9/7,1] (floorPlaneLow x) ((x+16/7)/2) ∧
    1 / floorTotal ![x,9/7,1] (floorPlaneLow x) = (7*x+2)/(2*(7*x+16)) := by
  let s : Fin 3 → ℝ := ![x,9/7,1]
  let q := (x+16/7)/2
  have hq : 1 < q := by unfold q; linarith only [hx]
  have hp := zero_lt_one.trans hq
  have hz : 0 < x := by linarith
  have hsum : ∑ j, s j = x+16/7 := by norm_num [s,Fin.sum_univ_succ]
  have hb (j : Fin 3) : 0 < s j ∧ s j ≤ q := by
    constructor <;> fin_cases j <;> norm_num [s,q] <;> linarith
  refine ⟨⟨hq,?_,?_⟩,?_⟩
  · change (∑ j, s j / q) = (↑(2:ℕ):ℝ)
    rw [← Finset.sum_div,hsum,div_eq_iff hp.ne']
    norm_num [q]
    ring
  · intro j
    exact (min_eq_right ((div_le_one hp).mpr (hb j).2)).symm
  change 1 / (∑ j, floorTerm (s j) (s j / q)) = _
  simp_rw [fun j => floor_plane_term (hb j).1 hq,← Finset.sum_div,hsum]
  rw [one_div,inv_div]
  unfold q
  field_simp
  ring

theorem floor_plane_high {x : ℝ} (hx : 16/7 ≤ x) :
    floorLevel 2 ![x,9/7,1] ![1,9/16,7/16] (16/7) ∧
    1 / floorTotal ![x,9/7,1] ![1,9/16,7/16] = 9*(x-1)/(25*x-16) := by
  refine ⟨⟨by norm_num,by norm_num [Fin.sum_univ_succ],?_⟩,?_⟩
  · norm_num [Fin.forall_fin_succ,min_def]
    intro h
    linarith
  have hp : 0 < x-1 := by linarith
  have ht : floorTotal ![x,9/7,1] ![1,9/16,7/16] = (25*x-16)/(9*(x-1)) := by
    norm_num [floorTotal,Fin.sum_univ_succ,floorTerm]
    field_simp
    ring
  rw [ht,one_div,inv_div]

theorem floor_quad_profile {x : ℝ} (hx : 11/6 ≤ x) :
    floorLevel 4 (quadProfile x) quadLeverage (26/15) ∧
    1 / floorTotal (quadProfile x) quadLeverage = 55*(x-1)/(436*x-381) := by
  refine ⟨⟨by norm_num,by norm_num [quadLeverage,Fin.sum_univ_succ],?_⟩,?_⟩
  · norm_num [Fin.forall_fin_succ,min_def,quadProfile,quadLeverage]
    intro h
    linarith
  have hp : 0 < x-1 := by linarith
  have ht : floorTotal (quadProfile x) quadLeverage = (436*x-381)/(55*(x-1)) := by
    norm_num [floorTotal,Fin.sum_univ_succ,floorTerm,quadProfile,quadLeverage]
    field_simp
    ring
  rw [ht,one_div,inv_div]

theorem floor_plane_low_masses {x : ℝ} (hx : 9/7 ≤ x) (hu : x ≤ 16/7) (j : Fin 3) :
    1 / floorTotal ![x,9/7,1] (floorPlaneLow x) *
      floorTerm (![x,9/7,1] j) (floorPlaneLow x j) =
      ![7*x,9,7] j / (7*x+16) := by
  rw [(floor_plane_low hx hu).2]
  have hz : 0 < ![x,9/7,1] j := by
    fin_cases j <;> norm_num
    linarith
  rw [floorPlaneLow,floor_plane_term hz (by linarith)]
  rw [show (x+16/7)/2-1 = (7*x+2)/14 by ring]
  have hp : 0 < x := by linarith
  fin_cases j <;> norm_num <;> field_simp <;> ring

theorem floor_plane_high_masses {x : ℝ} (hx : 16/7 ≤ x) (j : Fin 3) :
    1 / floorTotal ![x,9/7,1] ![1,9/16,7/16] *
      floorTerm (![x,9/7,1] j) (![1,9/16,7/16] j) =
      ![9*x,9*(x-1),7*(x-1)] j / (25*x-16) := by
  rw [(floor_plane_high hx).2]
  have hp : 0 < x-1 := by linarith
  have hd : 0 < 25*x-16 := by linarith
  fin_cases j <;> norm_num [floorTerm] <;> field_simp

theorem floor_quad_masses {x : ℝ} (hx : 11/6 ≤ x) (j : Fin 5) :
    1 / floorTotal (quadProfile x) quadLeverage *
      floorTerm (quadProfile x j) (quadLeverage j) =
      ![55*x,121*(x-1),110*(x-1),75*(x-1),75*(x-1)] j / (436*x-381) := by
  rw [(floor_quad_profile hx).2]
  have hp : 0 < x-1 := by linarith
  have hd : 0 < 436*x-381 := by linarith
  fin_cases j <;> norm_num [quadProfile,quadLeverage,floorTerm] <;> field_simp <;> ring

/-- First squared length for the trace design after the leverage clips. -/
def floorPlaneTraceMass (x : ℝ) :=
  if x ≤ 19/7 then (9/7)/(9/7+x-1) else 3/7

theorem floor_plane_trace_active_mass {x L : ℝ}
    (hx : 16/7 ≤ x) (hu : x ≤ 19/7) (hl : 0 < L) :
    (L/(x-1)) / (L/(x-1) + L/(9/7)) = floorPlaneTraceMass x := by
  have ha : 0 < x-1 := by linarith
  have hb : 0 < 9/7+x-1 := by linarith
  simp only [floorPlaneTraceMass,hu,ite_true]
  rw [div_eq_div_iff (by positivity) hb.ne']
  field_simp
  ring

theorem floor_plane_trace_plateau_mass {x : ℝ} (hx : 19/7 ≤ x) :
    1 / (1+4/3) = floorPlaneTraceMass x ∧ floorPlaneTraceMass x = 3/7 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    norm_num [floorPlaneTraceMass]
  norm_num [floorPlaneTraceMass,h.not_ge]

theorem floor_plane_middle_difference {x : ℝ} (hx : 16/7 ≤ x) (hu : x ≤ 19/7) :
    9*x/(25*x-16) - floorPlaneTraceMass x =
      9*(7*x-16)*(x-1)/((25*x-16)*(7*x+2)) := by
  have hd : 0 < 25*x-16 := by linarith
  have hp : 0 < x := by linarith
  have he : floorPlaneTraceMass x = 9/(7*x+2) := by
    simp only [floorPlaneTraceMass,hu,ite_true]
    rw [show 9/7+x-1 = (7*x+2)/7 by ring]
    field_simp
  rw [he,div_sub_div _ _ hd.ne' (by positivity)]
  congr 1
  ring

theorem floor_plane_plateau_difference {x : ℝ} (hx : 19/7 ≤ x) :
    9*x/(25*x-16) - floorPlaneTraceMass x = 12*(4-x)/(7*(25*x-16)) := by
  have hd : 0 < 25*x-16 := by linarith
  rw [(floor_plane_trace_plateau_mass hx).2,div_sub_div _ _ hd.ne' (by norm_num),mul_comm (25*x-16) 7]
  congr 1
  ring

theorem floor_plane_mass_switch {x : ℝ} (hx : 16/7 ≤ x) :
    (9*x/(25*x-16) = floorPlaneTraceMass x ↔ x = 16/7 ∨ x = 4) ∧
    (floorPlaneTraceMass x < 9*x/(25*x-16) ↔ 16/7 < x ∧ x < 4) ∧
    (9*x/(25*x-16) < floorPlaneTraceMass x ↔ 4 < x) := by
  have hd : 0 < 25*x-16 := by linarith
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    norm_num [floorPlaneTraceMass]
  rcases lt_trichotomy x 4 with h₁|h₁|h₁
  · have he : floorPlaneTraceMass x < 9*x/(25*x-16) := by
      rw [← sub_pos]
      rcases le_total x (19/7) with h₂|h₂
      · rw [floor_plane_middle_difference hx h₂]
        have h₃ : 0 < 7*x-16 := by linarith
        have h₄ : 0 < x-1 := by linarith
        have h₅ : 0 < x := by linarith
        positivity
      rw [floor_plane_plateau_difference h₂]
      have h₃ := sub_pos.mpr h₁
      positivity
    simp [he.ne',h.ne',h₁.ne,he,h,h₁,he.not_gt,h₁.not_gt]
  · rw [h₁]
    norm_num [floorPlaneTraceMass]
  have he : 9*x/(25*x-16) < floorPlaneTraceMass x := by
    rw [← sub_neg,floor_plane_plateau_difference (by linarith)]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h₁))
      (by positivity)
  simp [he.ne,h.ne',h₁.ne',he,h,h₁,he.not_gt,h₁.not_gt]

theorem floor_plane_examples :
    9*(3:ℝ)/(25*3-16) = 27/59 ∧ floorPlaneTraceMass 3 = 3/7 ∧
    (3:ℝ)/7 < 27/59 ∧
    9*(5:ℝ)/(25*5-16) = 45/109 ∧ floorPlaneTraceMass 5 = 3/7 ∧
    (45:ℝ)/109 < 3/7 := by
  norm_num [floorPlaneTraceMass]

/-! A simultaneous witness for the two planar criteria. -/

def planeAxes (p : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![Real.sqrt p,0],![0,Real.sqrt ((1-p)*(9/16))],![0,Real.sqrt ((1-p)*(7/16))]]

def planeTrace (p : ℝ) := 4 / (1/p + 16/(9*(1-p)))

def planeFloor (x p : ℝ) := min ((x-1)/x*p) (9/16*(1-p))

def planeInverse (p : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1/p,0],![0,1/(1-p)]]

section AxisDesign

variable {x p : ℝ}

theorem plane_axes_mass (hp : 0 < p) (hu : p < 1) :
    blockMass (planeAxes p) = 1 := by
  have ht := sub_pos.mpr hu
  simp [blockMass,planeAxes,Fin.sum_univ_succ,Real.sq_sqrt hp.le,
    Real.sq_sqrt (show 0 ≤ (1-p)*(9/16) by positivity),
    Real.sq_sqrt (show 0 ≤ (1-p)*(7/16) by positivity)]
  ring

theorem plane_axes_inverse (hp : 0 < p) (hu : p < 1) :
    momentInverse (planeAxes p) (planeInverse p) := by
  have ht := sub_pos.mpr hu
  intro i
  funext k
  change (∑ l, planeInverse p i l * momentEntry (planeAxes p) l k) = _
  fin_cases i <;> fin_cases k <;>
    simp [momentEntry,planeInverse,planeAxes,Fin.sum_univ_succ,testEye,
      Real.mul_self_sqrt hp.le,Real.mul_self_sqrt (show 0 ≤ (1-p)*(9/16) by positivity),
      Real.mul_self_sqrt (show 0 ≤ (1-p)*(7/16) by positivity)] <;> field_simp
  ring

theorem plane_axes_statistics (hp : 0 < p) (hu : p < 1) (j : Fin 3) :
    leverage (planeAxes p) (planeInverse p) j = ![1,9/16,7/16] j ∧
    dualMass (planeAxes p) (planeInverse p) j =
      ![1/p,(9/16)/(1-p),(7/16)/(1-p)] j := by
  have ht := sub_pos.mpr hu
  have h (w : Fin 3 → Fin 2 → ℝ) :
      leverage w (planeInverse p) j =
        (w j 0)^2/p + (w j 1)^2/(1-p) ∧
      dualMass w (planeInverse p) j =
        (w j 0)^2/p^2 + (w j 1)^2/(1-p)^2 := by
    norm_num [leverage,dualMass,dualProbe,momentSamples,planeInverse,Fin.sum_univ_succ]
    exact ⟨by ring,by field_simp⟩
  rw [(h _).1,(h _).2]
  fin_cases j <;> simp [planeAxes, Real.sq_sqrt hp.le,
    Real.sq_sqrt (show 0 ≤ (1-p)*(9/16) by positivity),
    Real.sq_sqrt (show 0 ≤ (1-p)*(7/16) by positivity)]
  · exact ⟨hp.ne',by field_simp⟩
  · exact ⟨by field_simp,by field_simp⟩
  · exact ⟨by field_simp,by field_simp⟩

theorem plane_axes_reserve (hp : 0 < p) (hu : p < 1) :
    0 < planeTrace p ∧ (2:ℝ)^2/planeTrace p - momentTrace (planeInverse p) =
      (7/9)/(1-p) := by
  have ht := sub_pos.mpr hu
  refine ⟨by unfold planeTrace; positivity,?_⟩
  have h : (2:ℝ)^2 / planeTrace p = 1/p + 16/(9*(1-p)) := by
    rw [planeTrace,div_div_eq_mul_div]
    ring
  rw [h]
  norm_num [momentTrace,planeInverse,Fin.sum_univ_succ]
  field_simp
  ring

theorem plane_axes_protects (hx : 16/7 ≤ x) (hp : 0 < p) (hu : p < 1)
    (h : (9/7)*(1-p) ≤ (x-1)*p) :
    protects (planeAxes p) ![x,9/7,1] (planeTrace p) := by
  have hs (j : Fin 3) : 1 ≤ ![x,9/7,1] j := by
    fin_cases j <;> norm_num
    linarith
  have ht := sub_pos.mpr hu
  have hd := plane_axes_reserve hp hu
  rw [attenuation_criterion (by decide) (plane_axes_inverse hp hu) hs hd.1]
  intro j
  rw [(plane_axes_statistics hp hu j).1,(plane_axes_statistics hp hu j).2]
  rw [show (↑(2:ℕ):ℝ) = 2 by norm_num,hd.2]
  fin_cases j
  · change 1/p ≤ 7/9/(1-p)*(x-1)
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hp ht]
    linarith only [h]
  · norm_num
    exact le_of_eq (by ring)
  · norm_num
    exact le_of_eq (by ring)

theorem plane_axes_tail (hp : 0 < p) (hu : p < 1) :
    IsLeast (momentLosses (attenuate (planeAxes p) 2 1)) (planeTrace p) := by
  have he := attenuation_value (by decide) (plane_axes_inverse hp hu) 2 (s:=1) le_rfl
  have hg := (plane_axes_reserve hp hu).1
  have h : retainedValue (planeAxes p) (planeInverse p) 2 1 = planeTrace p := by
    rw [retainedValue,div_eq_iff (attenuation_trace_pos (plane_axes_inverse hp hu)
      (moment_trace_pos (by decide) (plane_axes_inverse hp hu)) 2 le_rfl).ne',attenuatedTrace,
      (plane_axes_statistics hp hu 2).1,(plane_axes_statistics hp hu 2).2]
    norm_num
    have hc := (plane_axes_reserve hp hu).2
    rw [sub_eq_iff_eq_add,div_eq_iff hg.ne'] at hc
    linear_combination (9/16) * hc
  rwa [h] at he

theorem plane_axes_trace_iff (hx : 16/7 ≤ x) (hp : 0 < p) (hu : p < 1)
    (h : (9/7)*(1-p) ≤ (x-1)*p) (g : ℝ) :
    protects (planeAxes p) ![x,9/7,1] g ↔ g ≤ planeTrace p := by
  constructor
  · intro hg
    obtain ⟨R,hR,hr⟩ := (plane_axes_tail hp hu).1
    exact (hg 2 R hR).trans hr.le
  exact fun hg j R hR => hg.trans (plane_axes_protects hx hp hu h j R hR)

theorem plane_axes_samples (hp : 0 < p) (hu : p < 1) (v : Fin 2 → ℝ) (j : Fin 3) :
    (momentSamples (planeAxes p) v j)^2 =
      ![p*(v 0)^2,(1-p)*(9/16)*(v 1)^2,(1-p)*(7/16)*(v 1)^2] j := by
  have ht := sub_pos.mpr hu
  fin_cases j <;> simp [momentSamples,planeAxes,Fin.sum_univ_succ,mul_pow,Real.sq_sqrt hp.le,
    Real.sq_sqrt (show 0 ≤ (1-p)*(9/16) by positivity),
    Real.sq_sqrt (show 0 ≤ (1-p)*(7/16) by positivity)] <;> ring

theorem plane_axes_power (hx : 16/7 ≤ x) (hp : 0 < p) (hu : p < 1)
    (j : Fin 3) (v : Fin 2 → ℝ) :
    samplePower (attenuate (planeAxes p) j (![x,9/7,1] j)) v =
      if j = 0 then (x-1)/x*p*(v 0)^2 + (1-p)*(v 1)^2
      else p*(v 0)^2 + 9/16*(1-p)*(v 1)^2 := by
  have hs : 1 ≤ ![x,9/7,1] j := by
    fin_cases j <;> norm_num
    linarith
  have hz : 0 < x := by linarith
  rw [sample_loss _ _ _ hs]
  simp_rw [samplePower,vectorMass,plane_axes_samples hp hu]
  fin_cases j <;> norm_num [Fin.sum_univ_succ]
  · field_simp
    ring
  · ring
  · ring

theorem plane_axes_safe (hx : 16/7 ≤ x) (hp : 0 < p) (hu : p < 1) :
    directionSafe (planeAxes p) ![x,9/7,1] (planeFloor x p) := by
  have ha : planeFloor x p ≤ (x-1)/x*p := min_le_left _ _
  have hb : planeFloor x p ≤ 9/16*(1-p) := min_le_right _ _
  have hz : 0 < x := by linarith
  have h₁ : planeFloor x p ≤ p := ha.trans
    (mul_le_of_le_one_left hp.le ((div_le_one hz).mpr (by linarith)))
  have h₂ : planeFloor x p ≤ 1-p := hb.trans
    (mul_le_of_le_one_left (sub_nonneg.mpr hu.le) (by norm_num))
  intro j v
  rw [plane_axes_power hx hp hu,vectorMass,Fin.sum_univ_two,mul_add]
  split
  · exact add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

theorem plane_axes_floor_iff (hx : 16/7 ≤ x) (hp : 0 < p) (hu : p < 1) (d : ℝ) :
    directionSafe (planeAxes p) ![x,9/7,1] d ↔ d ≤ planeFloor x p := by
  constructor
  · intro h
    have h₁ := h 0 ![1,0]
    have h₂ := h 2 ![0,1]
    rw [plane_axes_power hx hp hu] at h₁ h₂
    refine le_min ?_ ?_
    · simpa [vectorMass,Fin.sum_univ_two] using h₁
    simpa [vectorMass,Fin.sum_univ_two] using h₂
  intro hd j v
  exact (mul_le_mul_of_nonneg_right hd
    (show 0 ≤ vectorMass v from Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (plane_axes_safe hx hp hu j v)

end AxisDesign

end

section
/-!
Choose q > 1 so that the clipped ratios min(1, sⱼ / q) sum to n.
With surplus columns, vary the reciprocal of q continuously from 0 to 1.
With n = r, take the smallest sⱼ. Each clipped ratio ℓⱼ is strictly below sⱼ.
Next increase L from zero until the cost of yⱼ = max(1, L ℓⱼ / (sⱼ − ℓⱼ))
is one. A single column supplies a finite upper endpoint for this
second intermediate value argument. Since sⱼ ≥ q ℓⱼ, each yⱼ is bounded
by max(1, L / (q − 1)), with equality whenever ℓⱼ < 1.
-/

/-- Normalize the clipped leverage scores, including the square case. -/
theorem reserve_leverage_level {n r : ℕ} (hn : 0 < n) (hr : n ≤ r)
    {s : Fin r → ℝ} (hs : ∀ j, 1 ≤ s j) (hlive : n < r ∨ ∀ j, 1 < s j) :
    ∃ q : ℝ, 1 < q ∧ (∑ j, min 1 (s j / q)) = (n:ℝ) := by
  rcases hr.lt_or_eq with h | h
  · let f : ℝ → ℝ := fun a => ∑ j, min 1 (s j * a)
    have hc : Continuous f := by
      unfold f
      apply continuous_finsetSum
      intro j _
      exact continuous_const.min (continuous_const.mul continuous_id)
    have h0 : f 0 = 0 := by simp [f]
    have h1 : f 1 = (r:ℝ) := by
      have he (j : Fin r) : min 1 (s j) = 1 := min_eq_left (hs j)
      simp [f,he]
    have hlo : f 0 < (n:ℝ) := by rw [h0]; exact_mod_cast hn
    have hhi : (n:ℝ) < f 1 := by rw [h1]; exact_mod_cast h
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show (n:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨hlo.le,hhi.le⟩)
    have hap : 0 < a := ha.1.lt_of_ne (fun e => hlo.ne (e ▸ he))
    have hau : a < 1 := ha.2.lt_of_ne (fun e => hhi.ne (e ▸ he.symm))
    refine ⟨1/a,(lt_div_iff₀ hap).mpr (by simpa using hau),?_⟩
    simpa [div_eq_mul_inv,f] using he
  · have hs' := hlive.resolve_left (not_lt_of_ge h.ge)
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ s
      ⟨⟨0,hn.trans_le hr⟩,Finset.mem_univ _⟩
    have he (j : Fin r) : min 1 (s j / s i) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ (zero_lt_one.trans (hs' i)),one_mul]
      exact hi j (Finset.mem_univ _)
    exact ⟨s i,hs' i,by simp [he,h]⟩

/-- A single positive leverage gives a finite upper endpoint for the cost. -/
theorem reserve_cost_level {r : ℕ} (hr : 0 < r) {ell d : Fin r → ℝ}
    (he : ∀ j, 0 < ell j) (hd : ∀ j, 0 < d j) :
    ∃ L : ℝ, 0 < L ∧
      (∑ j, ((max 1 (L * ell j / d j)) ^ 2 - 1) * d j) = 1 := by
  let y := fun (z : ℝ) (j : Fin r) => max 1 (z * ell j / d j)
  let f := fun z => ∑ j, (y z j ^ 2 - 1) * d j
  have hc : Continuous f := by
    unfold f
    apply continuous_finsetSum
    intro j _
    have hy : Continuous fun z => y z j :=
      continuous_const.max ((continuous_id.mul continuous_const).div_const _)
    exact ((hy.pow 2).sub continuous_const).mul continuous_const
  have hz : f 0 = 0 := by simp [f,y]
  let i : Fin r := ⟨0,hr⟩
  let u := (1 + d i) / ell i
  have hu : 0 < u := div_pos (add_pos zero_lt_one (hd i)) (he i)
  have hy (j : Fin r) : 1 ≤ y u j := le_max_left _ _
  have hi : 1 + d i ≤ y u i * d i := by
    have hh := (div_le_iff₀ (hd i)).mp
      (show u * ell i / d i ≤ y u i from le_max_right _ _)
    rwa [show u * ell i = 1 + d i from div_mul_cancel₀ _ (he i).ne'] at hh
  have hh : 1 ≤ f u := by
    have hy2 : y u i ≤ y u i ^ 2 := by nlinarith [hy i]
    refine le_trans (b := (y u i ^ 2 - 1) * d i) ?_ ?_
    · nlinarith only [hi,mul_le_mul_of_nonneg_right hy2 (hd i).le]
    · exact Finset.single_le_sum (f:=fun j => (y u j ^ 2 - 1) * d j)
        (fun j _ => mul_nonneg (by nlinarith [hy j]) (hd j).le) (Finset.mem_univ i)
  obtain ⟨L,hL,hs⟩ := intermediate_value_Icc hu.le hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f u) from ⟨by rw [hz]; exact zero_le_one,hh⟩)
  refine ⟨L,hL.1.lt_of_ne ?_,hs⟩
  intro heq
  exact zero_ne_one (hz.symm.trans ((congrArg f heq).trans hs))

/-- The two scalar thresholds give a feasible profile for unequal losses. -/
theorem reserve_common_levels {n r : ℕ} (hn : 0 < n) (hr : n ≤ r) {s : Fin r → ℝ}
    (hs : ∀ j, 1 ≤ s j) (hlive : n < r ∨ ∀ j, 1 < s j) :
    ∃ (ell y : Fin r → ℝ) (M L q : ℝ), floorLevel n s ell q ∧ reserveProfile n s ell y M L := by
  obtain ⟨q,hq,h_sum⟩ := reserve_leverage_level hn hr hs hlive
  let ell := fun j => min 1 (s j / q)
  have hqp := zero_lt_one.trans hq
  have hp := sub_pos.mpr hq
  have he (j : Fin r) : 0 < ell j :=
    lt_min zero_lt_one (div_pos (zero_lt_one.trans_le (hs j)) hqp)
  have hclip (j : Fin r) : ell j * (q - 1) ≤ s j - ell j := by
    rw [mul_sub,mul_one]
    exact sub_le_sub ((le_div_iff₀ hqp).mp (min_le_right _ _)) le_rfl
  have hd (j : Fin r) : 0 < s j - ell j := (mul_pos (he j) hp).trans_le (hclip j)
  obtain ⟨L,hL,h_cost⟩ := reserve_cost_level (hn.trans_le hr) he hd
  let y := fun j => max 1 (L * ell j / (s j - ell j))
  refine ⟨ell,y,max 1 (L / (q - 1)),L,q,⟨hq,h_sum,fun _ => rfl⟩,hL,h_sum,h_cost,?_⟩
  intro j
  have hratio : L * ell j / (s j - ell j) ≤ L / (q - 1) := by
    rw [div_le_div_iff₀ (hd j) hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hclip j) hL.le
  refine ⟨⟨he j,min_le_left _ _⟩,⟨le_max_left _ _,max_le_max le_rfl hratio⟩,?_,
    (div_le_iff₀ (hd j)).mp (le_max_right _ _),?_⟩
  · rcases min_choice (1:ℝ) (s j / q) with h | h
    · exact Or.inl h
    · right
      have heq : ell j * q = s j :=
        (congrArg (· * q) h).trans (div_mul_cancel₀ _ hqp.ne')
      have hrat : L * ell j / (s j - ell j) = L / (q - 1) := by
        rw [div_eq_div_iff (hd j).ne' hp.ne',mul_assoc,mul_sub,heq,mul_one]
      exact congrArg (max 1) hrat
  · rcases max_choice (1:ℝ) (L * ell j / (s j - ell j)) with h | h
    · exact Or.inl h
    · exact Or.inr ((congrArg (· * (s j - ell j)) h).trans
        (div_mul_cancel₀ _ (hd j).ne')).symm

/-!
For the three strengths (x, 9/7, 1), the proportional leverage first reaches
one at x = 16/7. Beyond this point the second and third leverages are 9/16
and 7/16. Write A = x − 1 and d = 9/7. Before the first multiplier reaches
one, the cost equation is L² (1/A + 1/d) = 1 + A + d. The inequality A ≤ L
is equivalent to A² ≤ d (1 + d), giving x ≤ 19/7. From that point on, the
last two multipliers equal 4/3 and the first stays at one.
-/

theorem design_plane_live {x : ℝ} (hlo : 9/7 ≤ x) :
    ∀ j : Fin 3, 1 ≤ ![x,9/7,1] j := by
  intro j
  fin_cases j <;> norm_num
  linarith

/-- Before the first leverage reaches one the profile is proportional. -/
theorem design_plane_low {x : ℝ} (hlo : 9/7 ≤ x) (hhi : x ≤ 16/7) :
    ∃ (ell y : Fin 3 → ℝ) (M L : ℝ), reserveProfile 2 ![x,9/7,1] ell y M L ∧
      (2:ℝ)^2 / (probeSum 2 y M)^2 = (x+16/7-2)/(x+16/7-1) := by
  let s : Fin 3 → ℝ := ![x,9/7,1]
  let D := x + 16/7
  have hd : 0 < D - 2 := by unfold D; linarith
  have hd' : 0 < D - 1 := by linarith
  have hp : 0 < D := by linarith
  let ell := fun j => 2 * s j / D
  let M := Real.sqrt ((D-1)/(D-2))
  let L := M * (D-2) / 2
  have hm : 1 ≤ M := Real.one_le_sqrt.mpr ((le_div_iff₀ hd).mpr (by linarith))
  have hm2 : M^2 = (D-1)/(D-2) := Real.sq_sqrt (div_pos hd' hd).le
  have hsum : ∑ j, s j = D := by
    simp [s,D,Fin.sum_univ_succ]
    ring
  have hell : ∑ j, ell j = 2 := by
    unfold ell
    rw [← Finset.sum_div,← Finset.mul_sum,hsum,mul_div_cancel_right₀ _ hp.ne']
  have hmax (j : Fin 3) : 2 * s j ≤ D := by
    fin_cases j <;> norm_num [s,D] <;> linarith
  refine ⟨ell,fun _ => M,M,L,?_,?_⟩
  · refine ⟨div_pos (mul_pos (zero_lt_one.trans_le hm) hd) (by norm_num),
      by simpa using hell,?_,?_⟩
    · rw [← Finset.mul_sum,Finset.sum_sub_distrib,hsum,hell,hm2]
      field_simp
      ring
    · intro j
      have hsj : 0 < s j := zero_lt_one.trans_le (design_plane_live hlo j)
      have he : L * ell j = M * (s j - ell j) := by
        unfold L ell
        field_simp
      exact ⟨⟨div_pos (by positivity) hp,(div_le_one hp).mpr (hmax j)⟩,
        ⟨hm,le_rfl⟩,Or.inr rfl,he.le,Or.inr he⟩
  · have he : probeSum 2 (fun _ : Fin 3 => M) M = 2 * M := by simp [probeSum]
    rw [he,mul_pow,hm2]
    change _ = (D-2)/(D-1)
    field_simp

/-- The last two columns share the second coordinate once the first is saturated. -/
theorem design_plane_split {x z M L : ℝ} (hz : 1 ≤ z) (hm : z ≤ M)
    (hl : L = M * (9/7)) (ha : L ≤ z * (x - 1))
    (he : z = 1 ∨ L = z * (x - 1))
    (hc : (z^2 - 1) * (x - 1) + (M^2 - 1) * (9/7) = 1) :
    reserveProfile 2 ![x,9/7,1] ![1,9/16,7/16] ![z,M,M] M L ∧
      probeSum 2 ![z,M,M] M = z + M := by
  have hu := hz.trans hm
  have hp : 0 < L := hl.symm ▸ mul_pos (zero_lt_one.trans_le hu) (by norm_num)
  refine ⟨⟨hp,?_,?_,?_⟩,?_⟩
  · norm_num [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linarith only [hc]
  · intro j
    fin_cases j
    · change (0 < (1:ℝ) ∧ (1:ℝ) ≤ 1) ∧ (1 ≤ z ∧ z ≤ M) ∧
        ((1:ℝ) = 1 ∨ z = M) ∧ L * 1 ≤ z * (x-1) ∧ (z = 1 ∨ L * 1 = z * (x-1))
      rw [mul_one]
      exact ⟨⟨zero_lt_one,le_rfl⟩,⟨hz,hm⟩,Or.inl rfl,ha,he⟩
    · have heq : L * (9/16) = M * (9/7 - 9/16) := by rw [hl]; ring
      exact ⟨⟨by norm_num,by norm_num⟩,⟨hu,le_rfl⟩,Or.inr rfl,heq.le,Or.inr heq⟩
    · have heq : L * (7/16) = M * (1 - 7/16) := by rw [hl]; ring
      exact ⟨⟨by norm_num,by norm_num⟩,⟨hu,le_rfl⟩,Or.inr rfl,heq.le,Or.inr heq⟩
  · simp [probeSum,Fin.sum_univ_succ]
    ring

/-- The first leverage is one, while its multiplier can still decrease. -/
theorem design_plane_middle {x : ℝ} (hlo : 16/7 ≤ x) (hhi : x ≤ 19/7) :
    ∃ (ell y : Fin 3 → ℝ) (M L : ℝ), reserveProfile 2 ![x,9/7,1] ell y M L ∧
      (2:ℝ)^2 / (probeSum 2 y M)^2 =
        4*(x-1)*(9/7)/((x-1+9/7)*(x-1+9/7+1)) := by
  let A := x-1
  let d : ℝ := 9/7
  have hd : 0 < d := by norm_num [d]
  have hlo' : d ≤ A := by unfold A d; linarith
  have hhi' : A ≤ 12/7 := by unfold A; linarith
  have ha : 0 < A := hd.trans_le hlo'
  let B := 1/A+1/d
  let L := Real.sqrt ((1+A+d)/B)
  have hb : 0 < B := by unfold B; positivity
  have hp : 0 < L := Real.sqrt_pos_of_pos (by positivity)
  have hl : L^2 * B = 1 + A + d := by
    unfold L
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hb.ne']
  have hal : A ≤ L := by
    rw [← sq_le_sq₀ ha.le hp.le,← mul_le_mul_iff_left₀ hb,hl]
    have hbound : A^2 ≤ d*(1+d) := by
      have h := pow_le_pow_left₀ ha.le hhi' 2
      unfold d
      linarith only [h]
    unfold B
    field_simp
    linarith only [hbound]
  let z := L/A
  let M := L/d
  have hz : 1 ≤ z := (le_div_iff₀ ha).mpr (by simpa using hal)
  have hm : z ≤ M := div_le_div_of_nonneg_left hp.le hd hlo'
  have hld : L = M * (9/7) := (div_mul_cancel₀ L hd.ne').symm
  have hla : L = z * (x-1) := (div_mul_cancel₀ L ha.ne').symm
  have hc : (z^2 - 1) * (x-1) + (M^2 - 1) * (9/7) = 1 := by
    calc
      _ = L^2 * B - A - d := by
        change (z^2 - 1) * A + (M^2 - 1) * d = _
        unfold z M B
        field_simp
        ring
      _ = 1 := by rw [hl]; ring
  obtain ⟨hprofile,hsum⟩ := design_plane_split hz hm hld hla.le (Or.inr hla) hc
  refine ⟨_,_,_,_,hprofile,?_⟩
  have hscore : (z+M)^2 = (1+A+d) * B := by
    rw [show z+M = L*B by unfold z M B; ring,mul_pow,pow_two B,← mul_assoc,hl]
  rw [hsum,hscore]
  change (2:ℝ)^2 / ((1+A+d) * B) = 4*A*d/((A+d)*(A+d+1))
  have hsum' : A+d+1 = 1+A+d := by ring
  rw [hsum']
  unfold B
  field_simp
  ring

/-- Above the second transition the first attenuation constraint is slack. -/
theorem design_plane_high {x : ℝ} (hlo : 19/7 ≤ x) :
    ∃ (ell y : Fin 3 → ℝ) (M L : ℝ), reserveProfile 2 ![x,9/7,1] ell y M L ∧
      (2:ℝ)^2 / (probeSum 2 y M)^2 = 36/49 := by
  obtain ⟨hprofile,hsum⟩ := design_plane_split (x:=x) (z:=1) (M:=4/3) (L:=12/7)
    le_rfl (by norm_num) (by norm_num) (by linarith) (Or.inl rfl) (by norm_num)
  refine ⟨_,_,_,_,hprofile,?_⟩
  rw [hsum]
  norm_num

/-!
The active scores extend as rational functions wherever x > 1. In dimension
two, put B = x − 1 + 9/7. Clear B(B+1) to compare the active score with
the proportional upper bound, the plateau and the tight-frame value.
The first two numerators have double zeros at 16/7 and 19/7 respectively.
In dimension four the corresponding denominator is
(x − 1 + 33/10) (1 + (216/55)(x − 1)). The plateau gap again has a double
zero. For the tight-frame comparison, expand the numerator in nonnegative
terms on [11/6, 23/12]. The gap is positive even at the lower endpoint.
-/

def design_plane_score (x : ℝ) : ℝ :=
  4*(x-1)*(9/7)/((x-1+9/7)*(x-1+9/7+1))

def design_plane_den (x : ℝ) : ℝ := (x-1+9/7)*(x-1+9/7+1)

theorem design_plane_den_pos {x : ℝ} (hx : 1 < x) : 0 < design_plane_den x := by
  unfold design_plane_den
  have ha : 0 < x-1 := sub_pos.mpr hx
  positivity

theorem design_plane_ceiling_gap {x : ℝ} (hx : 1 < x) :
    (x+16/7-2)/(x+16/7-1) - design_plane_score x =
      (x-16/7)^2 / design_plane_den x := by
  have ha : 0 < x-1 := sub_pos.mpr hx
  have hb : x+16/7-1 = x-1+9/7+1 := by ring
  unfold design_plane_score design_plane_den
  rw [hb]
  field_simp
  ring

theorem design_plane_plateau_gap {x : ℝ} (hx : 1 < x) :
    36/49 - design_plane_score x = (36/49)*(x-19/7)^2 / design_plane_den x := by
  have ha : 0 < x-1 := sub_pos.mpr hx
  unfold design_plane_score design_plane_den
  field_simp
  ring

theorem design_plane_tight_gap {x : ℝ} (hx : 1 < x) :
    design_plane_score x - 18/25 =
      18*(x-16/7)*(23/7-x)/(25*design_plane_den x) := by
  have ha : 0 < x-1 := sub_pos.mpr hx
  unfold design_plane_score design_plane_den
  field_simp
  ring

theorem design_plane_strict_ceiling {x : ℝ} (hx : 16/7 < x) :
    design_plane_score x < (x+16/7-2)/(x+16/7-1) := by
  have ha : 1 < x := by linarith
  rw [← sub_pos,design_plane_ceiling_gap ha]
  exact div_pos (pow_pos (sub_pos.mpr hx) _) (design_plane_den_pos ha)

theorem design_plane_strict_plateau {x : ℝ} (hx : 1 < x) (hu : x < 19/7) :
    design_plane_score x < 36/49 := by
  rw [← sub_pos,design_plane_plateau_gap hx]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)))
    (design_plane_den_pos hx)

theorem design_plane_strict_tight {x : ℝ} (hx : 16/7 < x) (hu : x ≤ 19/7) :
    18/25 < design_plane_score x := by
  have ha : 1 < x := by linarith
  rw [← sub_pos,design_plane_tight_gap ha]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (by linarith))
    (mul_pos (by norm_num) (design_plane_den_pos ha))

theorem design_plane_endpoints :
    design_plane_score (16/7) = 18/25 ∧ design_plane_score (19/7) = 36/49 := by
  norm_num [design_plane_score]

theorem design_plane_plateau_margin :
    (36:ℝ)/49 - 18/25 = 18/1225 ∧ (18:ℝ)/25 < 36/49 := by
  norm_num

def design_four_den (x : ℝ) : ℝ := (x-1+33/10)*(1+(216/55)*(x-1))

theorem design_four_den_pos {x : ℝ} (hx : 1 < x) : 0 < design_four_den x := by
  unfold design_four_den
  have ha : 0 < x-1 := sub_pos.mpr hx
  positivity

theorem design_four_fraction {x : ℝ} (hx : 1 < x) :
    quadScore x = 16 * (x-1) / design_four_den x := by
  have ha : 0 < x-1 := sub_pos.mpr hx
  have hd := design_four_den_pos hx
  unfold quadScore
  rw [div_eq_div_iff (by positivity) hd.ne']
  unfold design_four_den
  field_simp
  ring

theorem design_four_plateau_gap {x : ℝ} (hx : 1 < x) :
    400/529 - quadScore x =
      (400/529)*(216/55)*(x-23/12)^2 / design_four_den x := by
  rw [design_four_fraction hx]
  have hd := design_four_den_pos hx
  field_simp
  unfold design_four_den
  ring

theorem design_four_tight_gap {x : ℝ} (hx : 1 < x) :
    quadScore x - 44/59 =
      (240+(x-11/6)*(684+4320*(23/12-x))) / (1475*design_four_den x) := by
  rw [design_four_fraction hx]
  have hd := design_four_den_pos hx
  field_simp
  unfold design_four_den
  ring

theorem design_four_strict_plateau {x : ℝ} (hx : 1 < x) (hu : x < 23/12) :
    quadScore x < 400/529 := by
  rw [← sub_pos,design_four_plateau_gap hx]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)))
    (design_four_den_pos hx)

theorem design_four_strict_tight {x : ℝ} (hx : 11/6 ≤ x) (hu : x ≤ 23/12) :
    44/59 < quadScore x := by
  have ha : 1 < x := by linarith
  rw [← sub_pos,design_four_tight_gap ha]
  have h1 := sub_nonneg.mpr hx
  have h2 := sub_nonneg.mpr hu
  have hd := design_four_den_pos ha
  positivity

theorem design_four_endpoints :
    quadScore (11/6) = 1100/1457 ∧ quadScore (23/12) = 400/529 := by
  norm_num [quadScore]

theorem design_four_plateau_margin :
    (400:ℝ)/529 - 44/59 = 324/31211 ∧ (44:ℝ)/59 < 400/529 := by
  norm_num

/-- Exact second-order contact of two rational branches. -/
theorem design_contact {f D : ℝ → ℝ} {c a : ℝ} (ha : 1 < a) (hd : 0 < D a)
    (hc : Continuous D)
    (he : ∀ x : ℝ, 1 < x → f x = c * (x-a)^2 / D x) :
    Filter.Tendsto (fun x => f x / (x-a)^2) (nhdsWithin a {a}ᶜ) (nhds (c / D a)) := by
  have ht : ContinuousAt (fun x => c / D x) a :=
    continuousAt_const.div hc.continuousAt hd.ne'
  refine (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hlo := (lt_mem_nhds ha).filter_mono
    (nhdsWithin_le_nhds (s:={a}ᶜ))
  have hne : ∀ᶠ x in nhdsWithin a {a}ᶜ, x ≠ a :=
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono
      (fun _ h => Set.mem_compl_singleton_iff.mp h)
  apply (hlo.and hne).mono
  rintro x ⟨hx,hxa⟩
  change c / D x = f x / (x-a)^2
  have hz := pow_ne_zero 2 (sub_ne_zero.mpr hxa)
  rw [he x hx,div_right_comm,mul_div_cancel_right₀ _ hz]

theorem design_plane_ceiling_contact :
    Filter.Tendsto (fun x => ((x+16/7-2)/(x+16/7-1)-design_plane_score x)/(x-16/7)^2)
      (nhdsWithin (16/7) {(16/7:ℝ)}ᶜ) (nhds (49/450)) := by
  rw [show (49:ℝ)/450 = 1 / design_plane_den (16/7) by norm_num [design_plane_den]]
  apply design_contact (by norm_num) (design_plane_den_pos (by norm_num))
  · unfold design_plane_den
    fun_prop
  · intro x hx
    rw [one_mul]
    exact design_plane_ceiling_gap hx

theorem design_plane_plateau_contact :
    Filter.Tendsto (fun x => (36/49-design_plane_score x)/(x-19/7)^2)
      (nhdsWithin (19/7) {(19/7:ℝ)}ᶜ) (nhds (3/49)) := by
  rw [show (3:ℝ)/49 = (36/49) / design_plane_den (19/7) by norm_num [design_plane_den]]
  apply design_contact (by norm_num) (design_plane_den_pos (by norm_num))
  · unfold design_plane_den
    fun_prop
  · exact fun _ hx => design_plane_plateau_gap hx

theorem design_four_plateau_contact :
    Filter.Tendsto (fun x => (400/529-quadScore x)/(x-23/12)^2)
      (nhdsWithin (23/12) {(23/12:ℝ)}ᶜ) (nhds (5184000/33860761)) := by
  rw [show (5184000:ℝ)/33860761 =
    ((400/529)*(216/55)) / design_four_den (23/12) by norm_num [design_four_den]]
  apply design_contact (by norm_num) (design_four_den_pos (by norm_num))
  · unfold design_four_den
    fun_prop
  · exact fun _ hx => design_four_plateau_gap hx

/-!
For a tight design with moment I/n the inverse is nI. Its trace is n² and
the j-th dual mass equals n times the leverage aⱼ. Under attenuation by
1/sⱼ the retained value exceeds or equals n(q−1)/(1+n(q−1)) exactly when
aⱼ ≤ sⱼ/q. The clipped ratios min(1,sⱼ/q) are the leverages of a scaled
Parseval frame. Conversely, if all ratios exceeded all corresponding
leverages, the leverage sum would be too small as soon as some sⱼ ≤ q.
-/

section TightMeasurements

variable {n r : ℕ} {w : Fin r → Fin n → ℝ} {s : Fin r → ℝ} {q : ℝ}

def tightValues (n : ℕ) (s : Fin r → ℝ) : Set ℝ :=
  {g | ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧
    (∀ i k, momentEntry w i k = testEye n i k / (n:ℝ)) ∧ protects w s g}

def tightInverse (n : ℕ) (i : Fin n) := (n:ℝ) • testEye n i

theorem tight_inverse (hn : 0 < n)
    (hw : ∀ i k, momentEntry w i k = testEye n i k / (n:ℝ)) :
    momentInverse w (tightInverse n) := by
  intro i
  funext k
  rw [tightInverse,map_smul,Pi.smul_apply,smul_eq_mul,moment_map_eye,hw,
    mul_div_cancel₀ _ (by positivity)]

theorem tight_statistics (w : Fin r → Fin n → ℝ) (j : Fin r) :
    leverage w (tightInverse n) j = n * probeMass w j ∧
    dualMass w (tightInverse n) j = n * leverage w (tightInverse n) j := by
  have he : dualProbe w (tightInverse n) j = (n:ℝ) • w j := by
    funext i
    simp [dualProbe,tightInverse,momentSamples,testEye,ite_mul]
  have ha : leverage w (tightInverse n) j = n * probeMass w j := by
    unfold leverage
    rw [he,map_smul,Pi.smul_apply,smul_eq_mul]
    simp [momentSamples,probeMass,sq]
  refine ⟨ha,?_⟩
  rw [ha]
  simp only [dualMass,he,probeMass,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [sq (n:ℝ),mul_assoc]

theorem tight_value_test (hn : 0 < n)
    (hw : ∀ i k, momentEntry w i k = testEye n i k / (n:ℝ))
    (hq : 1 < q) (j : Fin r) {z : ℝ} (hz : 1 ≤ z) :
    ((n:ℝ)*(q-1)/(1+n*(q-1)) ≤ retainedValue w (tightInverse n) j z ↔
      leverage w (tightInverse n) j ≤ z/q) ∧
    (retainedValue w (tightInverse n) j z ≤ (n:ℝ)*(q-1)/(1+n*(q-1)) ↔
      z/q ≤ leverage w (tightInverse n) j) := by
  have hH := tight_inverse hn hw
  have ht : momentTrace (tightInverse n) = (n:ℝ)^2 := by
    simp [momentTrace,tightInverse,testEye,sq]
  have hp : 0 < 1 + (n:ℝ)*(q-1) := by
    have := sub_pos.mpr hq
    positivity
  have hv := attenuation_trace_pos hH (moment_trace_pos hn hH) j hz
  have hq' := zero_lt_one.trans hq
  have h2 : 0 < (n:ℝ)^2 := by positivity
  have he : (n:ℝ)^2 * (z - leverage w (tightInverse n) j) * (1 + n * (q-1)) -
      n * (q-1) * attenuatedTrace w (tightInverse n) j z =
      n^2 * (z - leverage w (tightInverse n) j * q) := by
    unfold attenuatedTrace
    rw [ht,(tight_statistics w j).2]
    ring
  unfold retainedValue
  rw [div_le_div_iff₀ hp hv,div_le_div_iff₀ hv hp,le_div_iff₀ hq',div_le_iff₀ hq']
  constructor
  · rw [← sub_nonneg,he,← sub_nonneg (a := z)]
    exact mul_nonneg_iff_of_pos_left h2
  · rw [← sub_nonpos,he,← sub_nonpos (a := z)]
    constructor
    · intro h
      by_contra! h'
      exact h.not_gt (mul_pos h2 h')
    · exact mul_nonpos_of_nonneg_of_nonpos h2.le

/-- Realize any leverage vector of total n by a unit-mass tight design. -/
theorem tight_realization (hn : 0 < n) {ell : Fin r → ℝ}
    (hb : ∀ j, 0 ≤ ell j ∧ ell j ≤ 1) (he : ∑ j, ell j = (n:ℝ)) :
    ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧
      (∀ i k, momentEntry w i k = testEye n i k / (n:ℝ)) ∧
      ∀ j, leverage w (tightInverse n) j = ell j := by
  obtain ⟨v,hv,hm⟩ := frame_realization ell hb he
  let w := levelProbe v (fun _ => 1) n
  have hp : (0:ℝ) < n := by positivity
  have hmass (j : Fin r) : probeMass w j = (1/(n:ℝ))*ell j := by
    rw [← hm]
    exact level_mass hp (fun _ => le_refl 1) v j
  refine ⟨w,?_,?_,?_⟩
  · change ∑ j, probeMass w j = 1
    simp_rw [hmass,← Finset.mul_sum,he,div_mul_cancel₀ _ hp.ne']
  · intro i k
    have hh (j : Fin r) : w j i * w j k = (1/(n:ℝ)) * (v j i * v j k) := by
      unfold w levelProbe
      rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity)]
    unfold momentEntry
    simp_rw [hh,← Finset.mul_sum]
    change _ * momentEntry v i k = _
    rw [hv]
    ring
  · intro j
    rw [(tight_statistics w j).1,hmass,← mul_assoc,mul_div_cancel₀ _ hp.ne',one_mul]

/-- Some leverage reaches the corresponding uncapped ratio. -/
theorem tight_bottleneck (hn : 0 < n)
    (hw : ∀ i k, momentEntry w i k = testEye n i k / (n:ℝ))
    (hq : 1 < q) (hsum : (∑ j, min 1 (s j / q)) = (n:ℝ))
    (hi : ∃ i, s i ≤ q) : ∃ j, s j / q ≤ leverage w (tightInverse n) j := by
  have hH := tight_inverse hn hw
  by_contra! h
  have hb (j : Fin r) : leverage w (tightInverse n) j ≤ min 1 (s j / q) :=
    le_min (attenuation_leverage hH j) (h j).le
  obtain ⟨i,hi⟩ := hi
  have he := (Finset.sum_eq_sum_iff_of_le (fun j _ => hb j)).mp
    ((attenuation_sum_leverage hH).trans hsum.symm) i (Finset.mem_univ _)
  rw [min_eq_right ((div_le_one (zero_lt_one.trans hq)).mpr hi)] at he
  exact (h i).ne he

/-- Exact optimum among tight designs with arbitrary positive fractional losses. -/
theorem tight_optimum (hn : 0 < n) (hs : ∀ j, 1 ≤ s j)
    (hq : 1 < q) (hsum : (∑ j, min 1 (s j / q)) = (n:ℝ))
    (hi : ∃ i, s i ≤ q) :
    IsGreatest (tightValues n s) ((n:ℝ)*(q-1)/(1+n*(q-1))) := by
  constructor
  · have hb (j : Fin r) : 0 ≤ min 1 (s j / q) ∧ min 1 (s j / q) ≤ 1 :=
      ⟨le_min zero_le_one (div_nonneg (zero_le_one.trans (hs j))
        (zero_le_one.trans hq.le)),min_le_left _ _⟩
    obtain ⟨w,hm,hw,ha⟩ := tight_realization hn hb hsum
    refine ⟨w,hm,hw,?_⟩
    intro j R hR
    refine le_trans ((tight_value_test hn hw hq j (hs j)).1.mpr ?_)
      ((attenuation_value hn (tight_inverse hn hw) j (hs j)).2 ⟨R,hR,rfl⟩)
    rw [ha]
    exact min_le_right _ _
  · rintro g ⟨w,_,hw,hg⟩
    obtain ⟨j,hj⟩ := tight_bottleneck hn hw hq hsum hi
    obtain ⟨R,hR,hv⟩ := (attenuation_value hn (tight_inverse hn hw) j (hs j)).1
    exact (hg j R hR).trans (hv.le.trans ((tight_value_test hn hw hq j (hs j)).2.mpr hj))

end TightMeasurements

/-- A threshold with at least one uncapped column always exists in the live case.
If the normalization has no such column, it already forces the square case. -/
theorem tight_solution {n r : ℕ} (hn : 0 < n) (hr : n ≤ r) {s : Fin r → ℝ}
    (hs : ∀ j, 1 ≤ s j) (hlive : n < r ∨ ∀ j, 1 < s j) :
    ∃ q : ℝ, 1 < q ∧ (∑ j, min 1 (s j / q)) = (n:ℝ) ∧ (∃ i, s i ≤ q) ∧
      IsGreatest (tightValues n s) ((n:ℝ)*(q-1)/(1+n*(q-1))) := by
  obtain ⟨q,hq,hsum⟩ := reserve_leverage_level hn hr hs hlive
  by_cases h : ∃ i, s i ≤ q
  · exact ⟨q,hq,hsum,h,tight_optimum hn hs hq hsum h⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ s
    ⟨⟨0,hn.trans_le hr⟩,Finset.mem_univ _⟩
  have hlo : q < s i := lt_of_not_ge (fun e => h ⟨i,e⟩)
  have he : (∑ j, min 1 (s j / s i)) = (n:ℝ) := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro j hj
    have h1 : 1 ≤ s j / s i :=
      (le_div_iff₀ (zero_lt_one.trans (hq.trans hlo))).mpr (by simpa using hi j hj)
    have h2 : 1 ≤ s j / q :=
      (le_div_iff₀ (zero_lt_one.trans hq)).mpr (by simpa using hlo.le.trans (hi j hj))
    rw [min_eq_left h1,min_eq_left h2]
  exact ⟨_,hq.trans hlo,he,⟨i,le_rfl⟩,tight_optimum hn hs (hq.trans hlo) he ⟨i,le_rfl⟩⟩

theorem design_plane_tight_low {x : ℝ} (hlo : 9/7 ≤ x) (hhi : x ≤ 16/7) :
    IsGreatest (tightValues 2 ![x,9/7,1]) ((x+16/7-2)/(x+16/7-1)) := by
  let s : Fin 3 → ℝ := ![x,9/7,1]
  let q := (x+16/7)/2
  have hq : 1 < q := by unfold q; linarith
  have hh (j : Fin 3) : s j ≤ q := by
    fin_cases j <;> norm_num [s,q] <;> linarith
  have he (j : Fin 3) : min 1 (s j / q) = s j / q :=
    min_eq_right ((div_le_one (zero_lt_one.trans hq)).mpr (hh j))
  have hsum : (∑ j, min 1 (s j / q)) = ((2:ℕ):ℝ) := by
    simp_rw [he,← Finset.sum_div]
    rw [div_eq_iff (zero_lt_one.trans hq).ne']
    simp [s,Fin.sum_univ_succ,q]
    ring
  have hv := tight_optimum (by decide) (design_plane_live hlo) hq hsum ⟨0,hh 0⟩
  have heq : 1 + 2*(q-1) = x+16/7-1 := by unfold q; ring
  have heq' : 2*(q-1) = x+16/7-2 := by unfold q; ring
  simp only [Nat.cast_ofNat] at hv
  rwa [heq,heq'] at hv

theorem design_plane_tight {x : ℝ} (hx : 16/7 ≤ x) :
    IsGreatest (tightValues 2 ![x,9/7,1]) (18/25) := by
  have he : min 1 (x/(16/7)) = 1 :=
    min_eq_left ((le_div_iff₀ (by norm_num : (0:ℝ) < 16/7)).mpr (by simpa using hx))
  have hsum : (∑ j : Fin 3, min 1 (![x,9/7,1] j / (16/7))) = ((2:ℕ):ℝ) := by
    simp [Fin.sum_univ_succ,he]
    norm_num
  have hv := tight_optimum (by decide) (design_plane_live (by linarith : 9/7 ≤ x))
    (by norm_num : (1:ℝ) < 16/7) hsum ⟨1,by norm_num⟩
  norm_num at hv
  exact hv

theorem design_four_tight {x : ℝ} (hx : 11/6 ≤ x) :
    IsGreatest (tightValues 4 ![x,11/6,22/15,1,1]) (44/59) := by
  have he : min 1 (x/(26/15)) = 1 :=
    min_eq_left ((le_div_iff₀ (by norm_num : (0:ℝ) < 26/15)).mpr (by linarith))
  have hs : ∀ j : Fin 5, 1 ≤ ![x,11/6,22/15,1,1] j := by
    norm_num [Fin.forall_fin_succ]
    linarith
  have hsum : (∑ j : Fin 5, min 1 (![x,11/6,22/15,1,1] j / (26/15))) = ((4:ℕ):ℝ) := by
    simp [Fin.sum_univ_succ,he]
    norm_num
  have hv := tight_optimum (by decide) hs (by norm_num : (1:ℝ) < 26/15) hsum ⟨2,by norm_num⟩
  norm_num at hv
  exact hv

/-!
A linear reaction is measured row by row. The arbitrary-output loss is the
sum of the squared sampled norms of its rows, which agrees with blockLoss
for square matrices. A single nonzero row recovers the vector bound, so
the same constant is sharp for the two tests. A fractional loss budget
is a convex combination of individual losses and the original frame.
For any displacement x, rowwise Cauchy–Schwarz converts the matrix bound
into a bound for the reaction discrepancy at x. This argument uses the
linear maps themselves and imposes no symmetry or trace constraint.
-/

section ReactionCertificates

variable {n r m : ℕ} {w : Fin r → Fin n → ℝ} {s θ : Fin r → ℝ} {d : ℝ}

def reactionApply (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin m) :=
  ∑ k, A i k * x k

def reactionLoss (A : Fin m → Fin n → ℝ) (w : Fin r → Fin n → ℝ) :=
  ∑ j, vectorMass (reactionApply A (w j))

theorem reaction_floor_rows (A : Fin m → Fin n → ℝ) (w : Fin r → Fin n → ℝ) :
    reactionLoss A w = ∑ i, samplePower w (A i) := by
  unfold reactionLoss vectorMass
  rw [Finset.sum_comm]
  rfl

theorem reaction_floor_square (A : Fin n → Fin n → ℝ) (w : Fin r → Fin n → ℝ) :
    reactionLoss A w = blockLoss A w := rfl

theorem reaction_floor_sum (h : ∀ x, d * vectorMass x ≤ samplePower w x)
    (A : Fin m → Fin n → ℝ) : d * blockMass A ≤ reactionLoss A w := by
  change d * (∑ i, vectorMass (A i)) ≤ _
  rw [Finset.mul_sum,reaction_floor_rows]
  exact Finset.sum_le_sum fun i _ => h (A i)

/-- A single active row recovers the directional bound from the matrix bound. -/
theorem reaction_floor_vector_iff (hm : 0 < m) :
    (∀ x, d * vectorMass x ≤ samplePower w x) ↔
      ∀ A : Fin m → Fin n → ℝ, d * blockMass A ≤ reactionLoss A w := by
  refine ⟨fun h => reaction_floor_sum h,?_⟩
  intro h x
  let k : Fin m := ⟨0,hm⟩
  let A := fun i : Fin m => if i = k then x else 0
  have hmA : blockMass A = vectorMass x := by
    change ∑ i, vectorMass (A i) = _
    have hz : vectorMass (0 : Fin n → ℝ) = 0 := by simp [vectorMass]
    simp [A,apply_ite vectorMass,hz]
  have hlA : reactionLoss A w = samplePower w x := by
    rw [reaction_floor_rows]
    have hz : samplePower w 0 = 0 := by simp [samplePower,vectorMass]
    simp [A,apply_ite (samplePower w),hz]
  simpa only [hmA,hlA] using h A

/-- Every rectangular output obeys the same lower bound. -/
theorem reaction_floor_rectangular :
    directionSafe w s d ↔ ∀ (j : Fin r) (m : ℕ) (A : Fin m → Fin n → ℝ),
      d * blockMass A ≤ reactionLoss A (attenuate w j (s j)) := by
  constructor
  · exact fun h j _ => reaction_floor_sum (h j)
  · exact fun h j => (reaction_floor_vector_iff (by decide : 0 < 1)).mpr (h j 1)

/-- On square matrices the measured loss is the original block loss. -/
theorem reaction_floor_iff (hn : 0 < n) :
    directionSafe w s d ↔ ∀ (j : Fin r) (A : Fin n → Fin n → ℝ),
      d * blockMass A ≤ blockLoss A (attenuate w j (s j)) := by
  unfold directionSafe
  exact forall_congr' fun _ => reaction_floor_vector_iff hn

/-- The lower bound for all individual losses is equivalent to the same
bound for all shared budgets, including a partially unspent budget. -/
theorem reaction_floor_spread_iff (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) :
    directionSafe w s d ↔ ∀ θ, spreadBudget θ → ∀ A : Fin n → Fin n → ℝ,
      d * blockMass A ≤ blockLoss A (spreadBlock w s θ) := by
  rw [reaction_floor_iff hn]
  constructor
  · intro h θ ht A
    let j : Fin r := ⟨0,hr⟩
    have hu : d * blockMass A ≤ blockLoss A w := by
      refine (h j A).trans ?_
      rw [spread_vertex_loss hs]
      exact sub_le_self _ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (zero_le_one.trans (hs j)))
    rw [spread_affine hs ht]
    calc
      _ = (1 - ∑ j, θ j) * (d * blockMass A) + ∑ j, θ j * (d * blockMass A) := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2))
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i A) (ht.1 i))
  · intro h j A
    obtain ⟨ht,hv⟩ := spread_vertex w s j
    rw [← hv]
    exact h _ ht A

theorem reaction_floor_spread_rectangular (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ j, 1 ≤ s j) :
    directionSafe w s d ↔ ∀ θ, spreadBudget θ → ∀ (m : ℕ) (A : Fin m → Fin n → ℝ),
      d * blockMass A ≤ reactionLoss A (spreadBlock w s θ) := by
  rw [reaction_floor_spread_iff hn hr hs]
  constructor
  · intro h θ ht _
    exact reaction_floor_sum ((reaction_floor_vector_iff hn).mpr (h θ ht))
  · exact fun h θ ht => h θ ht n

theorem reaction_floor_cauchy (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    vectorMass (reactionApply A x) ≤ blockMass A * vectorMass x := by
  unfold blockMass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

theorem reaction_floor_action (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ j, 1 ≤ s j) (ht : spreadBudget θ) (hd : 0 ≤ d)
    (h : directionSafe w s d) (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    d * vectorMass (reactionApply A x) ≤
      vectorMass x * reactionLoss A (spreadBlock w s θ) := by
  refine (mul_le_mul_of_nonneg_left (reaction_floor_cauchy A x) hd).trans ?_
  rw [← mul_assoc,mul_comm _ (vectorMass x)]
  exact mul_le_mul_of_nonneg_left
    ((reaction_floor_spread_rectangular hn hr hs).mp h θ ht m A)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem reaction_floor_sub (K N : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    reactionApply (K-N) x = reactionApply K x - reactionApply N x := by
  funext i
  simp [reactionApply,sub_mul,Finset.sum_sub_distrib]

/-- The observed squared error of two linear response maps bounds their
reaction discrepancy at every displacement, even outside the tests. -/
theorem reaction_floor_response (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ j, 1 ≤ s j) (ht : spreadBudget θ) (hd : 0 ≤ d)
    (h : directionSafe w s d) (K N : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    d * vectorMass (reactionApply K x - reactionApply N x) ≤
      vectorMass x * blockLoss (K-N) (spreadBlock w s θ) := by
  rw [← reaction_floor_sub]
  exact reaction_floor_action hn hr hs ht hd h (K-N) x

/-- Evaluating a single-row map at its own row attains equality in Cauchy–Schwarz.
Thus the bound for all reaction discrepancies has the same sharp constant. -/
theorem reaction_floor_response_iff (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ j, 1 ≤ s j) (hd : 0 ≤ d) :
    directionSafe w s d ↔ ∀ θ, spreadBudget θ →
      ∀ (K N : Fin n → Fin n → ℝ) (x : Fin n → ℝ),
        d * vectorMass (reactionApply K x - reactionApply N x) ≤
          vectorMass x * blockLoss (K-N) (spreadBlock w s θ) := by
  refine ⟨fun h _ ht => reaction_floor_response hn hr hs ht hd h,?_⟩
  intro h j x
  have hx : 0 ≤ vectorMass x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz,mul_zero]
    unfold samplePower vectorMass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let i : Fin n := ⟨0,hn⟩
  let A := fun k : Fin n => if k = i then x else 0
  have hrow (k : Fin n) :
      reactionApply A x k = if k = i then vectorMass x else 0 := by
    by_cases hk : k = i <;> simp [reactionApply,A,hk,vectorMass,sq]
  have hm : vectorMass (reactionApply A x) = (vectorMass x)^2 := by
    change ∑ k, (reactionApply A x k)^2 = _
    simp [hrow,ite_pow]
  let u := attenuate w j (s j)
  have hl : blockLoss A u = samplePower u x := by
    rw [← reaction_floor_square,reaction_floor_rows]
    have hz : samplePower u 0 = 0 := by simp [samplePower,vectorMass]
    simp [A,apply_ite (samplePower u),hz]
  obtain ⟨ht,hv⟩ := spread_vertex w s j
  have he := h _ ht A 0 x
  rw [← reaction_floor_sub,sub_zero,hv,hm,hl,pow_two,← mul_assoc,mul_comm (vectorMass x)] at he
  exact (mul_le_mul_iff_left₀ hp).mp he

end ReactionCertificates

end

section

variable {n r : ℕ} {s ell y : Fin r → ℝ} {M L : ℝ}

theorem reserve_optimum (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L) :
    IsGreatest (designValues n s) ((n:ℝ)^2 / (probeSum n y M)^2) := by
  obtain ⟨v,hv,hm⟩ := frame_realization ell
    (fun j => ⟨(hp.2.2.2 j).1.1.le,(hp.2.2.2 j).1.2⟩) hp.2.1
  exact level_attains hn hr hs hp hv hm

/-- All dimensions and positive numbers of tests. The extremum includes a
simultaneous witness for every single attenuation of the same input block. -/
theorem reserve_solution (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) :
    (r < n ∨ (r = n ∧ ∃ j, s j = 1)) ∧ IsGreatest (designValues n s) 0 ∨
    ∃ (ell y : Fin r → ℝ) (M L : ℝ), reserveProfile n s ell y M L ∧
      0 < (n:ℝ)^2/(probeSum n y M)^2 ∧
      IsGreatest (designValues n s) ((n:ℝ)^2/(probeSum n y M)^2) := by
  by_cases hz : r < n ∨ (r = n ∧ ∃ j, s j = 1)
  · exact Or.inl ⟨hz,reserve_short hn hr s hz⟩
  have hd : n ≤ r := le_of_not_gt (fun h => hz (Or.inl h))
  have hl : n < r ∨ ∀ j, 1 < s j := by
    rcases hd.eq_or_lt with h|h
    · exact Or.inr fun j => lt_of_le_of_ne (hs j) (fun e => hz (Or.inr ⟨h.symm,j,e.symm⟩))
    exact Or.inl h
  obtain ⟨ell,y,M,L,_,_,hp⟩ := reserve_common_levels hn hd hs hl
  have hS := reserve_pos hn hp
  exact Or.inr ⟨ell,y,M,L,hp,by positivity,reserve_optimum hn hr hs hp⟩

theorem design_plane_exact {x : ℝ} (hx : 9/7 ≤ x) :
    IsGreatest (designValues 2 ![x,9/7,1])
      (if x ≤ 16/7 then (x+16/7-2)/(x+16/7-1)
       else if x ≤ 19/7 then 4*(x-1)*(9/7)/((x-1+9/7)*(x-1+9/7+1))
       else 36/49) := by
  have h (g : ℝ) (he : ∃ (ell y : Fin 3 → ℝ) (M L : ℝ),
      reserveProfile 2 ![x,9/7,1] ell y M L ∧ (2:ℝ)^2/(probeSum 2 y M)^2 = g) :
      IsGreatest (designValues 2 ![x,9/7,1]) g := by
    obtain ⟨ell,y,M,L,hp,rfl⟩ := he
    simpa using reserve_optimum (by decide) (by decide) (design_plane_live hx) hp
  split
  · exact h _ (design_plane_low hx (by assumption))
  split
  · exact h _ (design_plane_middle (by linarith) (by assumption))
  exact h _ (design_plane_high (by linarith))

theorem design_quad_exact {x : ℝ} (hx : 11/6 ≤ x) :
    IsGreatest (designValues 4 (quadProfile x))
      (if x ≤ 23/12 then quadScore x else 400/529) := by
  have h (g : ℝ) (he : ∃ (ell y : Fin 5 → ℝ) (M L : ℝ),
      reserveProfile 4 (quadProfile x) ell y M L ∧ (4:ℝ)^2/(probeSum 4 y M)^2 = g) :
      IsGreatest (designValues 4 (quadProfile x)) g := by
    obtain ⟨ell,y,M,L,hp,rfl⟩ := he
    simpa using reserve_optimum (by decide) (by decide) (design_quad_admissible hx) hp
  split
  · exact h _ (design_quad_lower hx (by assumption))
  exact h _ (design_quad_upper (by linarith))

theorem floor_optimum {q : ℝ} (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) :
    IsGreatest (floorValues n s) (1/floorTotal s ell) :=
  ⟨floor_attains hn hs hl,fun _ h => floor_bound hn hr hs hl _ h⟩

theorem floor_solution (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) :
    (r < n ∨ (r = n ∧ ∃ j, s j = 1)) ∧ IsGreatest (floorValues n s) 0 ∨
    ∃ (ell : Fin r → ℝ) (q : ℝ), floorLevel n s ell q ∧
      0 < 1/floorTotal s ell ∧ IsGreatest (floorValues n s) (1/floorTotal s ell) := by
  by_cases hz : r < n ∨ (r = n ∧ ∃ j, s j = 1)
  · exact Or.inl ⟨hz,floor_short hn hr hs hz⟩
  have hd : n ≤ r := le_of_not_gt (fun h => hz (Or.inl h))
  have hv : n < r ∨ ∀ j, 1 < s j := by
    rcases hd.eq_or_lt with h|h
    · exact Or.inr fun j => lt_of_le_of_ne (hs j) (fun e => hz (Or.inr ⟨h.symm,j,e.symm⟩))
    exact Or.inl h
  obtain ⟨q,hq,h⟩ := reserve_leverage_level hn hd hs hv
  let a (j : Fin r) := min 1 (s j / q)
  have ha : floorLevel n s a q := ⟨hq,h,fun _ => rfl⟩
  exact Or.inr ⟨a,q,ha,one_div_pos.mpr (floor_total_pos hn hs ha),floor_optimum hn hr hs ha⟩

variable {q : ℝ}

def commonDesign (n : ℕ) (s : Fin r → ℝ) :=
  ∃ (w : Fin r → Fin n → ℝ) (g d : ℝ), blockMass w = 1 ∧
    IsGreatest (designValues n s) g ∧ IsGreatest (floorValues n s) d ∧
    protects w s g ∧ directionSafe w s d

/-- The same displacement block is optimal for both criteria precisely when
the two prescriptions agree on the mass of every row. -/
theorem common_design_iff (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hp : reserveProfile n s ell y M L) (hl : floorLevel n s ell q) :
    commonDesign n s ↔ ∀ j, y j * ell j / probeSum n y M =
      1 / floorTotal s ell * floorTerm (s j) (ell j) := by
  have hA := reserve_optimum hn hr hs hp
  have hE := floor_optimum hn hr hs hl
  constructor
  · rintro ⟨w,g,d,hw,hg,hd,ha,he⟩
    rw [hg.unique hA] at ha
    rw [hd.unique hE] at he
    intro j
    rw [← reserve_unique_masses hn hr hs hp rfl hw ha j, floor_unique_masses hn hr hs hl hw he]
  intro hm
  obtain ⟨v,hv,hv'⟩ := frame_realization ell
    (fun j => ⟨(hp.2.2.2 j).1.1.le,(hp.2.2.2 j).1.2⟩) hp.2.1
  let w := levelProbe v y (probeSum n y M)
  have hw : blockMass w = 1 ∧ protects w s ((n:ℝ)^2/(probeSum n y M)^2) :=
    (reserve_all_designs hn hr hs hp rfl).mpr ⟨v,hv,hv',rfl⟩
  have heq : w = floorFrame v s ell (1/floorTotal s ell) := by
    funext j i
    have hz := (hp.2.2.2 j).1.1
    have hh : y j / probeSum n y M = 1/floorTotal s ell * s j / (s j - ell j) := by
      apply mul_right_cancel₀ hz.ne'
      rw [div_mul_eq_mul_div,hm j,div_mul_eq_mul_div,floorTerm]
      ring
    simp only [w,levelProbe, floorFrame,hh]
  refine ⟨w,_,_,hw.1,hA,hE,hw.2,?_⟩
  rw [heq]
  exact floor_frame_safe hs hl hv hv' (one_div_pos.mpr (floor_total_pos hn hs hl))

theorem common_levels_optima (hn : 0 < n) (hr : n ≤ r) (hs : ∀ j, 1 ≤ s j)
    (hlive : n < r ∨ ∀ j, 1 < s j) :
    ∃ (ell y : Fin r → ℝ) (M L q : ℝ), floorLevel n s ell q ∧
      reserveProfile n s ell y M L ∧
      IsGreatest (designValues n s) ((n:ℝ)^2/(probeSum n y M)^2) ∧
      IsGreatest (floorValues n s) (1/floorTotal s ell) ∧
      (commonDesign n s ↔ ∀ j, y j * ell j / probeSum n y M =
        1 / floorTotal s ell * floorTerm (s j) (ell j)) := by
  obtain ⟨a,b,c,u,p,hf,hg⟩ := reserve_common_levels hn hr hs hlive
  have hr' := hn.trans_le hr
  exact ⟨a,b,c,u,p,hf,hg,reserve_optimum hn hr' hs hg,
    floor_optimum hn hr' hs hf,common_design_iff hn hr' hs hg hf⟩

theorem floor_plane_exact {x : ℝ} (hx : 9/7 ≤ x) :
    IsGreatest (floorValues 2 ![x,9/7,1])
      (if x ≤ 16/7 then (7*x+2)/(2*(7*x+16)) else 9*(x-1)/(25*x-16)) := by
  split
  · obtain ⟨hl,hv⟩ := floor_plane_low hx (by assumption)
    rw [← hv]
    exact floor_optimum (by decide) (by decide) (design_plane_live hx) hl
  obtain ⟨hl,hv⟩ := floor_plane_high (x:=x) (by linarith)
  rw [← hv]
  exact floor_optimum (by decide) (by decide) (design_plane_live hx) hl

theorem floor_quad_exact {x : ℝ} (hx : 11/6 ≤ x) :
    IsGreatest (floorValues 4 (quadProfile x)) (55*(x-1)/(436*x-381)) := by
  obtain ⟨hl,hv⟩ := floor_quad_profile hx
  rw [← hv]
  exact floor_optimum (by decide) (by decide) (design_quad_admissible hx) hl

/-! The joint frontier. The upper bound optimizes over all planar
probe blocks, with no restriction on their axes or signs. -/

def jointValues (n : ℕ) (s : Fin r → ℝ) (d : ℝ) : Set ℝ :=
  {g | ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧ protects w s g ∧ directionSafe w s d}

variable {x p a b c z g d : ℝ}

theorem frontier_square {w : Fin 3 → Fin 2 → ℝ} {H : Fin 2 → Fin 2 → ℝ}
    (hw : blockMass w = 1) (hH : momentInverse w H) (z M : ℝ) :
    (z+M)^2 + 2*(z+M)*(M-z)*(1-leverage w H 0) ≤
    z^2 * dualMass w H 0 + M^2 * (dualMass w H 1 + dualMass w H 2) := by
  let y : Fin 3 → ℝ := ![z,M,M]
  have he : 0 ≤ ∑ j, ∑ i, (y j * dualProbe w H j i - (z+M) * w j i)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha := attenuation_sum_leverage hH
  have hp : ∑ j, probeMass w j = 1 := hw
  simp_rw [probe_square] at he
  norm_num [Fin.sum_univ_succ,y] at he ha hp
  linear_combination he + (z+M)^2 * hp - 2*(z+M)*M * ha

theorem frontier_head_limit (hx : 16/7 ≤ x) (ha : a ≤ 1) (hp : 0 < p)
    (hb : (x-1)/x*p*b ≤ a-a^2/x) : b ≤ 1/p := by
  have hx' : 0 < x := by linarith
  have he : a-a^2/x ≤ (x-1)/x := by
    rw [show a - a^2/x = (a*x-a^2)/x by field_simp,div_le_div_iff_of_pos_right hx']
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ x-1-a by linarith)]
  rw [le_div_iff₀ hp,mul_comm]
  apply le_of_mul_le_mul_left _ (div_pos (show 0 < x-1 by linarith) hx')
  rw [← mul_assoc,mul_one]
  exact hb.trans he

theorem frontier_tail_limit {a₂ a₃ b₂ b₃ : ℝ}
    (ha : a + a₂ + a₃ = 2) (h₂ : d*b₂ ≤ a₂ - a₂^2/(9/7))
    (h₃ : d*b₃ ≤ a₃ - a₃^2/1) :
    d*(b₂+b₃) ≤ 9/16 + (1-a)/8 := by
  rw [show a = 2 - a₂ - a₃ by linarith only [ha]]
  linarith only [h₂,h₃,sq_nonneg (a₂-9/16),sq_nonneg (a₃-7/16),
    show 0 ≤ (7/9:ℝ)*(a₂-9/16)^2 by positivity]

theorem frontier_support_left (hp : 3/7 ≤ p) (hu : p ≤ 1/2)
    (ha : a ≤ 1) (hb : b ≤ 1/p)
    (hs : ∀ z M : ℝ, (z+M)^2 + 2*(z+M)*(M-z)*(1-a) ≤ z^2*b + M^2*c) :
    1/p + 16/(9*(1-p)) ≤ b + (16/9)*c := by
  have hp' : 0 < p := by linarith
  have hu' : 0 < 1-p := by linarith
  let k := 4/3*p/(1-p)
  have hk : 1 ≤ k := (le_div_iff₀ hu').mpr (by linarith)
  have hq : k ≤ 4/3 := (div_le_iff₀ hu').mpr (by linarith)
  have h₁ : 0 ≤ 2*(k+4/3)*(4/3-k)*(1-a) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h₂ : (k^2-1)*b ≤ (k^2-1)*(1/p) := mul_le_mul_of_nonneg_left hb (by nlinarith)
  have he : 1/p + 16/(9*(1-p)) = (k+4/3)^2 - (k^2-1)*(1/p) := by
    unfold k
    field_simp
    ring
  rw [he]
  linarith only [hs k (4/3),h₁,h₂]

theorem frontier_support_right (hp : 0 < p) (hu : p ≤ 3/7)
    (ha : a ≤ 1) (hc : (9/16*(1-p))*c ≤ 9/16 + (1-a)/8)
    (hs : ∀ z M : ℝ, (z+M)^2 + 2*(z+M)*(M-z)*(1-a) ≤ z^2*b + M^2*c) :
    1/p + 16/(9*(1-p)) ≤ b + (16/9)*c := by
  have hu' : 0 < 1-p := by linarith
  let k := (1-p)/p
  have hk : 4/3 ≤ k := (le_div_iff₀ hp).mpr (by linarith)
  have hq : 0 ≤ k^2-16/9 := by nlinarith
  have hv : c ≤ 1/(1-p) + (1-a) := by
    apply le_of_mul_le_mul_left _ (show 0 < (9/16:ℝ)*(1-p) by positivity)
    rw [mul_add,show 9/16*(1-p)*(1/(1-p)) = 9/16 by field_simp]
    nlinarith only [hc, mul_nonneg (show 0 ≤ 9/16*(1-p)-1/8 by linarith)
      (show 0 ≤ 1-a by linarith)]
  have h₁ : 0 ≤ (k^2 - 2/9)*(1-a) := mul_nonneg (by linarith) (by linarith)
  have he : 1/p + 16/(9*(1-p)) = (1+k)^2 - (k^2-16/9)*(1/(1-p)) := by
    unfold k
    field_simp
    ring
  rw [he]
  linarith only [hs 1 k,h₁,mul_le_mul_of_nonneg_left hv hq]

def frontierParam (x p : ℝ) :=
  16/7 ≤ x ∧ 0 < p ∧ p ≤ 1/2 ∧ (9/7)*(1-p) ≤ (x-1)*p ∧
    ((3/7 ≤ p ∧ (x-1)/x*p ≤ 9/16*(1-p)) ∨
     (p ≤ 3/7 ∧ 9/16*(1-p) ≤ (x-1)/x*p))

theorem frontier_direction {w : Fin 3 → Fin 2 → ℝ} {H : Fin 2 → Fin 2 → ℝ}
    (hs : ∀ j : Fin 3, 1 ≤ ![x,9/7,1] j)
    (hH : momentInverse w H) (hf : directionSafe w ![x,9/7,1] d) (j : Fin 3) :
    d * dualMass w H j ≤ leverage w H j - leverage w H j ^ 2 / ![x,9/7,1] j := by
  have hu := hf j (dualProbe w H j)
  rw [sample_loss _ _ _ (hs j),show samplePower w (dualProbe w H j) =
    leverage w H j from attenuation_leverage_eq hH j] at hu
  exact hu

theorem frontier_tail {w : Fin 3 → Fin 2 → ℝ} {H : Fin 2 → Fin 2 → ℝ}
    (hs : ∀ j : Fin 3, 1 ≤ ![x,9/7,1] j)
    (hH : momentInverse w H) (hg : 0 < g) (hp : protects w ![x,9/7,1] g) :
    dualMass w H 0 + (16/9) * (dualMass w H 1 + dualMass w H 2) ≤ 4/g := by
  have hb := (attenuation_criterion (by decide) hH hs hg).mp hp
  have ht := (attenuation_cost (by decide) hH hs hb).1
  have ha := attenuation_sum_leverage hH
  have hm := attenuation_sum_dual hH
  have hv := attenuation_leverage hH 0
  have h1 := hb 1
  have h2 := hb 2
  norm_num [Fin.sum_univ_succ] at ha hm h1 h2 ht
  have ht' : 1 ≤ leverage w H 1 + leverage w H 2 := by linarith only [ha,hv]
  have hq := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr ht.le)
  linarith only [h1,h2,hq,hm]

theorem frontier_upper (hp : frontierParam x p)
    (hg : g ∈ jointValues 2 ![x,9/7,1] (planeFloor x p)) :
    g ≤ planeTrace p := by
  rcases hp with ⟨hx,hp,hu,_,hd⟩
  obtain ⟨w,hw,ha,hf⟩ := hg
  have hq : 0 < 1-p := by linarith
  have hpos : 0 < 1/p + 16/(9*(1-p)) := by positivity
  by_cases hv : 0 < g
  · obtain ⟨H,hH⟩ := moment_exists_inverse (attenuation_injective (by decide) hv ha)
    have hs := design_plane_live (x:=x) (by linarith)
    have ht := frontier_tail hs hH hv ha
    have hh := frontier_direction hs hH hf
    have hl := attenuation_leverage hH 0
    have he : 1/p + 16/(9*(1-p)) ≤
        dualMass w H 0 + 16/9*(dualMass w H 1+dualMass w H 2) := by
      rcases hd with ⟨hm,h⟩|⟨hm,h⟩
      · have he := hh 0
        rw [planeFloor,min_eq_left h] at he
        exact frontier_support_left hm hu hl (frontier_head_limit hx hl hp he)
          (frontier_square hw hH)
      have he := attenuation_sum_leverage hH
      norm_num [Fin.sum_univ_succ] at he
      unfold planeFloor at hh
      rw [min_eq_right h] at hh
      exact frontier_support_right hp hm hl (frontier_tail_limit (by rw [add_assoc]; exact he) (a₂:=leverage w H 1) (a₃:=leverage w H 2) (hh 1) (hh 2))
        (frontier_square hw hH)
    rw [planeTrace,le_div_iff₀ hpos,mul_comm]
    exact (le_div_iff₀ hv).mp (he.trans ht)
  exact (not_lt.mp hv).trans (div_nonneg (by norm_num) hpos.le)

theorem frontier_exact (hp : frontierParam x p) :
    IsGreatest (jointValues 2 ![x,9/7,1] (planeFloor x p)) (planeTrace p) := by
  refine ⟨?_,fun _ hg => frontier_upper hp hg⟩
  obtain ⟨hx,hl,hu,ht,_⟩ := hp
  have hh : p < 1 := by linarith
  exact ⟨planeAxes p,plane_axes_mass hl hh,plane_axes_protects hx hl hh ht,
    plane_axes_safe hx hl hh⟩

def traceAllocation (x : ℝ) := max (3/7) (9/(7*x+2))

def directionAllocation (x : ℝ) := 9*x/(25*x-16)

def constrainedAllocation (x d : ℝ) :=
  min (max (traceAllocation x) (d*x/(x-1))) (1-16*d/9)

theorem frontier_allocation (hx : 16/7 ≤ x) :
    3/7 ≤ traceAllocation x ∧ traceAllocation x ≤ 1/2 ∧
    9/(7*x+2) ≤ directionAllocation x ∧ directionAllocation x ≤ 1/2 := by
  have h₁ : 0 < 7*x+2 := by linarith
  have h₂ : 0 < 25*x-16 := by linarith
  unfold traceAllocation directionAllocation
  refine ⟨le_max_left _ _,max_le (by norm_num) ((div_le_iff₀ h₁).mpr (by linarith)),?_,
    (div_le_iff₀ h₂).mpr (by linarith)⟩
  rw [div_le_div_iff₀ h₁ h₂]
  nlinarith only [mul_nonneg (show 0 ≤ x-16/7 by linarith) (show 0 ≤ x-1 by linarith)]

theorem frontier_branch (hx : 16/7 ≤ x) :
    ((x-1)/x*p ≤ 9/16*(1-p) ↔ p ≤ directionAllocation x) ∧
    (9/16*(1-p) ≤ (x-1)/x*p ↔ directionAllocation x ≤ p) ∧
    ((9/7)*(1-p) ≤ (x-1)*p ↔ 9/(7*x+2) ≤ p) := by
  have hz : 0 < x := by linarith
  have h₁ : 0 < 7*x+2 := by linarith
  have h₂ : 0 < 25*x-16 := by linarith
  rw [directionAllocation,div_mul_eq_mul_div,div_le_iff₀ hz,le_div_iff₀ h₂,
    le_div_iff₀ hz,div_le_iff₀ h₂,div_le_iff₀ h₁]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith only [h]

theorem frontier_start (hx : 16/7 ≤ x) :
    IsGreatest (designValues 2 ![x,9/7,1]) (planeTrace (traceAllocation x)) := by
  have h₁ : 0 < 7*x+2 := by linarith
  have h₂ : 0 < x-1 := by linarith
  have h₃ : 0 < 7*x-7 := by linarith
  rcases le_total x (19/7) with hu|hu
  · have hp : traceAllocation x = 9/(7*x+2) :=
      max_eq_right ((le_div_iff₀ h₁).mpr (by linarith))
    obtain ⟨ell,y,M,L,he,hg⟩ := design_plane_middle hx hu
    have ha := reserve_optimum (by decide) (by decide)
      (design_plane_live (x:=x) (by linarith)) he
    simp only [Nat.cast_ofNat] at ha
    rw [hg] at ha
    rw [hp,show planeTrace (9/(7*x+2)) =
        4*(x-1)*(9/7)/((x-1+9/7)*(x-1+9/7+1)) by
          unfold planeTrace
          rw [show 1 - 9/(7*x+2) = (7*x-7)/(7*x+2) by field_simp;ring]
          field_simp
          ring]
    exact ha
  have hp : traceAllocation x = 3/7 := max_eq_left ((div_le_iff₀ h₁).mpr (by linarith))
  obtain ⟨ell,y,M,L,he,hg⟩ := design_plane_high hu
  rw [hp,show planeTrace (3/7) = 36/49 by norm_num [planeTrace],← hg]
  simpa using reserve_optimum (by decide) (by decide)
    (design_plane_live (x:=x) (by linarith)) he

theorem frontier_end (hx : 16/7 ≤ x) :
    IsGreatest (floorValues 2 ![x,9/7,1]) (9*(x-1)/(25*x-16)) := by
  obtain ⟨hf,he⟩ := floor_plane_high hx
  rw [← he]
  exact floor_optimum (by decide) (by decide) (design_plane_live (by linarith)) hf

theorem frontier_empty (hx : 16/7 ≤ x) (hd : 9*(x-1)/(25*x-16) < d) :
    jointValues 2 ![x,9/7,1] d = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro g ⟨w,hw,_,hf⟩
  exact hd.not_ge ((frontier_end hx).2 ⟨w,hw,hf⟩)

theorem frontier_limits (hx : 16/7 ≤ x) (hd : d ≤ 9*(x-1)/(25*x-16)) :
    d*x/(x-1) ≤ directionAllocation x ∧ directionAllocation x ≤ 1-16*d/9 := by
  have hx' : 0 < x := by linarith
  have ha : 0 < x-1 := by linarith
  have hb : 0 < 25*x-16 := by linarith
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hx'.le) ha.le)
      (le_of_eq (by unfold directionAllocation;field_simp))
  have he : directionAllocation x = 1-16*(9*(x-1)/(25*x-16))/9 := by
    unfold directionAllocation
    rw [div_eq_iff hb.ne']
    rw [sub_mul,div_mul_eq_mul_div,mul_assoc (16:ℝ),div_mul_cancel₀ _ hb.ne']
    ring
  linarith only [hd,he]

theorem frontier_clamp (hx : 16/7 ≤ x) (hd : d ≤ 9*(x-1)/(25*x-16)) :
    (constrainedAllocation x d = traceAllocation x ∧ d ≤ planeFloor x (traceAllocation x)) ∨
    (frontierParam x (constrainedAllocation x d) ∧
      planeFloor x (constrainedAllocation x d) = d) := by
  obtain ⟨h1,h2,h3,h4⟩ := frontier_allocation hx
  have h5 : 9/(7*x+2) ≤ traceAllocation x := le_max_right _ _
  have hp : 0 < 9/(7*x+2) := by
    have : 0 < 7*x+2 := by linarith
    positivity
  have hx' : 0 < x := by linarith
  have ha : 0 < x-1 := by linarith
  obtain ⟨hl,hu⟩ := frontier_limits hx hd
  by_cases h : traceAllocation x < d*x/(x-1)
  · have hv : constrainedAllocation x d = d*x/(x-1) := by
      rw [constrainedAllocation,max_eq_right h.le,min_eq_left (hl.trans hu)]
    right
    rw [hv]
    have he := (frontier_branch (p:=d*x/(x-1)) hx).1.mpr hl
    refine ⟨⟨hx,hp.trans_le (h5.trans h.le),hl.trans h4,
      (frontier_branch hx).2.2.mpr (h5.trans h.le), Or.inl ⟨h1.trans h.le,he⟩⟩,?_⟩
    rw [planeFloor,min_eq_left he]
    field_simp
  rw [constrainedAllocation,max_eq_left (not_lt.mp h)]
  rcases le_total (traceAllocation x) (1-16*d/9) with hh|hh
  · left
    rw [min_eq_left hh]
    refine ⟨rfl,le_min ?_ (by linarith)⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hx']
    linarith only [(div_le_iff₀ ha).mp (not_lt.mp h)]
  by_cases hlo : 3/7 ≤ 1-16*d/9
  · left
    have he : traceAllocation x ≤ 1-16*d/9 := max_le hlo (h3.trans hu)
    rw [min_eq_left he]
    refine ⟨rfl,le_min ?_ (by linarith)⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hx']
    linarith only [(div_le_iff₀ ha).mp (not_lt.mp h)]
  right
  rw [min_eq_right hh]
  have he := (frontier_branch (p:=1-16*d/9) hx).2.1.mpr hu
  refine ⟨⟨hx,hp.trans_le (h3.trans hu),hh.trans h2,
    (frontier_branch hx).2.2.mpr (h3.trans hu), Or.inr ⟨le_of_not_ge hlo,he⟩⟩,?_⟩
  rw [planeFloor,min_eq_right he]
  ring

/-- Given a prescribed directional gain, maximize the trace guarantee. -/
theorem frontier_constrained (hx : 16/7 ≤ x) (hd : d ≤ 9*(x-1)/(25*x-16)) :
    IsGreatest (jointValues 2 ![x,9/7,1] d) (planeTrace (constrainedAllocation x d)) := by
  rcases frontier_clamp hx hd with ⟨he,hf⟩|⟨hp,he⟩
  · rw [he]
    obtain ⟨h1,h2,_,_⟩ := frontier_allocation hx
    have hp : 0 < traceAllocation x := by linarith
    have hu : traceAllocation x < 1 := by linarith
    have hh := (frontier_branch (p:=traceAllocation x) hx).2.2.mpr (le_max_right _ _)
    refine ⟨⟨planeAxes (traceAllocation x), plane_axes_mass hp hu,
      plane_axes_protects hx hp hu hh,(plane_axes_floor_iff hx hp hu d).mpr hf⟩,?_⟩
    rintro _ ⟨w,hw,hg,_⟩
    exact (frontier_start hx).2 ⟨w,hw,hg⟩
  have hv := frontier_exact hp
  rw [he] at hv
  exact hv

theorem frontier_end_witness (hx : 16/7 ≤ x) :
    blockMass (planeAxes (directionAllocation x)) = 1 ∧
      directionSafe (planeAxes (directionAllocation x)) ![x,9/7,1] (9*(x-1)/(25*x-16)) := by
  have hx' : 0 < x := by linarith
  obtain ⟨_,_,hl,hu⟩ := frontier_allocation hx
  have hp := lt_of_lt_of_le (show 0 < 9/(7*x+2) by positivity) hl
  have hq : directionAllocation x < 1 := by linarith
  refine ⟨plane_axes_mass hp hq,(plane_axes_floor_iff hx hp hq _).mpr ?_⟩
  rw [planeFloor,min_eq_left ((frontier_branch hx).1.mpr le_rfl)]
  have h1 : 0 < x := by linarith
  have h2 : 0 < 25*x-16 := by linarith
  unfold directionAllocation
  exact le_of_eq (by field_simp)

theorem plane_axes_first (hp : 0 < p) :
    probeMass (planeAxes p) 0 = p := by
  simp [probeMass,planeAxes,Fin.sum_univ_succ,Real.sq_sqrt hp.le]

theorem frontier_same_mass (hx : 16/7 ≤ x) :
    commonDesign 2 ![x,9/7,1] ↔ traceAllocation x = directionAllocation x := by
  have hs := design_plane_live (x:=x) (by linarith)
  obtain ⟨h1,h2,hl,_⟩ := frontier_allocation hx
  have hp : 0 < traceAllocation x := by linarith
  have hu : traceAllocation x < 1 := by linarith
  have hx' : 0 < x := by linarith
  have hd : 0 < directionAllocation x := by
    exact lt_of_lt_of_le (by positivity) hl
  have ht := (frontier_branch (p:=traceAllocation x) hx).2.2.mpr (le_max_right _ _)
  have hg := plane_axes_protects hx hp hu ht
  have hv := plane_axes_mass hp hu
  obtain ⟨hb,hf⟩ := frontier_end_witness hx
  constructor
  · rintro ⟨w,g,d,hw,hg',hd',ha,he⟩
    obtain ⟨u,v,m,l,z,hm,hp',hg₀,hd₀,_⟩ :=
      common_levels_optima (n:=2) (by decide) (by decide) hs (Or.inl (by decide))
    rw [hg'.unique hg₀] at ha
    rw [hd'.unique hd₀] at he
    rw [(frontier_start hx).unique hg₀] at hg
    rw [(frontier_end hx).unique hd₀] at hf
    rw [← plane_axes_first hp,← plane_axes_first hd,
      reserve_unique_masses (by decide) (by decide) hs hp' rfl hv hg,
      ← reserve_unique_masses (by decide) (by decide) hs hp' rfl hw ha,
      floor_unique_masses (by decide) (by decide) hs hm hw he,
      ← floor_unique_masses (by decide) (by decide) hs hm hb hf]
  intro h
  exact ⟨planeAxes (traceAllocation x),_,_,hv,frontier_start hx,frontier_end hx,hg,h.symm ▸ hf⟩

theorem frontier_coincidence (hx : 16/7 ≤ x) :
    commonDesign 2 ![x,9/7,1] ↔ x = 16/7 ∨ x = 4 := by
  rw [frontier_same_mass hx,traceAllocation,directionAllocation]
  have h1 : 0 < 7*x+2 := by linarith
  have h2 : 0 < 25*x-16 := by linarith
  constructor
  · intro h
    rcases max_choice (3/7:ℝ) (9/(7*x+2)) with he|he
    · rw [he,eq_div_iff h2.ne'] at h
      exact Or.inr (by linarith)
    rw [he,div_eq_div_iff h1.ne' h2.ne'] at h
    left
    have heq : (x-16/7)*(x-1)=0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by linarith))
  rintro (rfl|rfl) <;> norm_num [max_def]

theorem frontier_cost (hp : 0 < p) (hu : p < 1) :
    1 - planeTrace p / (36/49) = (7*p-3)^2/(9+7*p) := by
  have hh := sub_pos.mpr hu
  unfold planeTrace
  field_simp
  ring

theorem frontier_examples :
    IsGreatest (jointValues 2 ![3,9/7,1] (2/7)) (36/49) ∧
    IsGreatest (jointValues 2 ![3,9/7,1] (18/59)) (216/295) ∧
    IsGreatest (jointValues 2 ![5,9/7,1] (9/28)) (36/49) ∧
    IsGreatest (jointValues 2 ![5,9/7,1] (36/109)) (80/109) := by
  have h1 := frontier_constrained (x:=3) (d:=2/7) (by norm_num) (by norm_num)
  have h2 := frontier_constrained (x:=3) (d:=18/59) (by norm_num) (by norm_num)
  have h3 := frontier_constrained (x:=5) (d:=9/28) (by norm_num) (by norm_num)
  have h4 := frontier_constrained (x:=5) (d:=36/109) (by norm_num) (by norm_num)
  norm_num [constrainedAllocation,traceAllocation,max_def,min_def,planeTrace] at h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

end

/-! ## Joint probe design and the sharp corner count -/

/-- Mixing portions of the channel budgets. Row and column totals are
both fixed, but the coupling need not be symmetric. -/
def balancedMix {r : ℕ} (s a ell : Fin r → ℝ) (B : Fin r → Fin r → ℝ) :=
  (∀ i j, 0 ≤ B i j) ∧ (∀ i, ∑ j, B i j = s i) ∧ (∀ j, ∑ i, B i j = s j) ∧
  ∀ i, ∑ j, B i j * (a j / s j) = ell i

/-- The constraints on a single observed energy, dual mass, and leverage. -/
def admissibleRow (d t s a p b : ℝ) :=
  0 ≤ a ∧ 0 ≤ p ∧ 0 ≤ b ∧ a^2 ≤ b*p ∧ b ≤ t*(s-a) ∧ d*b ≤ a-a^2/s

def mixRow {r : ℕ} (s : Fin r → ℝ) (B : Fin r → Fin r → ℝ) (z : Fin r → ℝ) (i : Fin r) :=
  ∑ j, B i j * (z j / s j)

def pooled {r : ℕ} (ell z : Fin r → ℝ) :=
  ∀ i j, ell i < 1 → ell j < 1 → z i / ell i = z j / ell j

section

/-! Redistributing bounded leverages at fixed channel weights.

Write zᵢ = aᵢ / sᵢ, lᵢ = max (ℓᵢ − aᵢ) 0 and hᵢ = max (aᵢ − ℓᵢ) 0.
Both discrepancies have the same total L. At L = 0 the diagonal coupling works.
Otherwise, for each deficit i and surplus j, exchange a weight
mᵢⱼ = (lᵢ hⱼ / L) / (zⱼ − zᵢ). All other ordered transfers are zero.
Since zᵢ < 1/q < zⱼ, the denominator controls both lᵢ / sᵢ and hⱼ / sⱼ.
Thus rows and columns of m spend at most their respective weights.
An index cannot be both a deficit and a surplus. Symmetrize m and put the
unspent weight on the diagonal. Each change of rate contributes lᵢ hⱼ / L
at one end and its negative at the other. Summing gives the target ℓ. -/

section Redistribution

theorem balance_exchange {s t l h L u : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hL : 0 < L)
    (hgap : 0 < l → 0 < h → 0 < u ∧ l ≤ s*u ∧ h ≤ t*u) :
    0 ≤ (l*h/L)/u ∧ (l*h/L)/u ≤ s*h/L ∧ (l*h/L)/u ≤ t*l/L ∧
      (l*h/L)/u * u = l*h/L := by
  rcases hl.eq_or_lt with h0|hl'
  · rw [← h0]
    simp [div_nonneg (mul_nonneg hs.le hh) hL.le]
  rcases hh.eq_or_lt with h0|hh'
  · rw [← h0]
    simp [div_nonneg (mul_nonneg ht.le hl) hL.le]
  obtain ⟨hu,hlb,hhb⟩ := hgap hl' hh'
  refine ⟨by positivity,(div_le_iff₀ hu).mpr ?_,(div_le_iff₀ hu).mpr ?_,div_mul_cancel₀ _ hu.ne'⟩
  · calc
      l*h/L ≤ (s*u)*h/L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlb hh) hL.le
      _ = s*h/L*u := by ring
  · calc
      l*h/L ≤ l*(t*u)/L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhb hl) hL.le
      _ = t*l/L*u := by ring

theorem balance_redistribute {r : ℕ} {s a ell l h : Fin r → ℝ} {L : ℝ}
    (hs : ∀ i, 0 < s i) (hl : ∀ i, 0 ≤ l i) (hh : ∀ i, 0 ≤ h i)
    (hd : ∀ i, l i - h i = ell i - a i) (hz : ∀ i, l i = 0 ∨ h i = 0)
    (hsl : ∑ i, l i = L) (hsh : ∑ i, h i = L) (hL : 0 < L)
    (hgap : ∀ i j, 0 < l i → 0 < h j →
      0 < a j / s j - a i / s i ∧
      l i ≤ s i * (a j / s j - a i / s i) ∧
      h j ≤ s j * (a j / s j - a i / s i)) :
    ∃ B, balancedMix s a ell B := by
  let z i := a i / s i
  let m i j := (l i * h j / L) / (z j - z i)
  have hm (i j : Fin r) :
      0 ≤ m i j ∧ m i j ≤ s i * h j / L ∧ m i j ≤ s j * l i / L ∧
      m i j * (z j - z i) = l i * h j / L :=
    balance_exchange (hs i) (hs j) (hl i) (hh j) hL (hgap i j)
  let w i j := m i j + m j i
  have hw (i : Fin r) : ∑ j, w i j ≤ s i := by
    rcases hz i with hi|hi
    · calc
        ∑ j, w i j = ∑ j, m j i := by simp [w,m,hi]
        _ ≤ ∑ j, s i * l j / L := Finset.sum_le_sum fun j _ => (hm j i).2.2.1
        _ = s i := by rw [← Finset.sum_div,← Finset.mul_sum,hsl,mul_div_cancel_right₀ _ hL.ne']
    · calc
        ∑ j, w i j = ∑ j, m i j := by simp [w,m,hi]
        _ ≤ ∑ j, s i * h j / L := Finset.sum_le_sum fun j _ => (hm i j).2.1
        _ = s i := by rw [← Finset.sum_div,← Finset.mul_sum,hsh,mul_div_cancel_right₀ _ hL.ne']
  let B i j := w i j + if j = i then s i - ∑ k, w i k else 0
  have hsym (i j : Fin r) : B i j = B j i := by
    by_cases hij : i = j
    · subst j
      rfl
    simp [B,w,hij,Ne.symm hij,add_comm]
  have hrow (i : Fin r) : ∑ j, B i j = s i := by
    simp [B,Finset.sum_add_distrib]
  refine ⟨B,?_,hrow,?_,?_⟩
  · intro i j
    exact add_nonneg (add_nonneg (hm i j).1 (hm j i).1)
      (ite_nonneg (sub_nonneg.mpr (hw i)) le_rfl)
  · intro j
    exact (Finset.sum_congr rfl (fun i _ => hsym i j)).trans (hrow j)
  · intro i
    have heach (j : Fin r) :
        B i j * z j = B i j * z i + l i * h j / L - l j * h i / L := by
      by_cases hij : j = i
      · subst j
        ring
      simp only [B,w,ite_eq_right hij,add_zero]
      linear_combination (hm i j).2.2.2 - (hm j i).2.2.2
    change ∑ j, B i j * z j = ell i
    rw [Finset.sum_congr rfl (fun j _ => heach j),Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,hrow i,← Finset.sum_div,← Finset.mul_sum,hsh,
      ← Finset.sum_div,← Finset.sum_mul,hsl,mul_div_cancel_right₀ _ hL.ne',
      mul_div_cancel_left₀ _ hL.ne']
    have hz' : s i * z i = a i := by
      dsimp [z]
      field_simp [(hs i).ne']
    linarith only [hd i,hz']

theorem balance_exists {n r : ℕ} {s a ell : Fin r → ℝ} {q : ℝ}
    (hs : ∀ j, 1 ≤ s j) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (he : ∑ j, a j = (n:ℝ)) (hl : floorLevel n s ell q) :
    ∃ B, balancedMix s a ell B := by
  let l i := max (ell i - a i) 0
  let h i := max (a i - ell i) 0
  have hsp (i : Fin r) := zero_lt_one.trans_le (hs i)
  have hlp (i : Fin r) : 0 ≤ l i := le_max_right _ _
  have hhp (i : Fin r) : 0 ≤ h i := le_max_right _ _
  have hd (i : Fin r) : l i - h i = ell i - a i ∧ (l i = 0 ∨ h i = 0) := by
    rcases le_total (a i) (ell i) with ha'|ha'
    · simp [l,h,max_eq_left (sub_nonneg.mpr ha'),max_eq_right (sub_nonpos.mpr ha')]
    simp [l,h,max_eq_right (sub_nonpos.mpr ha'),max_eq_left (sub_nonneg.mpr ha')]
  have ht : ∑ i, l i = ∑ i, h i := by
    rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_congr rfl (fun i _ => (hd i).1),
      Finset.sum_sub_distrib,he,hl.2.1,sub_self]
  rcases (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hlp i)).eq_or_lt with h0|hL
  · have hid (i : Fin r) : a i = ell i := by
      have hl0 := Finset.single_le_sum (f:=l) (fun j _ => hlp j) (Finset.mem_univ i)
      have hh0 := Finset.single_le_sum (f:=h) (fun j _ => hhp j) (Finset.mem_univ i)
      linarith only [hl0,hh0,hlp i,hhp i,ht,h0,(hd i).1]
    refine ⟨fun i j => if j = i then s i else 0,?_,?_,?_,?_⟩
    · intro i j
      exact ite_nonneg (hsp i).le le_rfl
    · intro i
      simp
    · intro j
      simp
    · intro i
      simp [ite_mul]
      rw [← hid i]
      field_simp [(hsp i).ne']
  refine balance_redistribute hsp hlp hhp (fun i => (hd i).1) (fun i => (hd i).2)
    rfl ht.symm hL ?_
  intro i j hi hj
  have ha' : a i < ell i := by
    by_contra! hn
    simp [l,max_eq_right (sub_nonpos.mpr hn)] at hi
  have hb' : ell j < a j := by
    by_contra! hn
    simp [h,max_eq_right (sub_nonpos.mpr hn)] at hj
  have hui : ell i ≤ s i * (1/q) := by
    rw [hl.2.2 i,← mul_div_assoc,mul_one]
    exact min_le_right _ _
  have huj : ell j = s j * (1/q) := by
    rw [← mul_div_assoc,mul_one]
    rcases le_total (s j / q) 1 with hc|hc
    · exact (hl.2.2 j).trans (min_eq_right hc)
    rw [hl.2.2 j,min_eq_left hc] at hb'
    exact False.elim ((ha j).2.not_gt hb')
  have hz (k : Fin r) : s k * (a k / s k) = a k := by field_simp [(hsp k).ne']
  have hiq : a i / s i < 1 / q := by
    rw [← mul_lt_mul_iff_right₀ (hsp i),hz i]
    exact ha'.trans_le hui
  have hjq : 1 / q < a j / s j := by
    rw [← mul_lt_mul_iff_right₀ (hsp j),hz j,← huj]
    exact hb'
  refine ⟨sub_pos.mpr (hiq.trans hjq),?_,?_⟩
  · dsimp [l]
    rw [max_eq_left (sub_nonneg.mpr ha'.le),mul_sub,hz i]
    exact sub_le_sub (hui.trans (mul_le_mul_of_nonneg_left hjq.le (hsp i).le)) le_rfl
  · dsimp [h]
    rw [max_eq_left (sub_nonneg.mpr hb'.le),mul_sub,hz j,huj]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hiq.le (hsp j).le)

end Redistribution

end

section
/-! Preservation of the joint trace and directional constraints under mixing. -/

/-- Column balance preserves each total, even for a nonsymmetric coupling. -/
theorem mix_total {r : ℕ} {s a ell : Fin r → ℝ} {B : Fin r → Fin r → ℝ}
    (hs : ∀ j, 1 ≤ s j) (h : balancedMix s a ell B) (z : Fin r → ℝ) :
    ∑ i, mixRow s B z i = ∑ j, z j := by
  unfold mixRow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← Finset.sum_mul, h.2.2.1 j, ← mul_div_assoc, mul_comm]
  exact mul_div_cancel_right₀ _ (zero_lt_one.trans_le (hs j)).ne'

/-- Cauchy–Schwarz for nonnegative combinations of two-by-two moments.
The argument allows vanishing weights and singular moments. -/
theorem mix_moment_bound {r : ℕ} {w a b p : Fin r → ℝ}
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (hp : ∀ j, 0 ≤ p j) (hc : ∀ j, a j ^ 2 ≤ b j * p j) :
    (∑ j, w j * a j) ^ 2 ≤ (∑ j, w j * b j) * (∑ j, w j * p j) := by
  have hb' (j : Fin r) := mul_nonneg (hw j) (hb j)
  have hp' (j : Fin r) := mul_nonneg (hw j) (hp j)
  have hle : (∑ j, w j * a j) ≤
      ∑ j, Real.sqrt (w j * b j) * Real.sqrt (w j * p j) := by
    refine Finset.sum_le_sum fun j _ => le_of_sq_le_sq ?_
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, mul_pow, Real.sq_sqrt (hb' j), Real.sq_sqrt (hp' j)]
    exact (mul_le_mul_of_nonneg_left (hc j) (sq_nonneg (w j))).trans_eq (by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => Real.sqrt (w j * b j)) (fun j => Real.sqrt (w j * p j))
  simp only [fun j => Real.sq_sqrt (hb' j), fun j => Real.sq_sqrt (hp' j)] at hcs
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (ha j))
    hle 2).trans hcs

/-- The same mixture controls the inverse trace and the minimum squared gain.
For the latter, apply the moment bound to the pair of quantities
`s` and `a² / s` to account for the quadratic loss of leverage. -/
theorem mix_admissible {r : ℕ} {s a p b ell : Fin r → ℝ} {B : Fin r → Fin r → ℝ}
    {d t : ℝ} (hs : ∀ j, 1 ≤ s j) (h : balancedMix s a ell B)
    (hv : ∀ j, admissibleRow d t (s j) (a j) (p j) (b j)) (i : Fin r) :
    admissibleRow d t (s i) (ell i) (mixRow s B p i) (mixRow s B b i) := by
  let w (j : Fin r) := B i j / s j
  have hs' (j : Fin r) := zero_lt_one.trans_le (hs j)
  have hw (j : Fin r) : 0 ≤ w j := div_nonneg (h.1 i j) (hs' j).le
  have ha (j : Fin r) := (hv j).1
  have hp (j : Fin r) := (hv j).2.1
  have hb (j : Fin r) := (hv j).2.2.1
  have hmix (z : Fin r → ℝ) : mixRow s B z i = ∑ j, w j * z j := by
    unfold mixRow
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w
    rw [div_mul_eq_mul_div, mul_div_assoc]
  have hbudget : ∑ j, w j * s j = s i := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (h.2.1 i)
    exact fun j _ => div_mul_cancel₀ _ (hs' j).ne'
  have hlev : ∑ j, w j * a j = ell i := (hmix a).symm.trans (h.2.2.2 i)
  rw [hmix p, hmix b, ← hlev, ← hbudget]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (ha j),
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hp j),
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hb j),
    mix_moment_bound hw ha hb hp (fun j => (hv j).2.2.2.1), ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (hv j).2.2.2.2.1 (hw j)).trans_eq (by ring)
  · have hsum : 0 < ∑ j, w j * s j := hbudget.symm ▸ hs' i
    have hquad : (∑ j, w j * a j) ^ 2 / (∑ j, w j * s j) ≤
        ∑ j, w j * (a j ^ 2 / s j) := by
      rw [div_le_iff₀ hsum, mul_comm]
      refine mix_moment_bound hw ha (fun j => (hs' j).le)
        (fun j => div_nonneg (sq_nonneg _) (hs' j).le) ?_
      intro j
      rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (hs' j).ne']
    calc
      d * (∑ j, w j * b j) = ∑ j, w j * (d * b j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ ≤ ∑ j, w j * (a j - a j ^ 2 / s j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).2.2.2.2.2 (hw j)
      _ = (∑ j, w j * a j) - ∑ j, w j * (a j ^ 2 / s j) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ ≤ _ := sub_le_sub_left hquad _

end

section
/-! A fixed coupling for the rows below the leverage cap.

Keep each saturated row on the diagonal. On the other indices normalize
their capacities by their sum, and give every row this common distribution.
Symmetry gives the column totals. Because ℓⱼ / sⱼ = 1 / q throughout this
pool, mixing fixes ℓ and makes every other output proportional to ℓ there.
The total capacity is used as a divisor only on nonempty rows. -/

theorem pool_exists {n r : ℕ} {s ell : Fin r → ℝ} {q : ℝ}
    (hs : ∀ i, 1 ≤ s i) (hl : floorLevel n s ell q) :
    ∃ B, balancedMix s ell ell B ∧ ∀ z, pooled ell (mixRow s B z) := by
  have hsp (i) : 0 < s i := lt_of_lt_of_le zero_lt_one (hs i)
  have hfree (i) (hi : ell i < 1) : ell i = s i / q := by
    rw [hl.2.2 i] at hi ⊢
    exact min_eq_right ((min_lt_iff.mp hi).resolve_left (lt_irrefl _)).le
  let t (i : Fin r) := if ell i < 1 then s i else 0
  let T := ∑ i, t i
  have ht (i) : 0 ≤ t i := by
    dsimp [t]
    split
    · exact (hsp i).le
    · exact le_rfl
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => ht i)
  have hTp (i) (hi : ell i < 1) : 0 < T := by
    have hti : 0 < t i := by simpa [t, hi] using hsp i
    exact hti.trans_le (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i))
  let B (i j : Fin r) := t i * (t j / T) + if j = i then s i - t i else 0
  have hsym (i j) : B i j = B j i := by
    by_cases he : i = j
    · rw [he]
    simp only [B, ite_eq_right he, ite_eq_right (Ne.symm he), add_zero]
    ring
  have hactive (i) (hi : ell i < 1) (j) : B i j = s i * (t j / T) := by
    have hti : t i = s i := ite_eq_left hi
    simp [B, hti]
  have hfixed (i) (hi : ¬ell i < 1) (j) : B i j = if j = i then s i else 0 := by
    have hti : t i = 0 := ite_eq_right hi
    simp [B, hti]
  have hrow (i) : ∑ j, B i j = s i := by
    by_cases hi : ell i < 1
    · simp only [hactive i hi, ← Finset.mul_sum, ← Finset.sum_div]
      change s i * (T / T) = _
      rw [div_self (hTp i hi).ne', mul_one]
    · simp [hfixed i hi]
  refine ⟨B, ⟨?_, hrow, ?_, ?_⟩, ?_⟩
  · intro i j
    by_cases hi : ell i < 1
    · rw [hactive i hi]
      exact mul_nonneg (hsp i).le (div_nonneg (ht j) hT)
    · rw [hfixed i hi]
      split
      · exact (hsp i).le
      · exact le_rfl
  · intro j
    exact (Finset.sum_congr rfl (fun i _ => hsym i j)).trans (hrow j)
  · intro i
    by_cases hi : ell i < 1
    · calc
        ∑ j, B i j * (ell j / s j) = ∑ j, B i j * (1 / q) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : ell j < 1
          · rw [hfree j hj, div_right_comm, div_self (hsp j).ne']
          · rw [hactive i hi]
            simp [t, hj]
        _ = ell i := by rw [← Finset.sum_mul, hrow, hfree i hi, mul_one_div]
    · simp [hfixed i hi, ite_mul, mul_div_cancel₀ _ (hsp i).ne']
  · intro z
    let c := ∑ k, (t k / T) * (z k / s k)
    have ratio (i) (hi : ell i < 1) : mixRow s B z i / ell i = c * q := by
      have hi' : mixRow s B z i = s i * c := by
        simp only [mixRow, hactive i hi, mul_assoc, c, Finset.mul_sum]
      rw [hi', hfree i hi, div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ (hsp i).ne']
    exact fun i j hi hj => (ratio i hi).trans (ratio j hj).symm

end

section

/-! Realization of joint guarantees at arbitrary positive squared scales.

Choose a Parseval frame v with masses ℓ, and put wⱼ = √xⱼ vⱼ. The mass of
the block is ∑ ℓⱼ xⱼ. Differently scaled rows are orthogonal because the
scales agree on all rows of mass below one. Each vⱼ is an eigenvector of
the moment map with eigenvalue xⱼ. Consequently its scaled row has leverage
ℓⱼ and squared dual length ℓⱼ / xⱼ. Summing the latter gives the inverse
trace required by the single-loss criterion. For the direction guarantee,
xⱼ ≥ d sⱼ / (sⱼ − ℓⱼ) compares the squared samples term by term to those
of the floor frame. Each single loss preserves that comparison. The d = 0
case follows directly from the nonnegativity of sums of squares. -/

section ScaleDesign

variable {n r : ℕ} {v : Fin r → Fin n → ℝ} {H : Fin n → Fin n → ℝ}
variable {s ell x : Fin r → ℝ} {q g d : ℝ}

def scaleProbe (v : Fin r → Fin n → ℝ) (x : Fin r → ℝ) (j : Fin r) (i : Fin n) :=
  Real.sqrt (x j) * v j i

theorem scale_sample (v : Fin r → Fin n → ℝ) (x : Fin r → ℝ) (z : Fin n → ℝ) (j : Fin r) :
    momentSamples (scaleProbe v x) z j = Real.sqrt (x j) * momentSamples v z j := by
  change (∑ k, z k * scaleProbe v x j k) = _ * (∑ k, z k * v j k)
  simp_rw [scaleProbe,mul_left_comm (z _) (Real.sqrt _),← Finset.mul_sum]

theorem scale_mass (hx : ∀ j, 0 < x j) (hm : ∀ j, probeMass v j = ell j) (j : Fin r) :
    probeMass (scaleProbe v x) j = ell j * x j := by
  simp only [probeMass,scaleProbe,mul_pow,Real.sq_sqrt (hx j).le,← Finset.mul_sum]
  exact (congrArg ((x j) * ·) (hm j)).trans (mul_comm _ _)

theorem scale_spans (hx : ∀ j, 0 < x j)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) :
    Function.Injective (momentSamples (scaleProbe v x)) := by
  have hinj := moment_inverse_injective (frame_identity_inverse hv)
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  apply hinj
  rw [map_zero]
  funext j
  have hj : momentSamples (scaleProbe v x) z j = 0 := congrFun hz j
  rw [scale_sample] at hj
  exact (mul_eq_zero.mp hj).resolve_left (Real.sqrt_pos.mpr (hx j)).ne'

theorem scale_orthogonal (hℓ : ∀ j, ell j ≤ 1)
    (hp : ∀ i j, ell i < 1 → ell j < 1 → x i = x j)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    {j k : Fin r} (hne : x j ≠ x k) : momentSamples v (v j) k = 0 := by
  have hjk : j ≠ k := fun e => hne (congrArg x e)
  rcases (hℓ j).eq_or_lt with hj|hj
  · exact frame_unit_orthogonal hv ((hm j).trans hj) hjk
  have hk := (hℓ k).eq_or_lt.resolve_right (fun h => hne (hp j k hj h))
  change ∑ i, v j i * v k i = 0
  simpa only [mul_comm] using frame_unit_orthogonal hv ((hm k).trans hk) hjk.symm

theorem scale_action (hℓ : ∀ j, ell j ≤ 1) (hx : ∀ j, 0 < x j)
    (hp : ∀ i j, ell i < 1 → ell j < 1 → x i = x j)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    (j : Fin r) :
    momentMap (scaleProbe v x) (v j) = x j • v j := by
  have hr (k : Fin r) (i : Fin n) :
      momentSamples (scaleProbe v x) (v j) k * scaleProbe v x k i =
      x j * (momentSamples v (v j) k * v k i) := by
    rw [scale_sample]
    by_cases he : x j = x k
    · rw [scaleProbe,he]
      linear_combination (momentSamples v (v j) k * v k i) * Real.sq_sqrt (hx k).le
    · simp [scale_orthogonal hℓ hp hv hm he]
  funext i
  rw [moment_action]
  simp_rw [hr,← Finset.mul_sum,← moment_action]
  change _ * ∑ k, v j k * momentEntry v k i = _ * v j i
  simp [hv,testEye,mul_ite]

theorem scale_dual (hℓ : ∀ j, ell j ≤ 1) (hx : ∀ j, 0 < x j)
    (hp : ∀ i j, ell i < 1 → ell j < 1 → x i = x j)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    (hH : momentInverse (scaleProbe v x) H) (j : Fin r) :
    dualProbe (scaleProbe v x) H j = (1 / x j) • scaleProbe v x j := by
  apply moment_map_injective (moment_inverse_injective hH)
  rw [attenuation_dual hH,map_smul]
  have he : scaleProbe v x j = Real.sqrt (x j) • v j := rfl
  rw [he,map_smul,scale_action hℓ hx hp hv hm]
  ext i
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [(hx j).ne']

theorem scale_statistics (hℓ : ∀ j, ell j ≤ 1) (hx : ∀ j, 0 < x j)
    (hp : ∀ i j, ell i < 1 → ell j < 1 → x i = x j)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j)
    (hH : momentInverse (scaleProbe v x) H) (j : Fin r) :
    leverage (scaleProbe v x) H j = ell j ∧
    dualMass (scaleProbe v x) H j = ell j / x j := by
  have he := scale_dual hℓ hx hp hv hm hH j
  have hh := scale_mass hx hm j
  constructor
  · unfold leverage
    rw [he,map_smul,Pi.smul_apply,smul_eq_mul]
    have hj : momentSamples (scaleProbe v x) (scaleProbe v x j) j =
        probeMass (scaleProbe v x) j := by simp [momentSamples,probeMass,sq]
    rw [hj,hh]
    field_simp [(hx j).ne']
  · unfold dualMass
    simp_rw [he,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    unfold probeMass at hh
    rw [hh]
    field_simp [(hx j).ne']

theorem scale_monotone {w u : Fin r → Fin n → ℝ} {z : Fin n → ℝ}
    (h : ∀ i, (momentSamples u z i)^2 ≤ (momentSamples w z i)^2) (j : Fin r) (t : ℝ) :
    samplePower (attenuate u j t) z ≤ samplePower (attenuate w j t) z := by
  have he (p : Fin r → Fin n → ℝ) : momentSamples (attenuate p j t) z j =
      Real.sqrt (1 - 1/t) * momentSamples p z j := by
    change (∑ k, z k * attenuate p j t j k) = _ * (∑ k, z k * p j k)
    simp_rw [attenuate,ite_true,mul_left_comm (z _) (Real.sqrt _),← Finset.mul_sum]
  unfold samplePower vectorMass
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = j
  · subst k
    rw [he,he,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (h j) (sq_nonneg _)
  · simpa only [momentSamples,LinearMap.coe_mk,AddHom.coe_mk,attenuate,ite_eq_right hk] using h k

theorem scale_safe (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hd : 0 ≤ d) (hx : ∀ j, 0 < x j)
    (hf : ∀ j, d * s j / (s j - ell j) ≤ x j)
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j) :
    directionSafe (scaleProbe v x) s d := by
  intro j z
  rcases hd.eq_or_lt with h0|hpos
  · rw [← h0,zero_mul]
    unfold samplePower vectorMass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (floor_frame_safe hs hl hv hm hpos j z).trans (scale_monotone ?_ j (s j))
  intro k
  rw [floor_frame_sample hs hl hpos,scale_sample,mul_pow,Real.sq_sqrt (hx k).le]
  exact mul_le_mul_of_nonneg_right (hf k) (sq_nonneg _)

theorem scale_protects (hn : 0 < n) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hg : 0 < g) (hx : ∀ j, 0 < x j)
    (hp : ∀ i j, ell i < 1 → ell j < 1 → x i = x j)
    (hc : ∀ j, ell j / x j ≤ ((n:ℝ)^2/g - ∑ i, ell i / x i) * (s j - ell j))
    (hv : ∀ i k, momentEntry v i k = testEye n i k) (hm : ∀ j, probeMass v j = ell j) :
    protects (scaleProbe v x) s g := by
  obtain ⟨H,hH⟩ := moment_exists_inverse (scale_spans hx hv)
  have he := scale_statistics (fun j => (floor_basic hs hl j).1.2) hx hp hv hm hH
  have ht : momentTrace H = ∑ i, ell i / x i :=
    (attenuation_sum_dual hH).symm.trans (Finset.sum_congr rfl fun i _ => (he i).2)
  apply (attenuation_criterion hn hH hs hg).mpr
  intro j
  rw [ht,(he j).1,(he j).2]
  exact hc j

theorem scale_sufficient (hn : 0 < n) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hg : 0 < g) (hd : 0 ≤ d) (hx : ∀ j, 0 < x j)
    (hp : ∀ i j, ell i < 1 → ell j < 1 → x i = x j) (hm : ∑ j, ell j * x j = 1)
    (hf : ∀ j, d * s j / (s j - ell j) ≤ x j)
    (hc : ∀ j, ell j / x j ≤ ((n:ℝ)^2/g - ∑ i, ell i / x i) * (s j - ell j)) :
    ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧ protects w s g ∧ directionSafe w s d := by
  obtain ⟨v,hv,hvℓ⟩ := frame_realization ell
    (fun j => ⟨(floor_basic hs hl j).1.1.le,(floor_basic hs hl j).1.2⟩) hl.2.1
  refine ⟨scaleProbe v x,?_,scale_protects hn hs hl hg hx hp hc hv hvℓ,
    scale_safe hs hl hd hx hf hv hvℓ⟩
  change ∑ j, probeMass (scaleProbe v x) j = 1
  exact (Finset.sum_congr rfl fun j _ => scale_mass hx hvℓ j).trans hm

end ScaleDesign

end

section
variable {n r : ℕ} {s ell x : Fin r → ℝ} {q g d : ℝ}

/-- A single allocation over the clipped Parseval lengths. -/
def jointProfile (n : ℕ) (s ell x : Fin r → ℝ) (g d : ℝ) :=
  (∀ i, 0 < x i) ∧
  (∀ i j, ell i < 1 → ell j < 1 → x i = x j) ∧
  (∑ i, ell i * x i) = 1 ∧
  (∀ i, ell i / x i ≤ ((n:ℝ)^2/g - ∑ j, ell j / x j) * (s i - ell i)) ∧
  (∀ i, d * s i / (s i - ell i) ≤ x i)

theorem joint_row {w : Fin r → Fin n → ℝ} {H : Fin n → Fin n → ℝ}
    (hn : 0 < n) (hs : ∀ j, 1 ≤ s j) (hg : 0 < g)
    (hH : momentInverse w H) (hp : protects w s g) (hw : directionSafe w s d)
    (j : Fin r) :
    admissibleRow d ((n:ℝ)^2/g - momentTrace H) (s j) (leverage w H j)
      (probeMass w j) (dualMass w H j) := by
  have hv := hw j (dualProbe w H j)
  rw [sample_loss _ _ _ (hs j)] at hv
  have he : samplePower w (dualProbe w H j) = leverage w H j := attenuation_leverage_eq hH j
  rw [he] at hv
  refine ⟨?_, Finset.sum_nonneg fun _ _ => sq_nonneg _,
    Finset.sum_nonneg fun _ _ => sq_nonneg _,floor_cauchy w H j,
    (attenuation_criterion hn hH hs hg).mp hp j,hv⟩
  rw [← he]
  unfold samplePower vectorMass
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem joint_rescale {z a p b t : ℝ} (hd : 0 ≤ d) (ha : 0 < a)
    (hz : a < z) (h : admissibleRow d t z a p b) :
    0 < p/a ∧ a / (p/a) ≤ b ∧ d*z/(z-a) ≤ p/a := by
  obtain ⟨_,hp,hb,hc,_,he⟩ := h
  have hp' := pos_of_mul_pos_right ((sq_pos_of_pos ha).trans_le hc) hb
  have hx := div_pos hp' ha
  have h₁ : a / (p/a) ≤ b := by
    rw [div_le_iff₀ hx,← mul_div_assoc,le_div_iff₀ ha,← sq]
    exact hc
  refine ⟨hx,h₁,?_⟩
  have hz' := ha.trans hz
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hd).trans he
  rw [← mul_div_assoc,div_le_iff₀ hx] at h₂
  rw [div_le_iff₀ (sub_pos.mpr hz)]
  apply le_of_mul_le_mul_left _ ha
  calc
    a * (d*z) = d*a*z := by ring
    _ ≤ (a - a^2/z) * (p/a) * z := mul_le_mul_of_nonneg_right h₂ hz'.le
    _ = a * (p/a * (z-a)) := by field_simp

theorem joint_necessary (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hg : 0 < g) (hd : 0 ≤ d)
    (h : g ∈ jointValues n s d) : ∃ x, jointProfile n s ell x g d := by
  obtain ⟨w, hw, hp, he⟩ := h
  obtain ⟨H,hH⟩ := moment_exists_inverse (attenuation_injective hr hg hp)
  have hv := joint_row hn hs hg hH hp he
  obtain ⟨B,hB⟩ := balance_exists hs
    (fun j => ⟨(hv j).1,attenuation_leverage hH j⟩) (attenuation_sum_leverage hH) hl
  obtain ⟨C,hC,hpool⟩ := pool_exists hs hl
  let p := mixRow s C (mixRow s B (probeMass w))
  let b := mixRow s C (mixRow s B (dualMass w H))
  have hm : ∑ j, p j = 1 := by
    unfold p
    rw [mix_total hs hC,mix_total hs hB]
    exact hw
  have ht : ∑ j, b j = momentTrace H := by
    unfold b
    rw [mix_total hs hC,mix_total hs hB,attenuation_sum_dual hH]
  have hc : ∀ j, admissibleRow d ((n:ℝ)^2/g-momentTrace H) (s j) (ell j) (p j) (b j) :=
    mix_admissible hs hC (mix_admissible hs hB hv)
  have hi (j : Fin r) := joint_rescale hd (floor_basic hs hl j).1.1
    (floor_basic hs hl j).2.1 (hc j)
  refine ⟨fun j => p j / ell j, fun j => (hi j).1,
    hpool (mixRow s B (probeMass w)),?_,?_,fun j => (hi j).2.2⟩
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hm
    exact mul_div_cancel₀ _ (floor_basic hs hl i).1.1.ne'
  · intro j
    have hu := (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hi i).2.1).trans_eq ht
    exact (hi j).2.1.trans ((hc j).2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hu _) (sub_nonneg.mpr (floor_basic hs hl j).2.1.le)))

theorem joint_profile_iff (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hg : 0 < g) (hd : 0 ≤ d) :
    g ∈ jointValues n s d ↔ ∃ x, jointProfile n s ell x g d := by
  refine ⟨joint_necessary hn hr hs hl hg hd,?_⟩
  rintro ⟨x,hx,hp,hm,hc,hf⟩
  exact scale_sufficient hn hs hl hg hd hx hp hm hf hc

end

section
/-! A supporting multiplier and an explicit remainder for the scalar minimization. -/

def scalarBudget {r : ℕ} (ell h x : Fin r → ℝ) (d t : ℝ) :=
  (∀ i, 0 < x i) ∧ (∑ i, ell i * x i) = 1 ∧
  (∀ i, d * (1 + h i) ≤ x i) ∧ (∀ i, h i / x i ≤ t)

def scalarPrice {r : ℕ} (ell x : Fin r → ℝ) (t : ℝ) :=
  (∑ i, ell i / x i) + t

def scalarCertificate {r : ℕ} (ell h x g : Fin r → ℝ) (d t μ : ℝ) :=
  (∀ i, 0 ≤ g i) ∧ (∑ i, ell i * g i) = 1 ∧
  (∀ i, g i = 0 ∨ h i / x i = t) ∧
  ∀ i, (1 + g i * h i) / x i ^ 2 ≤ μ ∧
    (x i = d * (1 + h i) ∨ (1 + g i * h i) / x i ^ 2 = μ)

def scalarRemainder {r : ℕ} (ell h x g z : Fin r → ℝ) :=
  ∑ i, ell i * ((1 + g i * h i) * (z i - x i) ^ 2 / (z i * x i ^ 2))

/-- Supporting line of the reciprocal, with the remainder retained. -/
theorem scalar_support_row {x z c μ f : ℝ} (hx : 0 < x) (hz : 0 < z) (hf : f ≤ z)
    (hm : c / x ^ 2 ≤ μ ∧ (x = f ∨ c / x ^ 2 = μ)) :
    c / x + c * (z - x) ^ 2 / (z * x ^ 2) ≤ c / z + μ * (z - x) := by
  have hlin : c / x ^ 2 * (z - x) ≤ μ * (z - x) := by
    rcases hm.2 with he|he
    · exact mul_le_mul_of_nonneg_right hm.1 (sub_nonneg.mpr (he.trans_le hf))
    · rw [he]
  calc
    _ = c / z + c / x ^ 2 * (z - x) := by field_simp; ring
    _ ≤ _ := add_le_add le_rfl hlin

section ScalarSupport

variable {r : ℕ} {ell h x g z : Fin r → ℝ} {d t μ v : ℝ}

/-- Replacing the maximum by a supported average is exact at the candidate. -/
theorem scalar_certificate_bound (he : ∀ i, 0 < ell i)
    (hx : scalarBudget ell h x d t) (hz : scalarBudget ell h z d v)
    (hc : scalarCertificate ell h x g d t μ) :
    scalarPrice ell x t + scalarRemainder ell h x g z ≤ scalarPrice ell z v := by
  have hrow (i : Fin r) :
      ell i / x i + ell i * g i * t +
          ell i * ((1 + g i * h i) * (z i - x i) ^ 2 / (z i * x i ^ 2)) ≤
      ell i / z i + ell i * g i * v + μ * (ell i * z i - ell i * x i) := by
    calc
      _ = ell i * ((1 + g i * h i) / x i +
          (1 + g i * h i) * (z i - x i) ^ 2 / (z i * x i ^ 2)) := by
        rcases hc.2.2.1 i with h0|h0
        · rw [h0]
          ring
        · rw [← h0]
          ring
      _ ≤ ell i * ((1 + g i * h i) / z i + μ * (z i - x i)) :=
        mul_le_mul_of_nonneg_left
          (scalar_support_row (hx.1 i) (hz.1 i) (hz.2.2.1 i) (hc.2.2.2 i)) (he i).le
      _ = ell i / z i + ell i * g i * (h i / z i) +
          μ * (ell i * z i - ell i * x i) := by ring
      _ ≤ _ := add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hz.2.2.2 i) (mul_nonneg (he i).le (hc.1 i)))) le_rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hx.2.1, hz.2.1, hc.2.1, one_mul, sub_self, mul_zero, add_zero] at hsum
  exact hsum

/-- Every feasible competitor pays at least the weighted quadratic remainder. -/
theorem scalar_certificate_gap (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 ≤ h i)
    (hx : scalarBudget ell h x d t) (hz : scalarBudget ell h z d v)
    (hc : scalarCertificate ell h x g d t μ) :
    0 ≤ scalarRemainder ell h x g z ∧
    scalarPrice ell x t + scalarRemainder ell h x g z ≤ scalarPrice ell z v := by
  refine ⟨Finset.sum_nonneg fun i _ => ?_, scalar_certificate_bound he hx hz hc⟩
  exact mul_nonneg (he i).le (div_nonneg (mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg (hc.1 i) (hh i))) (sq_nonneg _))
    (mul_nonneg (hz.1 i).le (sq_nonneg _)))

theorem scalar_certificate_minimal (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 ≤ h i)
    (hx : scalarBudget ell h x d t) (hz : scalarBudget ell h z d v)
    (hc : scalarCertificate ell h x g d t μ) :
    scalarPrice ell x t ≤ scalarPrice ell z v := by
  obtain ⟨h0,h1⟩ := scalar_certificate_gap he hh hx hz hc
  exact (le_add_of_nonneg_right h0).trans h1

/-- The energies and the epigraph variable are unique, even at ties. -/
theorem scalar_certificate_unique (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 ≤ h i)
    (hx : scalarBudget ell h x d t) (hz : scalarBudget ell h z d v)
    (hc : scalarCertificate ell h x g d t μ)
    (hle : scalarPrice ell z v ≤ scalarPrice ell x t) : z = x ∧ v = t := by
  obtain ⟨h0,h1⟩ := scalar_certificate_gap he hh hx hz hc
  have hzero : scalarRemainder ell h x g z = 0 := by linarith only [h0,h1,hle]
  have hcz (i : Fin r) : 0 < 1 + g i * h i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hc.1 i) (hh i))
  have heq : z = x := by
    funext i
    unfold scalarRemainder at hzero
    have hn (j : Fin r) :
        0 ≤ ell j * ((1 + g j * h j) * (z j - x j) ^ 2 / (z j * x j ^ 2)) :=
      mul_nonneg (he j).le (div_nonneg (mul_nonneg (hcz j).le (sq_nonneg _))
        (mul_nonneg (hz.1 j).le (sq_nonneg _)))
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hzero i
      (Finset.mem_univ _)
    by_contra hne
    exact (mul_pos (he i) (div_pos (mul_pos (hcz i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (mul_pos (hz.1 i) (pow_pos (hx.1 i) 2)))).ne' hi
  have hp := hle.antisymm (scalar_certificate_minimal he hh hx hz hc)
  rw [heq] at hp
  exact ⟨heq, add_left_cancel hp⟩

end ScalarSupport

/-- The largest multiplier allowed by the slope at a row with active surcharge. -/
def scalarCapacity (h y u : ℝ) :=
  max 0 (((y * h) ^ 2 / u ^ 2 - 1) / h)

def scalarStrictCap (h d y u : ℝ) :=
  if d * (1 + h) < y * h then scalarCapacity h y u else 0

def scalarWeakCap (h d y u : ℝ) :=
  if d * (1 + h) ≤ y * h then scalarCapacity h y u else 0

/-- Interpolate at the tied rows, including the case of coincident totals. -/
theorem scalar_fill {r : ℕ} {ell l m : Fin r → ℝ} (hlm : ∀ i, l i ≤ m i)
    (hl : ∑ i, ell i * l i ≤ 1) (hr : 1 ≤ ∑ i, ell i * m i) :
    ∃ g : Fin r → ℝ, (∀ i, l i ≤ g i ∧ g i ≤ m i) ∧ ∑ i, ell i * g i = 1 := by
  rcases hl.eq_or_lt with he|hlt
  · exact ⟨l, fun i => ⟨le_rfl, hlm i⟩, he⟩
  let L := ∑ i, ell i * l i
  let U := ∑ i, ell i * m i
  let c := (1 - L) / (U - L)
  have hup : 0 < U - L := sub_pos.mpr (hlt.trans_le hr)
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hl) hup.le
  have hc1 : c ≤ 1 := (div_le_one hup).mpr (sub_le_sub hr le_rfl)
  refine ⟨fun i => l i + c * (m i - l i), fun i => ?_, ?_⟩
  · have hd := sub_nonneg.mpr (hlm i)
    refine ⟨le_add_of_nonneg_right (mul_nonneg hc0 hd), ?_⟩
    have h := mul_le_mul_of_nonneg_right hc1 hd
    linarith only [h]
  calc
    _ = ∑ i, (ell i * l i + c * (ell i * m i - ell i * l i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = L + c * (U - L) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 1 := by
      rw [show c * (U - L) = 1 - L from div_mul_cancel₀ _ hup.ne']
      ring

theorem scalar_cap_order (h d y u : ℝ) :
    0 ≤ scalarStrictCap h d y u ∧
    scalarStrictCap h d y u ≤ scalarWeakCap h d y u ∧
    scalarWeakCap h d y u ≤ scalarCapacity h y u := by
  have hc : 0 ≤ scalarCapacity h y u := le_max_left _ _
  unfold scalarStrictCap scalarWeakCap
  split
  · next hl => simp [hl.le, hc]
  · split <;> simp [hc]

theorem scalar_clip_row {h d y u x g : ℝ} (hh : 0 < h) (hu : 0 < u) (hy : 0 < y)
    (hx : x = max u (max (y * h) (d * (1 + h))))
    (hg : scalarStrictCap h d y u ≤ g ∧ g ≤ scalarWeakCap h d y u) :
    0 ≤ g ∧ (g = 0 ∨ h / x = 1 / y) ∧
    (1 + g * h) / x ^ 2 ≤ 1 / u ^ 2 ∧
    (x = d * (1 + h) ∨ (1 + g * h) / x ^ 2 = 1 / u ^ 2) := by
  obtain ⟨hm, _, hw⟩ := scalar_cap_order h d y u
  have h0 : 0 ≤ g := hm.trans hg.1
  have hux : u ≤ x := (le_max_left _ _).trans_eq hx.symm
  have hyx : y * h ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans_eq hx.symm
  have hpos := hu.trans_le hux
  have hu2 := pow_pos hu 2
  have hx2 := pow_pos hpos 2
  have hc : g ≤ (x ^ 2 / u ^ 2 - 1) / h := by
    apply (hg.2.trans hw).trans
    exact max_le (div_nonneg (sub_nonneg.mpr
      ((one_le_div hu2).mpr (pow_le_pow_left₀ hu.le hux 2))) hh.le)
      (div_le_div_of_nonneg_right (sub_le_sub
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_pos hy hh).le hyx 2) hu2.le)
        le_rfl) hh.le)
  refine ⟨h0, ?_, ?_, ?_⟩
  · rcases h0.eq_or_lt with he|hlt
    · exact Or.inl he.symm
    right
    have hf : d * (1 + h) ≤ y * h := by
      by_contra hn
      have hw0 : scalarWeakCap h d y u = 0 := by simp [scalarWeakCap, hn]
      exact hlt.not_ge (hg.2.trans_eq hw0)
    have hu' : u ≤ y * h := by
      by_contra! hlt'
      have hx' : x = u := by rw [hx, max_eq_left hf, max_eq_left hlt'.le]
      rw [hx', div_self hu2.ne', sub_self, zero_div] at hc
      exact hlt.not_ge hc
    rw [hx, max_eq_left hf, max_eq_right hu']
    field_simp
  · rw [div_le_div_iff₀ hx2 hu2, one_mul]
    apply (le_div_iff₀ hu2).mp
    linarith only [(le_div_iff₀ hh).mp hc]
  · rcases (show d * (1 + h) ≤ x from
        ((le_max_right _ _).trans (le_max_right _ _)).trans_eq hx.symm).eq_or_lt with he|hlt
    · exact Or.inl he.symm
    right
    have hx' : x = max u (y * h) := by
      rw [← max_assoc] at hx
      rcases max_choice (max u (y * h)) (d * (1 + h)) with he|he
      · exact hx.trans he
      · exact (hlt.ne' (hx.trans he)).elim
    have hge : (x ^ 2 / u ^ 2 - 1) / h ≤ g := by
      rcases le_or_gt (y * h) u with hyu|hyu
      · rw [hx', max_eq_left hyu, div_self hu2.ne', sub_self, zero_div]
        exact h0
      · have hxy : x = y * h := hx'.trans (max_eq_right hyu.le)
        have hf := hlt.trans_eq hxy
        rw [hxy]
        apply le_trans (le_max_right 0 _)
        simpa [scalarStrictCap, scalarCapacity, hf] using hg.1
    rw [hc.antisymm hge]
    field_simp
    ring

/-- A budget identity and two capacity tests suffice for an optimal allocation.
Ties between a floor and a surcharge can carry a fraction of the available multiplier. -/
theorem scalar_certificate_clip {r : ℕ} {ell h x : Fin r → ℝ} {d y u : ℝ}
    (hh : ∀ i, 0 < h i) (hu : 0 < u) (hy : 0 < y)
    (hx : ∀ i, x i = max u (max (y * h i) (d * (1 + h i))))
    (hb : ∑ i, ell i * x i = 1)
    (hl : ∑ i, ell i * scalarStrictCap (h i) d y u ≤ 1)
    (hr : 1 ≤ ∑ i, ell i * scalarWeakCap (h i) d y u) :
    scalarBudget ell h x d (1 / y) ∧
    ∃ g, scalarCertificate ell h x g d (1 / y) (1 / u ^ 2) := by
  have hp (i : Fin r) : 0 < x i := hu.trans_le ((le_max_left _ _).trans_eq (hx i).symm)
  obtain ⟨g,hg,ht⟩ := scalar_fill (fun i => (scalar_cap_order (h i) d y u).2.1) hl hr
  have hrow (i : Fin r) := scalar_clip_row (hh i) hu hy (hx i) (hg i)
  refine ⟨⟨hp,hb,fun i => ?_,fun i => ?_⟩,g, fun i => (hrow i).1, ht,
    fun i => (hrow i).2.1, fun i => (hrow i).2.2⟩
  · rw [hx i]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [div_le_div_iff₀ (hp i) hy, one_mul, mul_comm, hx i]
    exact (le_max_left _ _).trans (le_max_right _ _)

end

section
variable {n r : ℕ} {s ell x h z : Fin r → ℝ} {q g d t u : ℝ}

def jointWeight (s ell : Fin r → ℝ) (i : Fin r) := ell i / (s i - ell i)

def jointClip (h : Fin r → ℝ) (d t u : ℝ) (i : Fin r) :=
  max u (max (h i / t) (d * (1 + h i)))

theorem joint_weight_pos (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q) (i : Fin r) :
    0 < jointWeight s ell i :=
  div_pos (floor_basic hs hl i).1.1 (sub_pos.mpr (floor_basic hs hl i).2.1)

theorem joint_weight_pool (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    {i : Fin r} (hi : ell i < 1) : jointWeight s ell i = 1/(q-1) := by
  have hb := floor_basic hs hl i
  have hu := sub_pos.mpr hb.2.1
  rw [jointWeight,div_eq_div_iff hu.ne' (sub_pos.mpr hl.1).ne']
  rw [hb.2.2.1.resolve_left hi.ne]
  ring

theorem joint_weight_floor (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (d : ℝ) (i : Fin r) : d * (1 + jointWeight s ell i) = d*s i/(s i-ell i) := by
  have hu := sub_pos.mpr (floor_basic hs hl i).2.1
  unfold jointWeight
  field_simp
  ring

theorem joint_weight_price (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (x : Fin r → ℝ) (t : ℝ) (i : Fin r) :
    jointWeight s ell i / x i ≤ t ↔ ell i / x i ≤ t * (s i - ell i) := by
  rw [jointWeight,div_right_comm,div_le_iff₀ (sub_pos.mpr (floor_basic hs hl i).2.1)]

theorem joint_to_scalar (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (h : jointProfile n s ell x g d) :
    ∃ t, scalarBudget ell (jointWeight s ell) x d t ∧ scalarPrice ell x t = (n:ℝ)^2/g := by
  refine ⟨(n:ℝ)^2/g - ∑ j, ell j / x j, ⟨h.1,h.2.2.1,fun i => ?_,fun i => ?_⟩,?_⟩
  · rw [joint_weight_floor hs hl]
    exact h.2.2.2.2 i
  · exact (joint_weight_price hs hl _ _ i).mpr (h.2.2.2.1 i)
  · unfold scalarPrice
    ring

theorem joint_price_pos (hr : 0 < r) (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : scalarBudget ell h x d t) : 0 < t ∧ 0 < scalarPrice ell x t := by
  let i : Fin r := ⟨0,hr⟩
  have ht := (div_pos (hh i) (hb.1 i)).trans_le (hb.2.2.2 i)
  exact ⟨ht,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ => (div_pos (he j) (hb.1 j)).le) ht⟩

theorem joint_clip_row {x z m u : ℝ} (hu : 0 < u) (hz : 0 < z) (hm : m ≤ z)
    (hx : x = max u m) : (1/x - 1/z) * u^2 ≤ z-x := by
  have hp : 0 < x := hx.symm ▸ lt_max_of_lt_left hu
  have ht : (1/x - 1/z) * x^2 ≤ z-x := by
    field_simp
    nlinarith only [sq_nonneg (z-x)]
  rcases le_total m u with h|h
  · rw [max_eq_left h] at hx
    rwa [← hx]
  · rw [max_eq_right h] at hx
    have hn := sub_nonneg.mpr (one_div_le_one_div_of_le hp (hx.trans_le hm))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (h.trans_eq hx.symm) 2) hn).trans ht

theorem joint_clip_cost (he : ∀ i, 0 < ell i) (hu : 0 < u)
    (hz : ∀ i, 0 < z i) (hm : ∀ i, h i ≤ z i)
    (hb : (∑ i, ell i * max u (h i)) = ∑ i, ell i * z i) :
    (∑ i, ell i / max u (h i)) ≤ ∑ i, ell i / z i := by
  have ha (i : Fin r) :
      (ell i / max u (h i) - ell i / z i) * u^2 ≤ ell i * z i - ell i * max u (h i) := by
    simpa only [mul_sub,← mul_assoc,mul_one_div] using
      mul_le_mul_of_nonneg_left (joint_clip_row hu (hz i) (hm i) rfl) (he i).le
  have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hb,sub_self] at hv
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hv (pow_pos hu 2))

theorem joint_clip_exists (hr : 0 < r) (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hz : scalarBudget ell h z d t) :
    ∃ u, 0 < u ∧ scalarBudget ell h (jointClip h d t u) d t ∧
      scalarPrice ell (jointClip h d t u) t ≤ scalarPrice ell z t := by
  have ht := (joint_price_pos hr he hh hz).1
  let m (i : Fin r) := max (h i/t) (d*(1+h i))
  have hpos (i : Fin r) : 0 < m i := lt_max_of_lt_left (div_pos (hh i) ht)
  have hle (i : Fin r) : m i ≤ z i := by
    exact max_le ((div_le_iff₀ ht).mpr
      ((div_le_iff₀ (hz.1 i)).mp (hz.2.2.2 i) |>.trans_eq (mul_comm _ _))) (hz.2.2.1 i)
  have hn : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image _ m hn
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image _ z hn
  let F (v : ℝ) := ∑ i, ell i * max v (m i)
  have hf : Continuous F := by unfold F; fun_prop
  have hlo : F (m a) ≤ 1 := by
    rw [← hz.2.1]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (max_le ((ha i hi).trans (hle i)) (hle i)) (he i).le
  have hhi : 1 ≤ F (z b) := by
    rw [← hz.2.1]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (le_max_of_le_left (hb i hi)) (he i).le
  obtain ⟨u,hu,hu1⟩ := intermediate_value_Icc ((hle a).trans (hb a (Finset.mem_univ _)))
    hf.continuousOn (show (1:ℝ) ∈ Set.Icc (F (m a)) (F (z b)) from ⟨hlo,hhi⟩)
  have hup := (hpos a).trans_le hu.1
  have hv (i : Fin r) : 0 < jointClip h d t u i := lt_max_of_lt_left hup
  refine ⟨u,hup,⟨hv,hu1,fun i => le_max_of_le_right (le_max_right _ _),?_⟩,
    add_le_add_left (joint_clip_cost he hup hz.1 hle (hu1.trans hz.2.1.symm)) _⟩
  intro i
  have hmi : h i / t ≤ jointClip h d t u i := le_max_of_le_right (le_max_left _ _)
  rw [div_le_iff₀ (hv i),mul_comm]
  exact (div_le_iff₀ ht).mp hmi

theorem joint_from_clip (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hb : scalarBudget ell (jointWeight s ell) (jointClip (jointWeight s ell) d t u) d t)
    (hp : scalarPrice ell (jointClip (jointWeight s ell) d t u) t ≤ (n:ℝ)^2/g) :
    jointProfile n s ell (jointClip (jointWeight s ell) d t u) g d := by
  refine ⟨hb.1,?_,hb.2.1,?_,?_⟩
  · intro i j hi hj
    unfold jointClip
    rw [joint_weight_pool hs hl hi,joint_weight_pool hs hl hj]
  · intro i
    apply (joint_weight_price hs hl _ _ i).mp
    exact (hb.2.2.2 i).trans (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le hp))
  · intro i
    rw [← joint_weight_floor hs hl]
    exact hb.2.2.1 i

theorem joint_scalar_iff (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hg : 0 < g) (hd : 0 ≤ d) :
    g ∈ jointValues n s d ↔ ∃ x t, scalarBudget ell (jointWeight s ell) x d t ∧
      scalarPrice ell x t ≤ (n:ℝ)^2/g := by
  rw [joint_profile_iff hn hr hs hl hg hd]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨t,hb,ht⟩ := joint_to_scalar hs hl hw
    exact ⟨w,t,hb,ht.le⟩
  · rintro ⟨z,t,hz,hp⟩
    obtain ⟨u,_,hb,hu⟩ := joint_clip_exists hr
      (fun i => (floor_basic hs hl i).1.1) (joint_weight_pos hs hl) hz
    exact ⟨_,joint_from_clip hs hl hb (hu.trans hp)⟩

theorem joint_one_parameter (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hg : 0 < g) (hd : 0 ≤ d) :
    g ∈ jointValues n s d ↔ ∃ t u, 0 < t ∧ 0 < u ∧
      (∑ i, ell i * jointClip (jointWeight s ell) d t u i) = 1 ∧
      scalarPrice ell (jointClip (jointWeight s ell) d t u) t ≤ (n:ℝ)^2/g := by
  rw [joint_scalar_iff hn hr hs hl hg hd]
  constructor
  · rintro ⟨z,t,hz,hp⟩
    have he (i : Fin r) := (floor_basic hs hl i).1.1
    have hh := joint_weight_pos hs hl
    obtain ⟨u,hu,hb,hc⟩ := joint_clip_exists hr he hh hz
    exact ⟨t,u,(joint_price_pos hr he hh hz).1,hu,hb.2.1,hc.trans hp⟩
  · rintro ⟨t,u,ht,hu,hm,hp⟩
    have hx (i : Fin r) : 0 < jointClip (jointWeight s ell) d t u i :=
      lt_max_of_lt_left hu
    refine ⟨_,t,⟨hx,hm,fun _ => le_max_of_le_right (le_max_right _ _),?_⟩,hp⟩
    intro i
    rw [div_le_iff₀ (hx i),mul_comm,← div_le_iff₀ ht]
    exact le_max_of_le_right (le_max_left _ _)

theorem joint_of_minimum (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hd : 0 ≤ d)
    (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hmin : ∀ z v, scalarBudget ell (jointWeight s ell) z d v →
      scalarPrice ell x t ≤ scalarPrice ell z v) :
    IsGreatest (jointValues n s d) ((n:ℝ)^2 / scalarPrice ell x t) := by
  have hp := (joint_price_pos hr (fun i => (floor_basic hs hl i).1.1)
    (joint_weight_pos hs hl) hb).2
  have hn' : 0 < (n:ℝ)^2 := by positivity
  have hg := div_pos hn' hp
  constructor
  · apply (joint_scalar_iff hn hr hs hl hg hd).mpr
    exact ⟨x,t,hb,le_of_eq (by field_simp)⟩
  · intro g hm
    rcases le_or_gt g 0 with h|h
    · exact h.trans hg.le
    obtain ⟨z,v,hz,hc⟩ := (joint_scalar_iff hn hr hs hl h hd).mp hm
    rw [le_div_iff₀ hp,mul_comm]
    exact (le_div_iff₀ h).mp ((hmin z v hz).trans hc)

theorem joint_certificate {gamma : Fin r → ℝ} {μ : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hd : 0 ≤ d)
    (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x gamma d t μ) :
    IsGreatest (jointValues n s d) ((n:ℝ)^2 / scalarPrice ell x t) :=
  joint_of_minimum hn hr hs hl hd hb fun _ _ hz =>
    scalar_certificate_minimal (fun i => (floor_basic hs hl i).1.1)
      (fun i => (joint_weight_pos hs hl i).le) hb hz hc

end

section

/-! A continuous choice of scale for a finite family of clipped costs. -/

section ContinuousBudget

variable {r : ℕ} {ell h : Fin r → ℝ} {d : ℝ}

def limitBudget (ell h : Fin r → ℝ) (d θ z : ℝ) :=
  ∑ i, ell i * max (z * max 1 (θ * h i)) (d * (1 + h i))

theorem limit_monotone (he : ∀ i, 0 < ell i) (h : Fin r → ℝ) (d θ : ℝ) :
    Monotone (limitBudget ell h d θ) := by
  intro x y hxy
  unfold limitBudget
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (max_le_max (mul_le_mul_of_nonneg_right hxy (le_max_of_le_left zero_le_one)) le_rfl) (he i).le

/-- Above the total floor cost at least one summand must grow strictly. -/
theorem limit_strict (he : ∀ i, 0 < ell i) (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    {θ x y : ℝ} (hxy : x < y) (hy : 1 ≤ limitBudget ell h d θ y) :
    limitBudget ell h d θ x < limitBudget ell h d θ y := by
  have hex : ∃ i, d * (1 + h i) < y * max 1 (θ * h i) := by
    by_contra! hz
    have hsum : limitBudget ell h d θ y = ∑ i, ell i * (d * (1 + h i)) :=
      Finset.sum_congr rfl fun i _ => by rw [max_eq_right (hz i)]
    exact hb.not_ge (hy.trans_eq hsum)
  obtain ⟨j,hj⟩ := hex
  unfold limitBudget
  refine Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,?_⟩
  · intro i _
    exact mul_le_mul_of_nonneg_left
      (max_le_max (mul_le_mul_of_nonneg_right hxy.le (le_max_of_le_left zero_le_one)) le_rfl)
      (he i).le
  · rw [max_eq_left hj.le]
    exact mul_lt_mul_of_pos_left
      (max_lt (mul_lt_mul_of_pos_right hxy (zero_lt_one.trans_le (le_max_left _ _))) hj) (he j)

theorem limit_root (hr : 0 < r) (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hd : 0 ≤ d) (hb : (∑ i, ell i * (d * (1 + h i))) < 1) (θ : ℝ) :
    ∃ z, 0 < z ∧ limitBudget ell h d θ z = 1 := by
  have hc : Continuous (limitBudget ell h d θ) := by
    unfold limitBudget
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_id.mul continuous_const).max continuous_const)
  have hz (i : Fin r) : 0 ≤ d * (1 + h i) := mul_nonneg hd (add_pos zero_lt_one (hh i)).le
  have hlo : limitBudget ell h d θ 0 < 1 := by
    simpa only [limitBudget,zero_mul,fun i => max_eq_right (hz i)] using hb
  let j : Fin r := ⟨0,hr⟩
  let b := 1 / ell j
  have hp : 0 < b := div_pos zero_lt_one (he j)
  have hhi : 1 ≤ limitBudget ell h d θ b := by
    calc
      (1:ℝ) = ell j * b := by dsimp [b]; field_simp [(he j).ne']
      _ ≤ ell j * max (b * max 1 (θ * h j)) (d * (1 + h j)) := by
        apply mul_le_mul_of_nonneg_left _ (he j).le
        exact le_max_of_le_left (le_mul_of_one_le_right hp.le (le_max_left _ _))
      _ ≤ limitBudget ell h d θ b := by
        unfold limitBudget
        exact Finset.single_le_sum
          (f:=fun i => ell i * max (b * max 1 (θ * h i)) (d * (1 + h i)))
          (fun i _ => mul_nonneg (he i).le (le_max_of_le_right (hz i))) (Finset.mem_univ _)
  obtain ⟨z,hz',heq⟩ := intermediate_value_Icc hp.le hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (limitBudget ell h d θ 0) (limitBudget ell h d θ b) from ⟨hlo.le,hhi⟩)
  exact ⟨z,hz'.1.lt_of_ne (fun e => hlo.ne (e ▸ heq)),heq⟩

theorem limit_continuous (he : ∀ i, 0 < ell i) (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    {u : ℝ → ℝ} (hu : ∀ θ, limitBudget ell h d θ (u θ) = 1) : Continuous u := by
  have hc (z : ℝ) : Continuous fun t => limitBudget ell h d t z := by
    unfold limitBudget
    apply continuous_finsetSum
    intro i _
    fun_prop
  refine continuous_iff_continuousAt.mpr fun θ => tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    have hlo : limitBudget ell h d θ x < 1 :=
      (limit_strict he hb hx (hu θ).ge).trans_eq (hu θ)
    have hnear := (hc x).continuousAt.eventually (gt_mem_nhds hlo)
    filter_upwards [hnear] with t ht
    apply lt_of_not_ge
    intro htx
    exact (show limitBudget ell h d t x < 1 from ht).not_ge
      ((hu t).ge.trans (limit_monotone he h d t htx))
  · intro y hy
    have hhi : 1 < limitBudget ell h d θ y :=
      (hu θ).symm.trans_lt (limit_strict he hb hy ((hu θ).ge.trans (limit_monotone he h d θ hy.le)))
    have hnear := (hc y).continuousAt.eventually (lt_mem_nhds hhi)
    filter_upwards [hnear] with t ht
    apply lt_of_not_ge
    intro hty
    exact (show 1 < limitBudget ell h d t y from ht).not_ge
      ((limit_monotone he h d t hty).trans_eq (hu t))

theorem limit_selection (hr : 0 < r) (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hd : 0 ≤ d) (hb : (∑ i, ell i * (d * (1 + h i))) < 1) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ θ, 0 < u θ) ∧
      ∀ θ, (∑ i, ell i * max (u θ) (max ((θ*u θ)*h i) (d*(1+h i)))) = 1 := by
  choose u hp hu using limit_root hr he hh hd hb
  refine ⟨u,limit_continuous he hb hu,hp,?_⟩
  intro θ
  refine Eq.trans ?_ (hu θ)
  unfold limitBudget
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (hp θ).le,mul_one,← mul_assoc (u θ) θ,mul_comm (u θ) θ,max_assoc]

end ContinuousBudget

end

section
/-! Three probes with unequal loss parameters. Two worst scenarios tie
until the third multiplier reaches one. At two further endpoints the
third and first scales reach their respective directional floors. -/

section ThreeLosses

def tripleStrength : Fin 3 → ℝ := ![2, 103/91, 100/91]

/-- The parameter p is the directional floor on the second row.
The directional guarantee itself is 12 p / 103. -/
def tripleSupport (p a b c v : ℝ) : Prop :=
  scalarBudget (fun _ => 1) ![1, 91/12, 91/9] ![a,b,c] (12*p/103) ((91/9)/c) ∧
  scalarCertificate (fun _ => 1) ![1, 91/12, 91/9] ![a,b,c] ![0,1-v,v]
    (12*p/103) ((91/9)/c) (1/a^2)

variable {p a b c v : ℝ}

theorem triple_support_of_bounds
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : a + b + c = 1)
    (hf : 24*p ≤ 103*a) (hg : p ≤ b) (hk : 400*p ≤ 309*c)
    (hca : 9*c ≤ 91*a) (hcb : 3*c ≤ 4*b)
    (hv : 0 ≤ v) (hw : v ≤ 1) (hs : v = 1 ∨ 3*c = 4*b)
    (hu : (1+(1-v)*(91/12))*a^2 ≤ b^2)
    (hu' : b = p ∨ (1+(1-v)*(91/12))*a^2 = b^2)
    (hz : (1+v*(91/9))*a^2 ≤ c^2)
    (hz' : 309*c = 400*p ∨ (1+v*(91/9))*a^2 = c^2) :
    tripleSupport p a b c v := by
  refine ⟨⟨?_,?_,?_,?_⟩, ?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · simpa [Fin.sum_univ_three] using ht
  · intro i
    fin_cases i <;> norm_num <;> linarith only [hf,hg,hk]
  · intro i
    fin_cases i
    · exact (div_le_div_iff₀ ha hc).mpr (by norm_num; linarith only [hca])
    · exact (div_le_div_iff₀ hb hc).mpr (by norm_num; linarith only [hcb])
    · exact le_rfl
  · intro i
    fin_cases i
    · exact le_rfl
    · exact sub_nonneg.mpr hw
    · exact hv
  · simp [Fin.sum_univ_three]
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · rcases hs with rfl | h
      · left
        exact sub_self _
      · right
        exact (div_eq_div_iff hb.ne' hc.ne').mpr (by norm_num; linarith only [h])
    · exact Or.inr rfl
  · intro i
    have step {x k : ℝ} (hx : 0 < x) :
        k / x^2 ≤ 1/a^2 ↔ k*a^2 ≤ x^2 := by
      rw [div_le_div_iff₀ (pow_pos hx 2) (pow_pos ha 2), one_mul]
    have step' {x k : ℝ} (hx : 0 < x) :
        k / x^2 = 1/a^2 ↔ k*a^2 = x^2 := by
      rw [div_eq_div_iff (pow_pos hx 2).ne' (pow_pos ha 2).ne', one_mul]
    fin_cases i
    · norm_num
    · refine ⟨(step hb).mpr hu, hu'.imp (fun h => ?_) (step' hb).mpr⟩
      norm_num
      linarith only [h]
    · refine ⟨(step hc).mpr hz, hz'.imp (fun h => ?_) (step' hc).mpr⟩
      norm_num
      linarith only [h]

def tripleMultiplier (a c : ℝ) := (9*c^2-9*a^2)/(91*a^2)

/-- Rows two and three share the largest surcharge. -/
theorem triple_tied (ha : 0 < a) (ht : a+b+c = 1)
    (hf : 24*p ≤ 103*a) (hg : p ≤ b) (hk : 400*p ≤ 309*c)
    (htie : 3*c = 4*b) (hlo : 2*a ≤ b) (hhi : 3*c ≤ 10*a)
    (hh : b = p ∨ b = 2*a) : tripleSupport p a b c (tripleMultiplier a c) := by
  have hb : 0 < b := by linarith only [ha,hlo]
  have hc : 0 < c := by linarith only [hb,htie]
  have hs : (3*c)^2 ≤ (10*a)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hhi
  have he : (3*c)^2 = (4*b)^2 := congrArg (fun z : ℝ => z^2) htie
  have hu : (2*a)^2 ≤ b^2 := (sq_le_sq₀ (by positivity) hb.le).mpr hlo
  have hm : tripleMultiplier a c * a^2 = (9*c^2-9*a^2)/91 := by
    unfold tripleMultiplier
    field_simp
  have hw : 0 ≤ tripleMultiplier a c := by
    refine div_nonneg ?_ (by positivity)
    linarith only [hu,he,sq_nonneg a]
  have hv : tripleMultiplier a c ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 91*a^2)).mpr
    linarith only [hs]
  have hz : (1+tripleMultiplier a c*(91/9))*a^2 = c^2 := by linarith only [hm]
  refine triple_support_of_bounds ha hb hc ht hf hg hk (by linarith only [ha,hhi])
    htie.le hw hv (Or.inr htie) ?_ ?_ hz.le (Or.inr hz)
  · linarith only [hm,hu,he]
  · refine hh.imp_right (fun h => ?_)
    have hu' : b^2 = (2*a)^2 := congrArg (fun z : ℝ => z^2) h
    linarith only [hm,hu',he]

/-- The second scale is on its floor and the third scenario carries all the weight. -/
theorem triple_single (ha : 0 < a) (ht : a+p+c = 1)
    (hf : 24*p ≤ 103*a) (hk : 400*p ≤ 309*c)
    (hca : 9*c ≤ 91*a) (hcb : 3*c ≤ 4*p) (hap : a ≤ p) (hlo : 10*a ≤ 3*c)
    (hh : 309*c = 400*p ∨ 3*c = 10*a) : tripleSupport p a p c 1 := by
  have hp := ha.trans_le hap
  have hc : 0 < c := by linarith only [hlo,ha]
  refine triple_support_of_bounds ha hp hc ht hf le_rfl hk hca hcb zero_le_one le_rfl
    (Or.inl rfl) ?_ (Or.inl rfl) ?_ ?_
  · simpa using (sq_le_sq₀ ha.le hp.le).mpr hap
  · have hz := (sq_le_sq₀ (by positivity) (by positivity)).mpr hlo
    linarith only [hz]
  · refine hh.imp_right (fun h => ?_)
    have hz := congrArg (fun z : ℝ => z^2) h
    linarith only [hz]

theorem triple_live (i : Fin 3) : 1 ≤ tripleStrength i := by
  fin_cases i <;> norm_num [tripleStrength]

theorem triple_level : floorLevel 3 tripleStrength (fun _ => 1) (100/91) := by
  refine ⟨by norm_num, by norm_num [Fin.sum_univ_three], ?_⟩
  intro i
  fin_cases i <;> norm_num [tripleStrength]

theorem triple_direction :
    IsGreatest (floorValues 3 tripleStrength) (36/781) := by
  have h := floor_optimum (by decide) (by decide) triple_live triple_level
  norm_num [floorTotal, floorTerm, Fin.sum_univ_three, tripleStrength] at h
  exact h

theorem triple_empty (hu : 309/781 < p) :
    jointValues 3 tripleStrength (12*p/103) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro u ⟨w,hw,_,hd⟩
  have := triple_direction.2 (show 12*p/103 ∈ floorValues 3 tripleStrength from ⟨w,hw,hd⟩)
  linarith only [hu,this]

theorem triple_base_support (hu : p ≤ 6/17) :
    tripleSupport p (3/17) (6/17) (8/17) (55/91) := by
  have h : (55:ℝ)/91 = tripleMultiplier (3/17) (8/17) := by norm_num [tripleMultiplier]
  rw [h]
  apply triple_tied <;> try linarith only [hu]
  exact Or.inr (by norm_num)

theorem triple_shared_support (hl : 6/17 ≤ p) (hu : p ≤ 15/41) :
    tripleSupport p (1-7*p/3) p (4*p/3) (tripleMultiplier (1-7*p/3) (4*p/3)) := by
  apply triple_tied <;> first | exact Or.inl rfl | linarith only [hl,hu]

theorem triple_free_support (hl : 15/41 ≤ p) (hu : p ≤ 309/829) :
    tripleSupport p (3*(1-p)/13) p (10*(1-p)/13) 1 := by
  apply triple_single <;> try linarith only [hl,hu]
  exact Or.inr (by ring)

theorem triple_floor_support (hl : 309/829 ≤ p) (hu : p ≤ 309/781) :
    tripleSupport p (1-709*p/309) p (400*p/309) 1 := by
  apply triple_single <;> try linarith only [hl,hu]
  exact Or.inl (by ring)

theorem triple_optimum (hp : 0 ≤ p) (hs : tripleSupport p a b c v) :
    IsGreatest (jointValues 3 tripleStrength (12*p/103)) (9 / (1/a + 1/b + 100/(9*c))) := by
  have hw : jointWeight tripleStrength (fun _ => 1) = ![1,91/12,91/9] := by
    funext i
    fin_cases i <;> norm_num [jointWeight, tripleStrength]
  unfold tripleSupport at hs
  rw [← hw] at hs
  have h := joint_certificate (by decide) (by decide) triple_live triple_level
    (by positivity : 0 ≤ 12*p/103) hs.1 hs.2
  have he : (↑(3:ℕ):ℝ)^2 / scalarPrice (fun _ => 1) ![a,b,c] ((91/9)/c) =
      9 / (1/a + 1/b + 100/(9*c)) := by
    norm_num [scalarPrice, Fin.sum_univ_three]
    ring
  exact he ▸ h

def tripleShared (p : ℝ) := 27*p*(3-7*p)/(84-187*p)
def tripleFree (p : ℝ) := 81*p*(1-p)/(9+160*p)
def tripleFloor (p : ℝ) := 108*p*(309-709*p)/(35535-77827*p)

theorem triple_base (hl : 0 ≤ p) (hu : p ≤ 6/17) :
    IsGreatest (jointValues 3 tripleStrength (12*p/103)) (81/289) := by
  have h := triple_optimum hl (triple_base_support hu)
  norm_num at h
  exact h

theorem triple_shared (hl : 6/17 ≤ p) (hu : p ≤ 15/41) :
    IsGreatest (jointValues 3 tripleStrength (12*p/103)) (tripleShared p) := by
  have hp : 0 < p := by linarith only [hl]
  have ha : 0 < 1-7*p/3 := by linarith only [hu]
  have hd : 0 < 84-187*p := by linarith only [hu]
  have he : 9 / (1/(1-7*p/3) + 1/p + 100/(9*(4*p/3))) = tripleShared p := by
    unfold tripleShared
    rw [div_eq_div_iff (by positivity) hd.ne']
    field_simp (disch := first | positivity | linarith only [hp,hu])
    ring
  rw [← he]
  exact triple_optimum hp.le (triple_shared_support hl hu)

theorem triple_free (hl : 15/41 ≤ p) (hu : p ≤ 309/829) :
    IsGreatest (jointValues 3 tripleStrength (12*p/103)) (tripleFree p) := by
  have hp : 0 < p := by linarith only [hl]
  have ha : 0 < 1-p := by linarith only [hu]
  have he : 9 / (1/(3*(1-p)/13) + 1/p + 100/(9*(10*(1-p)/13))) = tripleFree p := by
    unfold tripleFree
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  rw [← he]
  exact triple_optimum hp.le (triple_free_support hl hu)

theorem triple_floor (hl : 309/829 ≤ p) (hu : p ≤ 309/781) :
    IsGreatest (jointValues 3 tripleStrength (12*p/103)) (tripleFloor p) := by
  have hp : 0 < p := by linarith only [hl]
  have ha : 0 < 1-709*p/309 := by linarith only [hu]
  have hd : 0 < 35535-77827*p := by linarith only [hu]
  have he : 9 / (1/(1-709*p/309) + 1/p + 100/(9*(400*p/309))) = tripleFloor p := by
    unfold tripleFloor
    rw [div_eq_div_iff (by positivity) hd.ne']
    field_simp (disch := first | positivity | linarith only [hp,hu])
    ring
  rw [← he]
  exact triple_optimum hp.le (triple_floor_support hl hu)

/-- Exact squared score as a function of the required directional guarantee. -/
def tripleScore (d : ℝ) :=
  let p := 103*d/12
  if p ≤ 6/17 then 81/289
  else if p ≤ 15/41 then tripleShared p
  else if p ≤ 309/829 then tripleFree p
  else tripleFloor p

theorem triple_frontier {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 36/781) :
    IsGreatest (jointValues 3 tripleStrength d) (tripleScore d) := by
  let p := 103*d/12
  have he : 12*p/103 = d := by dsimp [p]; ring
  have hpu : p ≤ 309/781 := by dsimp [p]; linarith only [hu]
  unfold tripleScore
  change IsGreatest (jointValues 3 tripleStrength d)
    (if p ≤ 6/17 then 81/289 else if p ≤ 15/41 then tripleShared p
     else if p ≤ 309/829 then tripleFree p else tripleFloor p)
  rw [← he]
  split
  · exact triple_base (by dsimp [p]; positivity) (by assumption)
  split
  · exact triple_shared (le_of_not_ge (by assumption)) (by assumption)
  split
  · exact triple_free (le_of_not_ge (by assumption)) (by assumption)
  · exact triple_floor (le_of_not_ge (by assumption)) hpu

theorem triple_above {d : ℝ} (hd : 36/781 < d) :
    jointValues 3 tripleStrength d = ∅ := by
  have h := triple_empty (p := 103*d/12) (by linarith only [hd])
  rwa [show 12*(103*d/12)/103 = d by ring] at h

/-- The three pairs of adjacent rational continuations have quadratic contact.
This statement is algebraic and does not assert feasibility outside each branch. -/
theorem triple_contact (hl : 0 ≤ p) (hu : p ≤ 309/781) :
    81/289 - tripleShared p = 189*(17*p-6)^2/(289*(84-187*p)) ∧
    tripleFree p - tripleShared p = 27*p*(41*p-15)^2/((9+160*p)*(84-187*p)) ∧
    tripleFree p - tripleFloor p = 27*p*(829*p-309)^2/((9+160*p)*(35535-77827*p)) := by
  unfold tripleShared tripleFree tripleFloor
  refine ⟨?_,?_,?_⟩ <;> field_simp (disch := linarith only [hl,hu]) <;> ring

/-- The fraction of the supporting weight on the third scenario increases
strictly across the interval where the second scale follows its floor
and both scenarios still attain the largest surcharge. -/
theorem triple_multiplier_growth :
    StrictMonoOn (fun p => tripleMultiplier (1-7*p/3) (4*p/3)) (Set.Icc (6/17:ℝ) (15/41)) := by
  intro p hp u hu hpu
  have h₀ : 0 < p := by linarith only [hp.1]
  have h₁ : 0 < 1-7*p/3 := by linarith only [hp.2]
  have h₂ : 0 < 1-7*u/3 := by linarith only [hu.2]
  have he : (4*p/3)/(1-7*p/3) < (4*u/3)/(1-7*u/3) := by
    apply (div_lt_div_iff₀ h₁ h₂).mpr
    linarith only [hpu]
  have h₃ := h₀.trans hpu
  have hs := (sq_lt_sq₀ (by positivity) (by positivity)).mpr he
  rw [div_pow,div_pow (4*u/3) (1-7*u/3),div_lt_div_iff₀ (pow_pos h₁ 2) (pow_pos h₂ 2)] at hs
  dsimp [tripleMultiplier]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs]

theorem triple_multiplier_endpoints :
    tripleMultiplier (1-7*(6/17)/3) (4*(6/17)/3) = 55/91 ∧
    tripleMultiplier (1-7*(15/41)/3) (4*(15/41)/3) = 1 := by
  norm_num [tripleMultiplier]

theorem triple_scenarios (hl : 0 ≤ p) (hu : p ≤ 309/781) :
    ∃ a b c v, tripleSupport p a b c v ∧
      IsGreatest (jointValues 3 tripleStrength (12*p/103)) (9 / (1/a + 1/b + 100/(9*c))) ∧
      1/a < (91/9)/c ∧ ((91/12)/b = (91/9)/c ↔ p ≤ 15/41) := by
  have aux {a b c v : ℝ} (h : tripleSupport p a b c v)
      (h₁ : 9*c < 91*a) (h₂ : 3*c = 4*b ↔ p ≤ 15/41) :
      1/a < (91/9)/c ∧ ((91/12)/b = (91/9)/c ↔ p ≤ 15/41) := by
    have ha : 0 < a := h.1.1 0
    have hb : 0 < b := h.1.1 1
    have hc : 0 < c := h.1.1 2
    rw [div_lt_div_iff₀ ha hc, div_eq_div_iff hb.ne' hc.ne', ← h₂]
    exact ⟨by linarith only [h₁], ⟨fun he => by linarith only [he],
      fun he => by linarith only [he]⟩⟩
  rcases le_total p (6/17) with h|h
  · have hx := triple_base_support h
    exact ⟨_,_,_,_,hx,triple_optimum hl hx,aux hx (by norm_num) (by norm_num; linarith only [h])⟩
  rcases le_total p (15/41) with k|k
  · have hx := triple_shared_support h k
    exact ⟨_,_,_,_,hx,triple_optimum hl hx,aux hx (by linarith only [k]) (iff_of_true (by ring) k)⟩
  rcases le_total p (309/829) with l|l
  · have hx := triple_free_support k l
    refine ⟨_,_,_,_,hx,triple_optimum hl hx,aux hx (by linarith only [l]) ?_⟩
    constructor <;> intro he <;> linarith only [k,he]
  · have hx := triple_floor_support l hu
    refine ⟨_,_,_,_,hx,triple_optimum hl hx,aux hx (by linarith only [hu]) ?_⟩
    constructor <;> intro he <;> linarith only [l,he]

end ThreeLosses

end

section
/-! Existence of supporting multipliers when the floor budget is strictly below one. -/

section CapacityCrossing

open Filter Topology

variable {r : ℕ} {ell h : Fin r → ℝ} {d : ℝ} {u : ℝ → ℝ}

def strictCapacitySum (ell h : Fin r → ℝ) (d : ℝ) (u : ℝ → ℝ) (θ : ℝ) :=
  ∑ i, ell i * scalarStrictCap (h i) d (θ * u θ) (u θ)

def weakCapacitySum (ell h : Fin r → ℝ) (d : ℝ) (u : ℝ → ℝ) (θ : ℝ) :=
  ∑ i, ell i * scalarWeakCap (h i) d (θ * u θ) (u θ)

theorem capacity_cancel (h θ : ℝ) {a : ℝ} (ha : 0 < a) :
    scalarCapacity h (θ * a) a = max 0 (((θ * h) ^ 2 - 1) / h) := by
  have hq : (θ * a * h) ^ 2 / a ^ 2 = (θ * h) ^ 2 := by field_simp
  rw [scalarCapacity, hq]

theorem capacity_continuous (h : ℝ) (hp : ∀ θ, 0 < u θ) :
    Continuous (fun θ => scalarCapacity h (θ * u θ) (u θ)) := by
  simp_rw [capacity_cancel h _ (hp _)]
  fun_prop

theorem capacity_selection (h a : ℝ) (hp : ∀ θ, 0 < u θ) (p : Prop) [Decidable p] :
    Continuous (fun z => a * (if p then scalarCapacity h (z * u z) (u z) else 0)) := by
  by_cases hi : p
  · simp only [ite_eq_left hi]
    exact continuous_const.mul (capacity_continuous h hp)
  · simp only [ite_eq_right hi]
    exact continuous_const

/-- Strictly selected rows stay selected locally. Their contributions vary continuously. -/
theorem strict_capacity_open (he : ∀ i, 0 < ell i) (hu : Continuous u)
    (hp : ∀ θ, 0 < u θ) (h : Fin r → ℝ) (d : ℝ) :
    IsOpen {θ | 1 < strictCapacitySum ell h d u θ} := by
  refine isOpen_iff_mem_nhds.mpr fun θ hθ => ?_
  let f (z : ℝ) := ∑ i, ell i * (if d * (1 + h i) < θ * u θ * h i then
    scalarCapacity (h i) (z * u z) (u z) else 0)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact capacity_selection (h i) (ell i) hp (d * (1 + h i) < θ * u θ * h i)
  have ha : ∀ᶠ z in 𝓝 θ, ∀ i, d * (1 + h i) < θ * u θ * h i →
      d * (1 + h i) < z * u z * h i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : d * (1 + h i) < θ * u θ * h i
    · have hc : Continuous (fun z => z * u z * h i) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hi)] with z hz _
      exact hz
    · exact Eventually.of_forall fun _ hi' => (hi hi').elim
  have hz : 1 < f θ := hθ
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hz), ha] with z hz' ht
  apply lt_of_lt_of_le (show 1 < f z from hz')
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (he i).le
  split
  · next hi => simp [scalarStrictCap, ht i hi]
  · exact (scalar_cap_order _ _ _ _).1

/-- Rows excluded from the weak selection stay excluded locally. -/
theorem weak_capacity_open (he : ∀ i, 0 < ell i) (hu : Continuous u)
    (hp : ∀ θ, 0 < u θ) (h : Fin r → ℝ) (d : ℝ) :
    IsOpen {θ | weakCapacitySum ell h d u θ < 1} := by
  refine isOpen_iff_mem_nhds.mpr fun θ hθ => ?_
  let f (z : ℝ) := ∑ i, ell i * (if d * (1 + h i) ≤ θ * u θ * h i then
    scalarCapacity (h i) (z * u z) (u z) else 0)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact capacity_selection (h i) (ell i) hp (d * (1 + h i) ≤ θ * u θ * h i)
  have ha : ∀ᶠ z in 𝓝 θ, ∀ i, ¬ d * (1 + h i) ≤ θ * u θ * h i →
      ¬ d * (1 + h i) ≤ z * u z * h i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : d * (1 + h i) ≤ θ * u θ * h i
    · exact Eventually.of_forall fun _ hi' => (hi' hi).elim
    · have hc : Continuous (fun z => z * u z * h i) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hi))] with z hz _
      exact not_le.mpr hz
  have hz : f θ < 1 := hθ
  filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hz), ha] with z hz' ht
  apply lt_of_le_of_lt _ (show f z < 1 from hz')
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (he i).le
  split
  · exact (scalar_cap_order _ _ _ _).2.2
  · next hi => simp [scalarWeakCap, ht i hi]

theorem weak_capacity_zero (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hp : ∀ θ, 0 < u θ) (d : ℝ) : weakCapacitySum ell h d u 0 < 1 := by
  apply lt_of_le_of_lt _ zero_lt_one
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (he i).le
  apply (scalar_cap_order _ _ _ _).2.2.trans
  rw [capacity_cancel _ _ (hp 0)]
  apply max_le le_rfl
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (hh i).le

/-- One common parameter makes every row's potential weighted contribution exceed one. -/
theorem capacity_large_parameter (hr : 0 < r) (he : ∀ i, 0 < ell i)
    (hh : ∀ i, 0 < h i) (hp : ∀ θ, 0 < u θ) :
    ∃ T : ℝ, 0 < T ∧ ∀ i, 1 < T * h i ∧
      1 < ell i * scalarCapacity (h i) (T * u T) (u T) := by
  have hn : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩, Finset.mem_univ _⟩
  let b (i : Fin r) := (2 + h i / ell i) / h i
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image _ b hn
  let T := b j
  refine ⟨T,div_pos (add_pos (by norm_num) (div_pos (hh j) (he j))) (hh j),fun i => ?_⟩
  have ht : 2 + h i / ell i ≤ T * h i :=
    (div_le_iff₀ (hh i)).mp (hj i (Finset.mem_univ _))
  have hf := div_pos (hh i) (he i)
  refine ⟨by linarith only [ht,hf],?_⟩
  rw [capacity_cancel _ _ (hp T), mul_comm, ← div_lt_iff₀ (he i)]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  rw [lt_div_iff₀ (hh i), one_div_mul_eq_div]
  linarith only [ht,hf,sq_nonneg (T * h i - 1)]

/-- Strict slack ensures some row exceeds its floor, even for large parameters. -/
theorem strict_capacity_large (hr : 0 < r) (he : ∀ i, 0 < ell i)
    (hh : ∀ i, 0 < h i) (hp : ∀ θ, 0 < u θ)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    (hm : ∀ θ, (∑ i, ell i * max (u θ) (max (θ * u θ * h i) (d * (1 + h i)))) = 1) :
    ∃ T : ℝ, 0 < T ∧ 1 < strictCapacitySum ell h d u T := by
  obtain ⟨T,hT,ht⟩ := capacity_large_parameter hr he hh hp
  have hj : ∃ i, d * (1 + h i) < T * u T * h i := by
    by_contra! hz
    have hw (i : Fin r) : u T ≤ T * u T * h i := by
      rw [mul_comm T, mul_assoc]
      exact le_mul_of_one_le_right (hp T).le (ht i).1.le
    have hsum : (∑ i, ell i * (d * (1 + h i))) = 1 := by
      refine Eq.trans ?_ (hm T)
      apply Finset.sum_congr rfl
      intro i _
      rw [max_eq_right (hz i), max_eq_right ((hw i).trans (hz i))]
    exact hb.ne hsum
  obtain ⟨j,hj⟩ := hj
  refine ⟨T,hT,?_⟩
  have hv : 1 < ell j * scalarStrictCap (h j) d (T * u T) (u T) := by
    simpa [scalarStrictCap, hj] using (ht j).2
  apply hv.trans_le
  exact Finset.single_le_sum
    (f := fun i => ell i * scalarStrictCap (h i) d (T * u T) (u T))
    (fun i _ => mul_nonneg (he i).le (scalar_cap_order _ _ _ _).1) (Finset.mem_univ _)

/-- The cut exists without any continuity assumption on either selected sum. -/
theorem capacity_meet (hr : 0 < r) (he : ∀ i, 0 < ell i)
    (hh : ∀ i, 0 < h i) (hu : Continuous u) (hp : ∀ θ, 0 < u θ)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    (hm : ∀ θ, (∑ i, ell i * max (u θ) (max (θ * u θ * h i) (d * (1 + h i)))) = 1) :
    ∃ θ : ℝ, 0 < θ ∧ strictCapacitySum ell h d u θ ≤ 1 ∧ 1 ≤ weakCapacitySum ell h d u θ := by
  obtain ⟨T,hT,hhi⟩ := strict_capacity_large hr he hh hp hb hm
  have hlo := weak_capacity_zero he hh hp d
  by_contra hn
  have hsub : Set.Icc 0 T ⊆ {θ | weakCapacitySum ell h d u θ < 1} ∪
      {θ | 1 < strictCapacitySum ell h d u θ} := by
    intro θ hθ
    rcases lt_or_ge (weakCapacitySum ell h d u θ) 1 with hl|hl
    · exact Or.inl hl
    right
    change 1 < strictCapacitySum ell h d u θ
    apply lt_of_not_ge
    intro hv
    have ht : 0 < θ := hθ.1.lt_of_ne (by
      rintro rfl
      exact hlo.not_ge hl)
    exact hn ⟨θ,ht,hv,hl⟩
  obtain ⟨θ,_,hw,hs⟩ := isPreconnected_Icc _ _ (weak_capacity_open he hu hp h d)
    (strict_capacity_open he hu hp h d) hsub ⟨0,⟨le_rfl,hT.le⟩,hlo⟩ ⟨T,⟨hT.le,le_rfl⟩,hhi⟩
  have hw' : weakCapacitySum ell h d u θ < 1 := hw
  have hs' : 1 < strictCapacitySum ell h d u θ := hs
  exact (hw'.trans hs').not_ge (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (scalar_cap_order _ _ _ _).2.1 (he i).le)

/-- A positive two-level solution with a supporting multiplier exists strictly
below the directional ceiling. Several rows can tie at the same level. -/
theorem scalar_crossing (hr : 0 < r) (he : ∀ i, 0 < ell i)
    (hh : ∀ i, 0 < h i) (hd : 0 ≤ d) (hb : (∑ i, ell i * (d * (1 + h i))) < 1) :
    ∃ x t gamma μ, scalarBudget ell h x d t ∧ scalarCertificate ell h x gamma d t μ := by
  obtain ⟨u,hu,hp,hm⟩ := limit_selection hr he hh hd hb
  obtain ⟨θ,hθ,hl,hw⟩ := capacity_meet hr he hh hu hp hb hm
  obtain ⟨hx,gamma,hg⟩ := scalar_certificate_clip
    (x := fun i => max (u θ) (max (θ * u θ * h i) (d * (1 + h i))))
    hh (hp θ) (mul_pos hθ (hp θ)) (fun _ => rfl) (hm θ) hl hw
  exact ⟨_,_,gamma,_,hx,hg⟩

end CapacityCrossing

/-! Order of the two levels and a bisection enclosure for the scalar optimization. -/

section CapacityBisection

variable {r : ℕ} {ell h : Fin r → ℝ} {d : ℝ} {u : ℝ → ℝ}

def capacityBudget (ell h : Fin r → ℝ) (d θ a : ℝ) :=
  ∑ i, ell i * max a (max (θ * a * h i) (d * (1 + h i)))

/-- Two unit-budget choices cannot be strictly ordered in both levels. -/
theorem capacity_no_domination (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    {a b v w : ℝ} (ha : capacityBudget ell h d a v = 1)
    (hb' : capacityBudget ell h d b w = 1) (hv : v < w) (hy : a * v < b * w) : False := by
  have hex : ∃ i, d * (1 + h i) < max w (b * w * h i) := by
    by_contra! hn
    have heq : capacityBudget ell h d b w = ∑ i, ell i * (d * (1 + h i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← max_assoc, max_eq_right (hn i)]
    exact hb.ne (heq.symm.trans hb')
  obtain ⟨j,hj⟩ := hex
  have hs (i : Fin r) : max v (a * v * h i) < max w (b * w * h i) :=
    max_lt (lt_max_of_lt_left hv) (lt_max_of_lt_right (mul_lt_mul_of_pos_right hy (hh i)))
  have hlt : capacityBudget ell h d a v < capacityBudget ell h d b w := by
    apply Finset.sum_lt_sum
    · intro i _
      rw [← max_assoc, ← max_assoc]
      exact mul_le_mul_of_nonneg_left (max_le_max (hs i).le le_rfl) (he i).le
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [← max_assoc, ← max_assoc, max_eq_left hj.le]
      exact mul_lt_mul_of_pos_left (max_lt (hs j) hj) (he j)
  exact hlt.ne (ha.trans hb'.symm)

theorem capacity_levels_order (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    (hp : ∀ θ, 0 < u θ) (hm : ∀ θ, capacityBudget ell h d θ (u θ) = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    u b ≤ u a ∧ a * u a ≤ b * u b := by
  constructor
  · by_contra! hv
    rcases hab.eq_or_lt with h0|h0
    · exact hv.ne (congrArg u h0)
    exact capacity_no_domination he hh hb (hm a) (hm b) hv
      ((mul_lt_mul_of_pos_right h0 (hp a)).trans_le
        (mul_le_mul_of_nonneg_left hv.le (ha.trans hab)))
  · by_contra! hy
    have hv : u b < u a := lt_of_not_ge fun h =>
      hy.not_ge (mul_le_mul hab h (hp a).le (ha.trans hab))
    exact capacity_no_domination he hh hb (hm b) (hm a) hv hy

/-- The two sums are nondecreasing, with ties included only in the weak sum. -/
theorem capacity_sums_monotone (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    (hp : ∀ θ, 0 < u θ) (hm : ∀ θ, capacityBudget ell h d θ (u θ) = 1) :
    MonotoneOn (strictCapacitySum ell h d u) (Set.Ici 0) ∧
    MonotoneOn (weakCapacitySum ell h d u) (Set.Ici 0) := by
  have hc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin r) :
      scalarCapacity (h i) (a * u a) (u a) ≤ scalarCapacity (h i) (b * u b) (u b) := by
    rw [capacity_cancel _ _ (hp a), capacity_cancel _ _ (hp b)]
    apply max_le_max le_rfl
    exact div_le_div_of_nonneg_right (sub_le_sub
      (pow_le_pow_left₀ (mul_nonneg ha (hh i).le) (mul_le_mul_of_nonneg_right hab (hh i).le) 2)
      le_rfl) (hh i).le
  constructor
  · intro a ha b _ hab
    have hy := (capacity_levels_order he hh hb hp hm ha hab).2
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (he i).le
    by_cases hi : d * (1 + h i) < a * u a * h i
    · have hf := hi.trans_le (mul_le_mul_of_nonneg_right hy (hh i).le)
      simpa only [scalarStrictCap, ite_eq_left hi, ite_eq_left hf] using hc ha hab i
    · rw [scalarStrictCap, ite_eq_right hi]
      exact (scalar_cap_order _ _ _ _).1
  · intro a ha b _ hab
    have hy := (capacity_levels_order he hh hb hp hm ha hab).2
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (he i).le
    by_cases hi : d * (1 + h i) ≤ a * u a * h i
    · have hf := hi.trans (mul_le_mul_of_nonneg_right hy (hh i).le)
      simpa only [scalarWeakCap, ite_eq_left hi, ite_eq_left hf] using hc ha hab i
    · rw [scalarWeakCap, ite_eq_right hi]
      obtain ⟨hl, hw, _⟩ := scalar_cap_order (h i) d (b * u b) (u b)
      exact hl.trans hw

def capacityCut (S W : ℝ → ℝ) (θ : ℝ) :=
  0 < θ ∧ S θ ≤ 1 ∧ 1 ≤ W θ

def capacityEnclosed (S W : ℝ → ℝ) (p : ℝ × ℝ) :=
  0 ≤ p.1 ∧ ∃ θ ∈ Set.Icc p.1 p.2, capacityCut S W θ

def capacityStep (S W : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2
  if W m < 1 then (m, p.2) else if 1 < S m then (p.1, m) else (m, m)

def capacityBisect (S W : ℝ → ℝ) (T : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, T)
  | n + 1 => capacityStep S W (capacityBisect S W T n)

variable {S W : ℝ → ℝ} {T : ℝ}

/-- With exact comparisons the midpoint either solves both tests or
cuts away only points that cannot solve them. -/
theorem capacity_step (hs : MonotoneOn S (Set.Ici 0)) (hw : MonotoneOn W (Set.Ici 0))
    {p : ℝ × ℝ} (hen : capacityEnclosed S W p) :
    let q := capacityStep S W p
    capacityEnclosed S W q ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ q.2 - q.1 ≤ (p.2 - p.1) / 2 := by
  obtain ⟨ha,θ,⟨hl,hr⟩,ht,hsθ,hwθ⟩ := hen
  let m := (p.1 + p.2) / 2
  have hm : 0 < m := by dsimp [m]; linarith only [ha,hr,ht]
  have hlm : p.1 ≤ m := by dsimp [m]; linarith only [hl,hr]
  have hmr : m ≤ p.2 := by dsimp [m]; linarith only [hl,hr]
  unfold capacityStep
  dsimp only
  split
  · next h =>
    have hmθ : m ≤ θ := le_of_not_gt fun h' => h.not_ge
      (hwθ.trans (hw ht.le hm.le h'.le))
    exact ⟨⟨hm.le,θ,⟨hmθ,hr⟩,ht,hsθ,hwθ⟩,hlm,le_rfl,by dsimp; linarith⟩
  · next h =>
    split
    · next h' =>
      have hθm : θ ≤ m := le_of_not_gt fun ht' => h'.not_ge
        ((hs hm.le ht.le ht'.le).trans hsθ)
      exact ⟨⟨ha,θ,⟨hl,hθm⟩,ht,hsθ,hwθ⟩,le_rfl,hmr,by dsimp; linarith⟩
    · next h' =>
      exact ⟨⟨hm.le,m,⟨le_rfl,le_rfl⟩,hm,le_of_not_gt h',le_of_not_gt h⟩,
        hlm,hmr,by dsimp; linarith only [hl,hr]⟩

theorem capacity_geometric (hs : MonotoneOn S (Set.Ici 0)) (hw : MonotoneOn W (Set.Ici 0))
    (hen : capacityEnclosed S W (0,T)) (n : ℕ) :
    let p := capacityBisect S W T n
    capacityEnclosed S W p ∧ p.2 ≤ T ∧ p.2 - p.1 ≤ T / 2 ^ n := by
  induction n with
  | zero => exact ⟨hen,le_rfl,by simp [capacityBisect]⟩
  | succ n ih =>
    obtain ⟨hc,hr,hwidth⟩ := ih
    obtain ⟨hnew,_,hr',hhalf⟩ := capacity_step hs hw hc
    refine ⟨hnew, hr'.trans hr, hhalf.trans ?_⟩
    rw [show T / 2 ^ (n + 1) = T / 2 ^ n / 2 from by rw [pow_succ]; field_simp]
    exact div_le_div_of_nonneg_right hwidth (by norm_num)

/-- The midpoint error is measured to some valid supporting parameter.
The supporting parameter need not be unique. -/
theorem capacity_midpoint (hs : MonotoneOn S (Set.Ici 0)) (hw : MonotoneOn W (Set.Ici 0))
    (hen : capacityEnclosed S W (0,T)) (n : ℕ) :
    let p := capacityBisect S W T n
    ∃ θ ∈ Set.Icc p.1 p.2, capacityCut S W θ ∧
      |(p.1 + p.2) / 2 - θ| ≤ T / 2 ^ (n + 1) := by
  obtain ⟨⟨_,θ,⟨hl,hr⟩,ht⟩,_,hwidth⟩ := capacity_geometric hs hw hen n
  refine ⟨θ,⟨hl,hr⟩,ht,?_⟩
  rw [show T / 2 ^ (n + 1) = T / 2 ^ n / 2 from by rw [pow_succ]; field_simp, abs_le]
  constructor <;> linarith only [hl,hr,hwidth]

/-- Any positive endpoint whose strict sum exceeds one yields a valid
initial interval. Such endpoints exist by strict_capacity_large. -/
theorem capacity_start (hr : 0 < r) (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1) (hu : Continuous u)
    (hp : ∀ θ, 0 < u θ) (hm : ∀ θ, capacityBudget ell h d θ (u θ) = 1)
    (hT : 0 < T) (hS : 1 < strictCapacitySum ell h d u T) :
    capacityEnclosed (strictCapacitySum ell h d u) (weakCapacitySum ell h d u) (0,T) := by
  obtain ⟨θ,hθ,hl,hw⟩ := capacity_meet hr he hh hu hp hb hm
  have hs := (capacity_sums_monotone he hh hb hp hm).1
  have ht : θ ≤ T := le_of_not_gt fun ht' => hS.not_ge ((hs hT.le hθ.le ht'.le).trans hl)
  exact ⟨le_rfl,θ,⟨hθ.le,ht⟩,hθ,hl,hw⟩

/-- The bracket contains a parameter certifying a global optimizer and contracts
geometrically in the parameter. No objective bound for floating-point iterations is used. -/
theorem scalar_bisection (hr : 0 < r) (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1) (hu : Continuous u)
    (hp : ∀ θ, 0 < u θ) (hm : ∀ θ, capacityBudget ell h d θ (u θ) = 1)
    (hT : 0 < T) (hS : 1 < strictCapacitySum ell h d u T) (n : ℕ) :
    let p := capacityBisect (strictCapacitySum ell h d u) (weakCapacitySum ell h d u) T n
    0 ≤ p.1 ∧ p.2 ≤ T ∧ p.2 - p.1 ≤ T / 2 ^ n ∧
      ∃ θ ∈ Set.Icc p.1 p.2, 0 < θ ∧ |(p.1 + p.2) / 2 - θ| ≤ T / 2 ^ (n + 1) ∧
        let x := fun i => max (u θ) (max (θ * u θ * h i) (d * (1 + h i)))
        scalarBudget ell h x d (1 / (θ * u θ)) ∧
        ∃ g, scalarCertificate ell h x g d (1 / (θ * u θ)) (1 / u θ ^ 2) := by
  obtain ⟨hs,hw⟩ := capacity_sums_monotone he hh hb hp hm
  have h0 := capacity_start hr he hh hb hu hp hm hT hS
  obtain ⟨hen,hhi,hwidth⟩ := capacity_geometric hs hw h0 n
  obtain ⟨θ,hθ,⟨ht,hl,hr'⟩,hmid⟩ := capacity_midpoint hs hw h0 n
  exact ⟨hen.1,hhi,hwidth,θ,hθ,ht,hmid,
    scalar_certificate_clip hh (hp θ) (mul_pos ht (hp θ)) (fun _ => rfl) (hm θ) hl hr'⟩

end CapacityBisection

/-! A continuum of supporting levels for one allocation. -/

section TwoLosses

def tiedStrength : Fin 2 → ℝ := ![3/2,4/3]

def tiedWeight : Fin 2 → ℝ := ![2,3]

def tiedScale : Fin 2 → ℝ := ![2/5,3/5]

theorem tied_weight_pos (i : Fin 2) : 0 < tiedWeight i := by
  fin_cases i <;> norm_num [tiedWeight]

theorem tied_floor_cost :
    (∑ i, (1:ℝ) * ((2/15) * (1 + tiedWeight i))) = 14/15 := by
  norm_num [Fin.sum_univ_two, tiedWeight]

theorem tied_allocation {a : ℝ} (ha : a ≤ 2/5) (i : Fin 2) :
    tiedScale i = max a (max ((1/5) * tiedWeight i) ((2/15) * (1 + tiedWeight i))) := by
  fin_cases i
  · norm_num [tiedWeight, tiedScale, max_eq_right ha]
  · have hl : a ≤ 3/5 := by linarith only [ha]
    norm_num [tiedWeight, tiedScale, max_eq_right hl]

variable {u : ℝ → ℝ} {θ : ℝ}

/-- Above the threshold the budget forces the product of the two parameters to stay fixed. -/
theorem tied_level (hm : ∀ z, capacityBudget (fun _ => 1) tiedWeight (2/15) z (u z) = 1)
    (ht : 1/2 ≤ θ) :
    u θ = 1 / (5 * θ) ∧ θ * u θ = 1/5 ∧ u θ ≤ 2/5 := by
  have ht0 : 0 < θ := by linarith only [ht]
  let v := 1 / (5 * θ)
  have hv : v ≤ 2/5 := (div_le_iff₀ (by positivity : 0 < 5 * θ)).mpr (by linarith only [ht])
  have hy : θ * v = 1/5 := by unfold v; field_simp
  have ha : capacityBudget (fun _ => 1) tiedWeight (2/15) θ v = 1 := by
    calc
      _ = ∑ i, (1:ℝ) * tiedScale i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hy, tied_allocation hv i]
      _ = 1 := by norm_num [tiedScale, Fin.sum_univ_two]
  have hb := tied_floor_cost.trans_lt (by norm_num : (14:ℝ)/15 < 1)
  have he (i : Fin 2) : (0:ℝ) < (fun _ : Fin 2 => (1:ℝ)) i := zero_lt_one
  have heq : u θ = v := by
    rcases lt_trichotomy (u θ) v with h|h|h
    · exact (capacity_no_domination he tied_weight_pos hb (hm θ) ha h
        (mul_lt_mul_of_pos_left h ht0)).elim
    · exact h
    · exact (capacity_no_domination he tied_weight_pos hb ha (hm θ) h
        (mul_lt_mul_of_pos_left h ht0)).elim
  exact ⟨heq,by rw [heq,hy],heq.trans_le hv⟩

theorem tied_capacity_sums (hp : ∀ z, 0 < u z)
    (hm : ∀ z, capacityBudget (fun _ => 1) tiedWeight (2/15) z (u z) = 1)
    (ht : 1/2 ≤ θ) :
    strictCapacitySum (fun _ => 1) tiedWeight (2/15) u θ = 3 * θ ^ 2 - 1/3 ∧
    weakCapacitySum (fun _ => 1) tiedWeight (2/15) u θ = 5 * θ ^ 2 - 5/6 := by
  have hy := (tied_level hm ht).2.1
  have hc2 : scalarCapacity 2 (θ * u θ) (u θ) = 2 * θ ^ 2 - 1/2 := by
    rw [capacity_cancel _ _ (hp θ)]
    rw [max_eq_right (by nlinarith only [ht] : 0 ≤ ((θ * 2) ^ 2 - 1) / 2)]
    ring
  have hc3 : scalarCapacity 3 (θ * u θ) (u θ) = 3 * θ ^ 2 - 1/3 := by
    rw [capacity_cancel _ _ (hp θ)]
    rw [max_eq_right (by nlinarith only [ht] : 0 ≤ ((θ * 3) ^ 2 - 1) / 3)]
    ring
  have h2 : (2:ℝ)/15 * (1 + 2) = θ * u θ * 2 := by rw [hy]; norm_num
  have h3 : (2:ℝ)/15 * (1 + 3) < θ * u θ * 3 := by rw [hy]; norm_num
  simp only [strictCapacitySum, weakCapacitySum, Fin.sum_univ_two, one_mul,
    show tiedWeight 0 = 2 from rfl, show tiedWeight 1 = 3 from rfl,
    scalarStrictCap, scalarWeakCap, ite_eq_right h2.not_lt, ite_eq_left h2.le,
    ite_eq_left h3, ite_eq_left h3.le, hc2, hc3]
  constructor <;> ring

theorem tied_interval_lower (ht : θ ∈ Set.Icc (Real.sqrt (11/30)) (2/3)) :
    1/2 ≤ θ := by
  have hx := Real.sqrt_le_iff.mp ht.1
  nlinarith only [hx.1, hx.2]

/-- Exactly this closed interval passes both tests. The optimizer is constant on it. -/
theorem tied_crossing_interval (hp : ∀ z, 0 < u z)
    (hm : ∀ z, capacityBudget (fun _ => 1) tiedWeight (2/15) z (u z) = 1) (θ : ℝ) :
    capacityCut (strictCapacitySum (fun _ => 1) tiedWeight (2/15) u)
      (weakCapacitySum (fun _ => 1) tiedWeight (2/15) u) θ ↔
      θ ∈ Set.Icc (Real.sqrt (11/30)) (2/3) := by
  constructor
  · rintro ⟨hθ,hs,hw⟩
    have ht : 1/2 ≤ θ := by
      by_contra! hn
      have hb := tied_floor_cost.trans_lt (by norm_num : (14:ℝ)/15 < 1)
      have hmono := (capacity_sums_monotone (fun _ => zero_lt_one) tied_weight_pos hb hp hm).2
      have hw0 := hw.trans (hmono hθ.le (by norm_num : (0:ℝ) ≤ 1/2) hn.le)
      rw [(tied_capacity_sums hp hm le_rfl).2] at hw0
      norm_num at hw0
    obtain ⟨hs',hw'⟩ := tied_capacity_sums hp hm ht
    rw [hs'] at hs
    rw [hw'] at hw
    exact ⟨Real.sqrt_le_iff.mpr ⟨hθ.le,by linarith only [hw]⟩,by nlinarith only [ht,hs]⟩
  · intro ht
    have hl := tied_interval_lower ht
    have hsq := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ θ) ht.2 2
    have hsq' := (Real.sqrt_le_iff.mp ht.1).2
    obtain ⟨hs,hw⟩ := tied_capacity_sums hp hm hl
    refine ⟨by linarith only [hl],?_,?_⟩
    · rw [hs]
      linarith only [hsq]
    · rw [hw]
      linarith only [hsq']

theorem tied_certificate (ht : θ ∈ Set.Icc (Real.sqrt (11/30)) (2/3)) :
    scalarBudget (fun _ => 1) tiedWeight tiedScale (2/15) 5 ∧
    ∃ g, scalarCertificate (fun _ => 1) tiedWeight tiedScale g (2/15) 5 (25 * θ ^ 2) := by
  have hb := tied_floor_cost.trans_lt (by norm_num : (14:ℝ)/15 < 1)
  obtain ⟨u,_,hp,hm⟩ := limit_selection (by decide : 0 < 2) (fun _ => zero_lt_one)
    tied_weight_pos (by norm_num : (0:ℝ) ≤ 2/15) hb
  obtain ⟨hθ,hl,hw⟩ := (tied_crossing_interval hp hm θ).mpr ht
  obtain ⟨hv,hy,ha⟩ := tied_level hm (tied_interval_lower ht)
  have hx (i : Fin 2) : tiedScale i =
      max (u θ) (max (θ * u θ * tiedWeight i) ((2/15) * (1 + tiedWeight i))) := by
    rw [hy]
    exact tied_allocation ha i
  have hm' : (∑ i, (1:ℝ) * tiedScale i) = 1 := by norm_num [tiedScale, Fin.sum_univ_two]
  have hc := scalar_certificate_clip tied_weight_pos (hp θ) (mul_pos hθ (hp θ)) hx hm' hl hw
  have ht' : 1 / (θ * u θ) = 5 := by rw [hy]; norm_num
  have hμ : 1 / u θ ^ 2 = 25 * θ ^ 2 := by rw [hv]; field_simp; ring
  rw [ht',hμ] at hc
  exact hc

theorem tied_nonunique :
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ z, 0 < u z) ∧
      (∀ z, capacityBudget (fun _ => 1) tiedWeight (2/15) z (u z) = 1) ∧
      let S := strictCapacitySum (fun _ => 1) tiedWeight (2/15) u
      let W := weakCapacitySum (fun _ => 1) tiedWeight (2/15) u
      (5:ℝ)/8 < 2/3 ∧ capacityCut S W (5/8) ∧ capacityCut S W (2/3) := by
  have hb := tied_floor_cost.trans_lt (by norm_num : (14:ℝ)/15 < 1)
  obtain ⟨u,hu,hp,hm⟩ := limit_selection (by decide : 0 < 2) (fun _ => zero_lt_one)
    tied_weight_pos (by norm_num : (0:ℝ) ≤ 2/15) hb
  refine ⟨u,hu,hp,hm,by norm_num,(tied_crossing_interval hp hm _).mpr ?_,
    (tied_crossing_interval hp hm _).mpr ?_⟩ <;> (rw [Set.mem_Icc, Real.sqrt_le_iff]; norm_num)

theorem tied_optimum : IsGreatest (jointValues 2 tiedStrength (2/15)) (24/55) := by
  have hs : ∀ i, 1 ≤ tiedStrength i := by intro i; fin_cases i <;> norm_num [tiedStrength]
  have hl : floorLevel 2 tiedStrength (fun _ => 1) (4/3) := by
    refine ⟨by norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
    intro i
    fin_cases i <;> norm_num [tiedStrength]
  have hw : jointWeight tiedStrength (fun _ => 1) = tiedWeight := by
    funext i
    fin_cases i <;> norm_num [jointWeight, tiedStrength, tiedWeight]
  obtain ⟨hb,g,hg⟩ := tied_certificate
    (by (rw [Set.mem_Icc, Real.sqrt_le_iff]; norm_num) : (5:ℝ)/8 ∈ Set.Icc (Real.sqrt (11/30)) (2/3))
  rw [← hw] at hb hg
  have h := joint_certificate (by decide) (by decide) hs hl
    (by norm_num : (0:ℝ) ≤ 2/15) hb hg
  norm_num [scalarPrice, tiedScale, Fin.sum_univ_two] at h
  exact h

end TwoLosses

end

section
/-! Attainment, boundary cases and classification of all joint optimizers. -/
variable {n r : ℕ} {s ell x h a p b gamma : Fin r → ℝ} {q g d t μ v : ℝ}

theorem joint_ceiling_support (hr : 0 < r) (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hd : 0 < d) (hm : (∑ i, ell i * (d * (1 + h i))) = 1) :
    ∃ x t gamma μ, scalarBudget ell h x d t ∧ scalarCertificate ell h x gamma d t μ := by
  let x (i : Fin r) := d * (1+h i)
  have hx (i : Fin r) : 0 < x i := mul_pos hd (add_pos zero_lt_one (hh i))
  have hn : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image _ (fun i => h i/x i) hn
  let g (i : Fin r) := if i = k then 1/ell i else 0
  let f i := (1+g i*h i)/x i^2
  obtain ⟨m,_,hf⟩ := Finset.exists_max_image _ f hn
  refine ⟨x,h k/x k,g,f m,⟨hx,hm,fun _ => le_rfl,fun i => hk i (Finset.mem_univ _)⟩,
    ?_,?_,?_,fun i => ⟨hf i (Finset.mem_univ _),Or.inl rfl⟩⟩
  · intro i
    exact ite_nonneg (one_div_pos.mpr (he i)).le le_rfl
  · simp [g,mul_ite,(he k).ne']
  · intro i
    by_cases hi : i = k
    · exact Or.inr (by rw [hi])
    exact Or.inl (by simp [g,hi])

theorem joint_ceiling_sum (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q) (d : ℝ) :
    (∑ i, ell i * (d * (1 + jointWeight s ell i))) = d * floorTotal s ell := by
  rw [floorTotal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [joint_weight_floor hs hl,floorTerm]
  ring

theorem joint_infeasible (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hd : 1 / floorTotal s ell < d) :
    jointValues n s d = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro g ⟨w,hw,_,hf⟩
  exact hd.not_ge ((floor_optimum hn hr hs hl).2 (show d ∈ floorValues n s from ⟨w,hw,hf⟩))

theorem joint_support (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hd : 0 ≤ d) (hu : d ≤ 1 / floorTotal s ell) :
    ∃ x t gamma μ, scalarBudget ell (jointWeight s ell) x d t ∧
      scalarCertificate ell (jointWeight s ell) x gamma d t μ ∧
      IsGreatest (jointValues n s d) ((n:ℝ)^2 / scalarPrice ell x t) := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  have hh := joint_weight_pos hs hl
  have hp := floor_total_pos hn hs hl
  have hb : ∃ x t gamma μ, scalarBudget ell (jointWeight s ell) x d t ∧
      scalarCertificate ell (jointWeight s ell) x gamma d t μ := by
    rcases hu.eq_or_lt with h|h
    · apply joint_ceiling_support hr he hh ((div_pos zero_lt_one hp).trans_eq h.symm)
      rw [joint_ceiling_sum hs hl,h,div_mul_cancel₀ _ hp.ne']
    · apply scalar_crossing hr he hh hd
      rw [joint_ceiling_sum hs hl]
      exact (lt_div_iff₀ hp).mp h
  obtain ⟨x,t,gamma,μ,hx,hc⟩ := hb
  exact ⟨x,t,gamma,μ,hx,hc,joint_certificate hn hr hs hl hd hx hc⟩

theorem joint_row_equality (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hd : 0 ≤ d) (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x gamma d t μ)
    (hv : ∀ j, admissibleRow d v (s j) (ell j) (p j) (b j))
    (hm : ∑ j, p j = 1) (hp : (∑ j, b j) + v = scalarPrice ell x t) :
    v = t ∧ (∀ j, p j = ell j * x j) ∧ (∀ j, b j = ell j / x j) := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  let z (i : Fin r) := p i / ell i
  have hi (i : Fin r) := joint_rescale hd (he i) (floor_basic hs hl i).2.1 (hv i)
  have hz : scalarBudget ell (jointWeight s ell) z d v := by
    refine ⟨fun i => (hi i).1,?_,?_,?_⟩
    · exact (Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (he i).ne').trans hm
    · intro i
      rw [joint_weight_floor hs hl]
      exact (hi i).2.2
    · intro i
      rw [joint_weight_price hs hl]
      exact (hi i).2.1.trans (hv i).2.2.2.2.1
  have hz' : scalarPrice ell z v ≤ scalarPrice ell x t :=
    (add_le_add_left (Finset.sum_le_sum fun j _ => (hi j).2.1) _).trans_eq hp
  obtain ⟨hzx,rfl⟩ := scalar_certificate_unique he
    (fun i => (joint_weight_pos hs hl i).le) hb hz hc hz'
  rw [← hzx]
  refine ⟨rfl,fun j => (mul_div_cancel₀ _ (he j).ne').symm,?_⟩
  rw [← hzx] at hp
  have hu : ∑ j, b j = ∑ j, ell j / z j := add_right_cancel hp
  intro j
  by_contra ha
  have ht : (∑ i, ell i / z i) < ∑ i, b i :=
    Finset.sum_lt_sum (fun i _ => (hi i).2.1)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hi j).2.1 (Ne.symm ha)⟩
  exact ht.ne hu.symm

theorem joint_scale_bound (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hd : 0 ≤ d)
    (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x gamma d t μ) (i : Fin r) :
    x i * (q-1) ≤ d*q ∨ x i * t * (q-1) ≤ 1 := by
  have he (j : Fin r) := (floor_basic hs hl j).1.1
  have hh := joint_weight_pos hs hl
  have ht := (joint_price_pos hr he hh hb).1
  have hq := sub_pos.mpr hl.1
  have hlim (j : Fin r) : jointWeight s ell j * (q-1) ≤ 1 := by
    rw [jointWeight,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr (floor_basic hs hl j).2.1)]
    linarith only [(floor_basic hs hl j).2.2.2]
  have hsupp {k : Fin r} (hg : gamma k ≠ 0) : x k*t*(q-1) ≤ 1 := by
    rw [mul_comm (x k),← (hc.2.2.1 k).resolve_left hg,div_mul_cancel₀ _ (hb.1 k).ne']
    exact hlim k
  rcases (hc.2.2.2 i).2 with h|h
  · left
    rw [h,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlim i]) hd
  right
  by_cases hgi : gamma i = 0
  · have hk : ∃ k, gamma k ≠ 0 := by
      by_contra! ha
      have hf := hc.2.1
      simp [ha] at hf
    obtain ⟨k,hgk⟩ := hk
    rw [hgi,zero_mul,add_zero] at h
    have h₁ : 1 / x k ^ 2 ≤ 1 / x i ^ 2 :=
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg
        (hc.1 k) (hh k).le)) (sq_nonneg _)).trans ((hc.2.2.2 k).1.trans_eq h.symm)
    have h₂ := (one_div_le_one_div (pow_pos (hb.1 k) 2) (pow_pos (hb.1 i) 2)).mp h₁
    have h₃ : x i ≤ x k := by nlinarith only [h₂,hb.1 k,hb.1 i]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ ht.le)
      hq.le).trans (hsupp hgk)
  exact hsupp hgi

def jointDefect (p a b y : ℝ) := p - 2*y*a + y^2*b

theorem joint_defect_square {n r : ℕ} (w : Fin r → Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (y : ℝ) (j : Fin r) :
    jointDefect (probeMass w j) (leverage w H j) (dualMass w H j) y =
      ∑ k, (w j k - y * dualProbe w H j k)^2 := by
  unfold jointDefect probeMass leverage dualMass
  change (∑ k, (w j k)^2) - 2*y*(∑ k, dualProbe w H j k * w j k) +
    y^2*(∑ k, (dualProbe w H j k)^2) = _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem joint_defect_zero {P A B y : ℝ} (hc : A^2 ≤ B*P)
    (hz : jointDefect P A B y = 0) : A = y*B ∧ P = y*A := by
  unfold jointDefect at hz
  have he : A = y*B := by
    have hq : (A-y*B)^2 ≤ 0 := by
      nlinarith only [hc,congrArg (fun t => t*B) hz]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hq (sq_nonneg _)))
  exact ⟨he,by rw [he] at hz ⊢; linarith only [hz]⟩

theorem joint_pullback {B : Fin r → Fin r → ℝ} (hs : ∀ j, 1 ≤ s j)
    (hm : balancedMix s a ell B)
    (hn : ∀ y j, 0 ≤ jointDefect (p j) (a j) (b j) y)
    (hp : ∀ i, mixRow s B p i = ell i * x i)
    (hb : ∀ i, mixRow s B b i = ell i / x i) (hx : ∀ i, 0 < x i)
    (j : Fin r) : ∃ i, jointDefect (p j) (a j) (b j) (x i) = 0 := by
  have hpos (k : Fin r) := zero_lt_one.trans_le (hs k)
  have hj : ∃ i, 0 < B i j := by
    by_contra! hh
    have hu := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hh i)
    rw [hm.2.2.1 j] at hu
    exact (hpos j).not_ge hu
  obtain ⟨i,hi⟩ := hj
  have he : (∑ k, B i k * (jointDefect (p k) (a k) (b k) (x i) / s k)) = 0 := by
    calc
      _ = jointDefect (mixRow s B p i) (mixRow s B a i) (mixRow s B b i) (x i) := by
        unfold jointDefect mixRow
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        have hl : mixRow s B a i = ell i := hm.2.2.2 i
        rw [hp i,hb i,hl,jointDefect]
        rw [sq,mul_assoc (x i) (x i),mul_div_cancel₀ _ (hx i).ne']
        ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hm.1 i k) (div_nonneg (hn (x i) k) (hpos k).le))).mp he j (Finset.mem_univ _)
  exact ⟨i,(div_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hi.ne')).resolve_right
    (hpos j).ne'⟩

theorem joint_no_excess {s a p b y : ℝ} (hs : 0 < s) (hq : 1 < q) (hy : 0 < y)
    (ht : 0 < t) (hv : admissibleRow d t s a p b)
    (he : jointDefect p a b y = 0)
    (hx : y*(q-1) ≤ d*q ∨ y*t*(q-1) ≤ 1) : a ≤ s / q := by
  have hq' := zero_lt_one.trans hq
  rw [le_div_iff₀ hq']
  by_contra! ha
  have ha' := pos_of_mul_pos_left (hs.trans ha) hq'.le
  have hyb := (joint_defect_zero hv.2.2.2.1 he).1
  have hb := pos_of_mul_pos_right (ha'.trans_eq hyb) hy.le
  rcases hx with hx|hx
  · have hf := hv.2.2.2.2.2
    have hd' : d*s ≤ y*(s-a) := by
      apply le_of_mul_le_mul_left _ hb
      rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ hs] at hf
      nlinarith only [hf,congrArg (fun z => z*(s-a)) hyb]
    nlinarith only [mul_le_mul_of_nonneg_right hd' hq'.le,
      mul_le_mul_of_nonneg_right hx hs.le,mul_lt_mul_of_pos_left ha hy]
  · have he' : a ≤ y*t*(s-a) := by
      rw [mul_assoc]
      exact hyb.trans_le (mul_le_mul_of_nonneg_left hv.2.2.2.2.1 hy.le)
    have hu := (pos_of_mul_pos_right (ha'.trans_le he') (mul_pos hy ht).le).le
    nlinarith only [mul_le_mul_of_nonneg_right he' (sub_pos.mpr hq).le,
      mul_le_mul_of_nonneg_right hx hu,ha]

theorem joint_rigidity {w : Fin r → Fin n → ℝ} {H : Fin n → Fin n → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hd : 0 ≤ d) (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x gamma d t μ)
    (hw : blockMass w = 1) (hH : momentInverse w H)
    (hp : protects w s ((n:ℝ)^2 / scalarPrice ell x t)) (hf : directionSafe w s d) :
    (∀ j, leverage w H j = ell j) ∧ (∀ j, probeMass w j = ell j * x j) ∧
      (∀ j, dualMass w H j = ell j / x j) ∧
      ∀ j k, w j k = x j * dualProbe w H j k := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  obtain ⟨ht,hprice⟩ := joint_price_pos hr he (joint_weight_pos hs hl) hb
  have hn' : 0 < (n:ℝ)^2 := by positivity
  have hg := div_pos hn' hprice
  let v := (n:ℝ)^2 / ((n:ℝ)^2 / scalarPrice ell x t) - momentTrace H
  have hv : ∀ j, admissibleRow d v (s j) (leverage w H j) (probeMass w j)
      (dualMass w H j) := joint_row hn hs hg hH hp hf
  have hdv : (∑ i, dualMass w H i) + v = scalarPrice ell x t := by
    rw [attenuation_sum_dual hH]
    unfold v
    field_simp
    ring
  obtain ⟨B,hB⟩ := balance_exists hs
    (fun j => ⟨(hv j).1,attenuation_leverage hH j⟩) (attenuation_sum_leverage hH) hl
  obtain ⟨hvt,hp',hb'⟩ := joint_row_equality hs hl hd hb hc (mix_admissible hs hB hv)
    ((mix_total hs hB _).trans hw) (by rw [mix_total hs hB]; exact hdv)
  have hnq (y : ℝ) (j : Fin r) :
      0 ≤ jointDefect (probeMass w j) (leverage w H j) (dualMass w H j) y := by
    rw [joint_defect_square]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle (j : Fin r) : leverage w H j ≤ ell j := by
    obtain ⟨i,hi⟩ := joint_pullback hs hB hnq hp' hb' hb.1 j
    rw [hl.2.2 j]
    exact le_min (attenuation_leverage hH j) (joint_no_excess (zero_lt_one.trans_le (hs j))
      hl.1 (hb.1 i) ht (hvt ▸ hv j) hi (joint_scale_bound hr hs hl hd hb hc i))
  have ha : leverage w H = ell := by
    funext j
    by_contra hne
    have hu := Finset.sum_lt_sum (fun i _ => hle i)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hle j) hne⟩
    rw [attenuation_sum_leverage hH,hl.2.1] at hu
    exact (lt_irrefl _ hu)
  rw [ha] at hv
  obtain ⟨_,hpm,hbm⟩ := joint_row_equality hs hl hd hb hc hv hw hdv
  refine ⟨congrFun ha,hpm,hbm,?_⟩
  intro j k
  have hz : (∑ i, (w j i - x j * dualProbe w H j i)^2) = 0 := by
    rw [← joint_defect_square,ha,hpm j,hbm j,jointDefect,sq,
      mul_assoc (x j) (x j),mul_div_cancel₀ _ (hb.1 j).ne']
    ring
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz k
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz')

theorem joint_scalar_pooled (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x gamma d t μ) :
    ∀ i j, ell i < 1 → ell j < 1 → x i = x j := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  have hh := joint_weight_pos hs hl
  obtain ⟨u,_,hz,hp⟩ := joint_clip_exists hr he hh hb
  obtain ⟨h,_⟩ := scalar_certificate_unique he (fun i => (hh i).le) hb hz hc hp
  intro i j hi hj
  rw [← h]
  unfold jointClip
  rw [joint_weight_pool hs hl hi,joint_weight_pool hs hl hj]

theorem joint_factor {w : Fin r → Fin n → ℝ} {H : Fin n → Fin n → ℝ}
    (hH : momentInverse w H) (hx : ∀ j, 0 < x j) (hm : ∀ j, probeMass w j = ell j * x j)
    (hr : ∀ j k, w j k = x j * dualProbe w H j k) :
    ∃ v : Fin r → Fin n → ℝ, (∀ i k, momentEntry v i k = testEye n i k) ∧
      (∀ j, probeMass v j = ell j) ∧ w = scaleProbe v x := by
  let v (j : Fin r) (i : Fin n) := w j i / Real.sqrt (x j)
  have hv (j : Fin r) (i k : Fin n) :
      v j i * v j k = dualProbe w H j i * w j k := by
    unfold v
    rw [div_mul_div_comm,← sq,Real.sq_sqrt (hx j).le,div_eq_iff (hx j).ne',
      hr j i]
    ring
  refine ⟨v,?_,?_,?_⟩
  · intro i k
    unfold momentEntry
    simp_rw [hv,dualProbe,← moment_action,hH i]
  · intro j
    change (∑ i, v j i^2) = ell j
    unfold v
    simp_rw [div_pow,Real.sq_sqrt (hx j).le]
    rw [← Finset.sum_div]
    exact (div_eq_iff (hx j).ne').mpr (hm j)
  · funext j i
    exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hx j)).ne').symm

/-- All optimizers of the inverse-trace criterion at a prescribed directional
floor are obtained by scaling a Parseval frame of the clipped lengths. -/
theorem joint_all_designs {w : Fin r → Fin n → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hd : 0 ≤ d) (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x gamma d t μ) :
    blockMass w = 1 ∧ protects w s ((n:ℝ)^2 / scalarPrice ell x t) ∧ directionSafe w s d ↔
      ∃ v : Fin r → Fin n → ℝ, (∀ i k, momentEntry v i k = testEye n i k) ∧
        (∀ j, probeMass v j = ell j) ∧ w = scaleProbe v x := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  have hp := (joint_price_pos hr he (joint_weight_pos hs hl) hb).2
  have hn' : 0 < (n:ℝ)^2 := by positivity
  have hg := div_pos hn' hp
  constructor
  · rintro ⟨hw,hp,hf⟩
    obtain ⟨H,hH⟩ := moment_exists_inverse (attenuation_injective hr hg hp)
    obtain ⟨_,hm,_,h⟩ := joint_rigidity hn hr hs hl hd hb hc hw hH hp hf
    exact joint_factor hH hb.1 hm h
  · rintro ⟨v,hv,hm,rfl⟩
    have hv' := joint_scalar_pooled hr hs hl hb hc
    refine ⟨?_,scale_protects hn hs hl hg hb.1 hv' ?_ hv hm,scale_safe hs hl hd hb.1 ?_ hv hm⟩
    · change ∑ j, probeMass (scaleProbe v x) j = 1
      exact (Finset.sum_congr rfl fun j _ => scale_mass hb.1 hm j).trans hb.2.1
    · intro i
      have hc' : (n:ℝ)^2 / ((n:ℝ)^2 / scalarPrice ell x t) = scalarPrice ell x t := by
        field_simp
      rw [hc',scalarPrice,add_sub_cancel_left]
      exact (joint_weight_price hs hl x t i).mp (hb.2.2.2 i)
    · intro i
      rw [← joint_weight_floor hs hl]
      exact hb.2.2.1 i

end

section
/-! Directional sensitivity of the optimal squared trace score. -/
def cornerRatio (k : ℝ) := (1+k)/k

def cornerLevel {r : ℕ} (ell h : Fin r → ℝ) (k : ℝ) :=
  1 / (∑ i, ell i * max (1+h i) (cornerRatio k * h i))

def cornerSum {r : ℕ} (ell h : Fin r → ℝ) (k θ : ℝ) :=
  ∑ i, ell i * (if k < h i then max 0 (θ^2*h i-1/h i) else 0)

def jointTangent {r : ℕ} (n : ℕ) (s : Fin r → ℝ) (d G β : ℝ) :=
  ∀ e g, 0 ≤ e → 0 < g → g ∈ jointValues n s e → g ≤ G + β*(e-d)

/-- Two distinct global supporting lines at an interior positive optimum. -/
def jointCorner {r : ℕ} (n : ℕ) (s : Fin r → ℝ) (d : ℝ) :=
  0 < d ∧ (∃ e g, d < e ∧ 0 < g ∧ g ∈ jointValues n s e) ∧
    ∃ G β β', 0 < G ∧ IsGreatest (jointValues n s d) G ∧
      jointTangent n s d G β ∧ jointTangent n s d G β' ∧ β ≠ β'

variable {n r : ℕ} {s ell h x gamma z : Fin r → ℝ} {q t μ d v e : ℝ}

/-- Aggregate price of raising the common directional floor. -/
def floorPrice (ell h x gamma : Fin r → ℝ) (μ : ℝ) :=
  ∑ i, ell i * ((μ - (1 + gamma i * h i) / x i ^ 2) * (1 + h i))

def priceSlope (n : ℕ) (L B : ℝ) := -((n:ℝ)^2 * B / L^2)

theorem price_nonneg (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hc : scalarCertificate ell h x gamma d t μ) : 0 ≤ floorPrice ell h x gamma μ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (he i).le
    (mul_nonneg (sub_nonneg.mpr (hc.2.2.2 i).1) (add_pos zero_lt_one (hh i)).le)

theorem price_weighted (he : ∀ i, 0 < ell i) (hz : scalarBudget ell h z e v)
    (hc : scalarCertificate ell h x gamma d t μ) :
    (∑ i, ell i * ((1 + gamma i * h i) / z i)) ≤ scalarPrice ell z v := by
  have hu (i : Fin r) :
      ell i * ((1 + gamma i * h i) / z i) ≤ ell i / z i + ell i * gamma i * v := by
    rw [show ell i * ((1 + gamma i * h i) / z i) =
      ell i / z i + ell i * gamma i * (h i / z i) by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz.2.2.2 i)
      (mul_nonneg (he i).le (hc.1 i)))
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i
  rwa [Finset.sum_add_distrib,← Finset.sum_mul,hc.2.1,one_mul] at ht

theorem price_exact (_hb : scalarBudget ell h x d t)
    (hc : scalarCertificate ell h x gamma d t μ) :
    (∑ i, ell i * ((1 + gamma i * h i) / x i)) = scalarPrice ell x t := by
  have he (i : Fin r) : ell i * ((1 + gamma i * h i) / x i) =
      ell i / x i + ell i * gamma i * t := by
    rcases hc.2.2.1 i with h|h
    · rw [h]
      ring
    rw [← h]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hc.2.1,one_mul]
  rfl

theorem floor_price_identity (hb : scalarBudget ell h x d t)
    (hc : scalarCertificate ell h x gamma d t μ) :
    d * floorPrice ell h x gamma μ + scalarPrice ell x t = μ := by
  rw [← price_exact hb hc,floorPrice,Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ = ∑ i, μ * (ell i * x i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn := (hb.1 i).ne'
      rcases (hc.2.2.2 i).2 with hf|hf
      · rw [show ∀ (e a b : ℝ), d * (e * (a * b)) = e * a * (d*b) from by intros; ring,← hf]
        field_simp
        ring
      rw [hf,sub_self,← hf]
      field_simp
      ring
    _ = μ := by rw [← Finset.mul_sum,hb.2.1,mul_one]

theorem price_ceiling (he : ∀ i, 0 < ell i)
    (hz : scalarBudget ell h z e v)
    (hc : scalarCertificate ell h x gamma d t μ) :
    (∑ i, ell i * ((1+gamma i*h i)*z i/x i^2)) ≤ μ - e*floorPrice ell h x gamma μ := by
  rw [le_sub_iff_add_le,floorPrice,Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i, μ * (ell i * z i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hf := mul_le_mul_of_nonneg_left (hz.2.2.1 i)
        (mul_nonneg (he i).le (sub_nonneg.mpr (hc.2.2.2 i).1))
      rw [mul_div_right_comm]
      linarith only [hf]
    _ = μ := by rw [← Finset.mul_sum,hz.2.1,mul_one]

theorem price_square (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : scalarBudget ell h x d t) (hz : scalarBudget ell h z e v)
    (hc : scalarCertificate ell h x gamma d t μ) (a : ℝ) :
    2*a*scalarPrice ell x t ≤ μ - e*floorPrice ell h x gamma μ + a^2*scalarPrice ell z v := by
  rw [← price_exact hb hc,Finset.mul_sum]
  apply le_trans _ (add_le_add (price_ceiling he hz hc)
    (mul_le_mul_of_nonneg_left (price_weighted he hz hc) (sq_nonneg a)))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hp := (hb.1 i).ne'
  have hq := (hz.1 i).ne'
  have hu := mul_nonneg (he i).le (mul_nonneg (add_nonneg zero_le_one
    (mul_nonneg (hc.1 i) (hh i).le))
    (div_nonneg (sq_nonneg (z i - a*x i)) (mul_nonneg (hz.1 i).le (sq_nonneg (x i)))))
  rw [← sub_nonneg]
  convert hu using 1
  field_simp
  ring

theorem price_line {N L M B d e μ : ℝ} (hl : 0 < L) (hm : 0 < M) (hn : 0 < N)
    (hid : d*B+L=μ) (hq : 2*(L/M)*L ≤ μ-e*B+(L/M)^2*M) :
    N/M ≤ N/L + -(N*B/L^2)*(e-d) := by
  have hw : L^2 ≤ M*(L-B*(e-d)) := by
    rw [← hid] at hq
    field_simp at hq
    linarith only [hq]
  field_simp
  linarith only [hw]

theorem joint_tangent (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hb : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x gamma d t μ) :
    jointTangent n s d ((n:ℝ)^2 / scalarPrice ell x t)
      (priceSlope n (scalarPrice ell x t) (floorPrice ell (jointWeight s ell) x gamma μ)) := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  have hh := joint_weight_pos hs hl
  have hp := (joint_price_pos hr he hh hb).2
  intro e g hd hg hv
  obtain ⟨z,v,hz,hm⟩ := (joint_scalar_iff hn hr hs hl hg hd).mp hv
  have hz' := (joint_price_pos hr he hh hz).2
  have hn' : 0 < (n:ℝ)^2 := by positivity
  have ha : g ≤ (n:ℝ)^2 / scalarPrice ell z v := by
    rw [le_div_iff₀ hz',mul_comm]
    exact (le_div_iff₀ hg).mp hm
  exact ha.trans (price_line hp hz' hn' (floor_price_identity hb hc)
    (price_square he hh hb hz hc _))

theorem joint_concavity {G U V a b c α β : ℝ}
    (ht : ∃ γ, U ≤ G + γ*(a-c) ∧ V ≤ G + γ*(b-c))
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hw : α+β=1) (hp : α*a+β*b=c) :
    α*U+β*V ≤ G := by
  obtain ⟨γ,h₀,h₁⟩ := ht
  calc
    _ ≤ α*(G+γ*(a-c))+β*(G+γ*(b-c)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ hb)
    _ = (α+β)*G + γ*(α*a+β*b-(α+β)*c) := by ring
    _ = G := by rw [hp,hw]; ring

theorem joint_concave {α β a b G U V : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hw : α + β = 1)
    (ha' : 0 ≤ a) (hb' : 0 ≤ b) (hU : 0 < U) (hV : 0 < V)
    (hu : U ∈ jointValues n s a) (hv : V ∈ jointValues n s b)
    (hg : IsGreatest (jointValues n s (α*a+β*b)) G) :
    α*U+β*V ≤ G := by
  have hd := add_nonneg (mul_nonneg ha ha') (mul_nonneg hb hb')
  have hlim : α*a+β*b ≤ 1/floorTotal s ell := by
    obtain ⟨w,hwm,_,hf⟩ := hg.1
    exact (floor_optimum hn hr hs hl).2 ⟨w,hwm,hf⟩
  obtain ⟨x,t,g,μ,hx,hc,hg'⟩ := joint_support hn hr hs hl hd hlim
  rw [hg.unique hg']
  have ht := joint_tangent hn hr hs hl hx hc
  exact joint_concavity ⟨_,ht a U ha' hU hu,ht b V hb' hV hv⟩ ha hb hw rfl

end

section
/-! At an attained threshold, two distinct multipliers can certify one allocation. -/

section ThresholdSupport

variable {r : ℕ} {ell h : Fin r → ℝ} {k θ : ℝ}

def thresholdWeak {r : ℕ} (ell h : Fin r → ℝ) (k z : ℝ) :=
  ∑ i, ell i * (if k ≤ h i then max 0 (z ^ 2 * h i - 1 / h i) else 0)

theorem threshold_level_pos (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hi : ∃ i, h i = k) : 0 < cornerLevel ell h k := by
  obtain ⟨j,_⟩ := hi
  exact div_pos zero_lt_one (Finset.sum_pos
    (fun i _ => mul_pos (he i) (lt_max_of_lt_left (add_pos zero_lt_one (hh i))))
    ⟨j, Finset.mem_univ _⟩)

theorem threshold_ratio_order {d a : ℝ} (hk : 0 < k) (hd : 0 < d) :
    (d * (1 + a) < cornerRatio k * d * a ↔ k < a) ∧
    (d * (1 + a) ≤ cornerRatio k * d * a ↔ k ≤ a) := by
  rw [show cornerRatio k * d * a = d * ((1 + k) * a / k) from by unfold cornerRatio; ring,
    mul_lt_mul_iff_right₀ hd, mul_le_mul_iff_right₀ hd, lt_div_iff₀ hk, le_div_iff₀ hk]
  constructor <;> constructor <;> intro ht <;> linarith only [ht]

theorem threshold_capacity {a y z : ℝ} (ha : 0 < a) (hy : 0 < y) (hz : 0 < z) :
    scalarCapacity a y (y / z) = max 0 (z ^ 2 * a - 1 / a) := by
  have hc := capacity_cancel a z (div_pos hy hz)
  rw [mul_div_cancel₀ y hz.ne'] at hc
  rw [hc]
  congr 1
  field_simp

theorem threshold_component (w a : ℝ) (p : Prop) [Decidable p] :
    Continuous fun z : ℝ => w * (if p then max 0 (z ^ 2 * a - 1 / a) else 0) := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
    fun_prop
  · simp only [ite_eq_right hp]
    exact continuous_const

theorem threshold_continuous (ell h : Fin r → ℝ) (k : ℝ) :
    Continuous (cornerSum ell h k) ∧ Continuous (thresholdWeak ell h k) := by
  constructor
  · exact continuous_finsetSum _ fun i _ => threshold_component (ell i) (h i) (k < h i)
  · exact continuous_finsetSum _ fun i _ => threshold_component (ell i) (h i) (k ≤ h i)

theorem threshold_monotone (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (k : ℝ) :
    MonotoneOn (cornerSum ell h k) (Set.Ici 0) := by
  intro a ha b _ hab
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (he i).le
  split
  · exact max_le_max le_rfl (sub_le_sub
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (hh i).le) le_rfl)
  · exact le_rfl

/-- A tied row contributes strictly to the weak sum above the reciprocal threshold. -/
theorem threshold_gap (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hi : ∃ i, h i = k) (ht : 1 / k < θ) :
    cornerSum ell h k θ < thresholdWeak ell h k θ := by
  obtain ⟨j,hj⟩ := hi
  have hk : 0 < k := (hh j).trans_eq hj
  apply Finset.sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (he i).le
    by_cases hki : k < h i
    · simp [hki, hki.le]
    · rw [ite_eq_right hki]
      exact ite_nonneg (le_max_left _ _) le_rfl
  · refine ⟨j,Finset.mem_univ _,?_⟩
    rw [hj, ite_eq_right (lt_irrefl k), ite_eq_left (le_refl k)]
    apply mul_lt_mul_of_pos_left _ (he j)
    apply lt_max_of_lt_right
    apply sub_pos.mpr
    have hu := (div_lt_iff₀ hk).mp ht
    rw [div_lt_iff₀ hk]
    nlinarith only [show 1 < (θ * k) ^ 2 by nlinarith only [hu]]

theorem threshold_large (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hj : ∃ j, k < h j) : ∃ T, 0 < T ∧ 1 < cornerSum ell h k T := by
  obtain ⟨j,hj⟩ := hj
  have hr : 0 < r := (Nat.zero_le j.val).trans_lt j.isLt
  obtain ⟨T,hT,hcap⟩ := capacity_large_parameter hr he hh
    (u := fun _ => 1) (fun _ => zero_lt_one)
  have hc := threshold_capacity (hh j) (mul_pos hT zero_lt_one) hT
  rw [show T * 1 / T = 1 from by rw [mul_one, div_self hT.ne']] at hc
  have hv : 1 < ell j * (if k < h j then max 0 (T ^ 2 * h j - 1 / h j) else 0) := by
    rw [ite_eq_left hj,← hc]
    exact (hcap j).2
  refine ⟨T,hT,hv.trans_le ?_⟩
  exact Finset.single_le_sum
    (f := fun i => ell i * (if k < h i then max 0 (T ^ 2 * h i - 1 / h i) else 0))
    (fun i _ => mul_nonneg (he i).le (ite_nonneg (le_max_left _ _) le_rfl))
    (Finset.mem_univ _)

/-- One point where the strict sum equals one, and an earlier point
where the weak sum has already reached one. -/
theorem threshold_pair (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hi : ∃ i, h i = k) (hj : ∃ j, k < h j) (hθ : 1/k ≤ θ)
    (hs : cornerSum ell h k θ < 1) :
    ∃ a b : ℝ, θ ≤ a ∧ a < b ∧ cornerSum ell h k a ≤ 1 ∧
      1 ≤ thresholdWeak ell h k a ∧ cornerSum ell h k b = 1 ∧
      1 < thresholdWeak ell h k b := by
  have hk : 0 < k := by obtain ⟨i,hi⟩ := hi; exact (hh i).trans_eq hi
  have ht := (div_pos zero_lt_one hk).trans_le hθ
  obtain ⟨T,hT,hbig⟩ := threshold_large he hh hj
  obtain ⟨hcs,hcw⟩ := threshold_continuous ell h k
  have hmono := threshold_monotone he hh k
  have htT : θ ≤ T := le_of_not_gt fun h => (hs.trans hbig).not_ge (hmono hT.le ht.le h.le)
  obtain ⟨b,⟨htb,_⟩,hb⟩ := intermediate_value_Icc htT hcs.continuousOn
    (show (1:ℝ) ∈ Set.Icc (cornerSum ell h k θ) (cornerSum ell h k T) from ⟨hs.le,hbig.le⟩)
  have ht' : θ < b := htb.lt_of_ne fun h => hs.ne (h.symm ▸ hb)
  have hw : 1 < thresholdWeak ell h k b :=
    hb.symm.trans_lt (threshold_gap he hh hi (hθ.trans_lt ht'))
  rcases le_or_gt 1 (thresholdWeak ell h k θ) with hw0|hw0
  · exact ⟨θ,b,le_rfl,ht',hs.le,hw0,hb,hw⟩
  obtain ⟨a,⟨hta,hab⟩,ha⟩ := intermediate_value_Icc htb hcw.continuousOn
    (show (1:ℝ) ∈ Set.Icc (thresholdWeak ell h k θ) (thresholdWeak ell h k b)
      from ⟨hw0.le,hw.le⟩)
  have hab' : a < b := hab.lt_of_ne fun h => hw.ne' (h ▸ ha)
  refine ⟨a,b,hta,hab',?_,ha.ge,hb,hw⟩
  exact (hmono (ht.le.trans hta) (ht.le.trans htb) hab).trans_eq hb

/-- Once the baseline falls below every floor, changing it affects only the capacities. -/
theorem threshold_row {d a z : ℝ} (hk : 0 < k) (hd : 0 < d) (ha : 0 < a) (hz : 0 < z)
    (hf : cornerRatio k ≤ z * (1 + a)) :
    let y := cornerRatio k * d
    d * max (1 + a) (cornerRatio k * a) = max (y / z) (max (y * a) (d * (1 + a))) ∧
    scalarStrictCap a d y (y / z) = (if k < a then max 0 (z ^ 2 * a - 1 / a) else 0) ∧
    scalarWeakCap a d y (y / z) = (if k ≤ a then max 0 (z ^ 2 * a - 1 / a) else 0) := by
  have hy : 0 < cornerRatio k * d :=
    mul_pos (div_pos (add_pos zero_lt_one hk) hk) hd
  have hl : cornerRatio k * d / z ≤ d * (1 + a) := by
    rw [div_le_iff₀ hz]
    exact (mul_le_mul_of_nonneg_right hf hd.le).trans_eq (by ring)
  dsimp only
  constructor
  · rw [max_eq_right (le_max_of_le_right hl),mul_max_of_nonneg _ _ hd.le,max_comm]
    rw [show d * (cornerRatio k * a) = cornerRatio k * d * a by ring]
  · obtain ⟨h₁,h₂⟩ := threshold_ratio_order (a := a) hk hd
    simp only [scalarStrictCap, scalarWeakCap, h₁, h₂, threshold_capacity ha hy hz, and_self]

theorem threshold_unit (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hi : ∃ i, h i = k) :
    (∑ i, ell i * (cornerLevel ell h k * max (1 + h i) (cornerRatio k * h i))) = 1 := by
  let D := ∑ i, ell i * max (1 + h i) (cornerRatio k * h i)
  have hp : 0 < D := one_div_pos.mp (threshold_level_pos he hh hi)
  calc
    _ = cornerLevel ell h k * D := by
      unfold D
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 := div_mul_cancel₀ 1 hp.ne'

/-- Two distinct scalar multipliers certify the same scales and surcharge. -/
theorem threshold_support (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hi : ∃ i, h i = k) (hj : ∃ j, k < h j) (hθ : 1/k ≤ θ)
    (hf : ∀ i, cornerRatio k ≤ θ * (1 + h i)) (hs : cornerSum ell h k θ < 1) :
    ∃ x t g g' μ μ', scalarBudget ell h x (cornerLevel ell h k) t ∧
      scalarCertificate ell h x g (cornerLevel ell h k) t μ ∧
      scalarCertificate ell h x g' (cornerLevel ell h k) t μ' ∧ μ ≠ μ' := by
  let d := cornerLevel ell h k
  let y := cornerRatio k * d
  let x (i : Fin r) := d * max (1 + h i) (cornerRatio k * h i)
  have hk : 0 < k := by obtain ⟨i,hi⟩ := hi; exact (hh i).trans_eq hi
  have hd : 0 < d := threshold_level_pos he hh hi
  have hy : 0 < y := mul_pos (div_pos (add_pos zero_lt_one hk) hk) hd
  have ht := (div_pos zero_lt_one hk).trans_le hθ
  have support (z : ℝ) (hz : θ ≤ z) (hl : cornerSum ell h k z ≤ 1)
      (hw : 1 ≤ thresholdWeak ell h k z) :
      scalarBudget ell h x d (1 / y) ∧
      ∃ g, scalarCertificate ell h x g d (1 / y) (1 / (y / z) ^ 2) := by
    have hz' := ht.trans_le hz
    have hrow (i : Fin r) := threshold_row hk hd (hh i) hz'
      ((hf i).trans (mul_le_mul_of_nonneg_right hz (add_pos zero_lt_one (hh i)).le))
    refine scalar_certificate_clip hh (div_pos hy hz') hy (fun i => (hrow i).1)
      (threshold_unit he hh hi) (le_trans (le_of_eq ?_) hl) (le_trans hw (le_of_eq ?_))
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (ell i * ·) (hrow i).2.1
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (ell i * ·) (hrow i).2.2.symm
  obtain ⟨a,b,ha,hab,hsa,hwa,hsb,hwb⟩ := threshold_pair he hh hi hj hθ hs
  obtain ⟨hx,g,hg⟩ := support a ha hsa hwa
  obtain ⟨_,g',hg'⟩ := support b (ha.trans hab.le) hsb.le hwb.le
  refine ⟨x,1/y,g,g',_,_,hx,hg,hg',?_⟩
  have ha' := ht.trans_le ha
  have hdiv := div_lt_div_of_pos_left hy ha' hab
  have hb' := div_pos hy (ha'.trans hab)
  have hsq := pow_lt_pow_left₀ hdiv hb'.le (by decide : (2:ℕ) ≠ 0)
  exact (div_lt_div_of_pos_left zero_lt_one (pow_pos hb' 2) hsq).ne

end ThresholdSupport

end

section
variable {n r : ℕ} {s ell h x g g' : Fin r → ℝ} {q k l θ t d μ μ' : ℝ}

theorem corner_level_strict (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hk : 0 < k) (hkl : k < l) (hj : ∃ j, l < h j) :
    cornerLevel ell h k < cornerLevel ell h l := by
  obtain ⟨j,hj⟩ := hj
  have hl := hk.trans hkl
  have hm : cornerRatio l < cornerRatio k := by
    rw [cornerRatio,cornerRatio,div_lt_div_iff₀ hl hk]
    linarith only [hkl]
  have hr : 1 + h j < cornerRatio l * h j := by
    rw [cornerRatio,div_mul_eq_mul_div,lt_div_iff₀ hl]
    linarith only [hj]
  unfold cornerLevel
  apply one_div_lt_one_div_of_lt
  · exact Finset.sum_pos (fun i _ => mul_pos (he i)
      (lt_max_of_lt_left (add_pos zero_lt_one (hh i)))) ⟨j,Finset.mem_univ _⟩
  · refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (mul_le_mul_of_nonneg_right hm.le (hh i).le)) (he i).le)
      ⟨j,Finset.mem_univ _,?_⟩
    rw [max_eq_right hr.le]
    exact mul_lt_mul_of_pos_left (lt_max_of_lt_right (mul_lt_mul_of_pos_right hm (hh j))) (he j)

theorem corner_is_interior (hn : 0 < n) (hs : ∀ i, 1 ≤ s i)
    (hl : floorLevel n s ell q) (hw : jointWeight s ell = h)
    (hk : 0 < k) (hj : ∃ j, k < h j) : cornerLevel ell h k < 1 / floorTotal s ell := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  obtain ⟨j,hj⟩ := hj
  have hu : 1+h j < cornerRatio k*h j := by
    rw [cornerRatio,div_mul_eq_mul_div,lt_div_iff₀ hk]
    linarith only [hj]
  apply one_div_lt_one_div_of_lt (floor_total_pos hn hs hl)
  have ha := joint_ceiling_sum hs hl 1
  simp only [hw,one_mul] at ha
  rw [← ha]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
    (le_max_left _ _) (he i).le) ⟨j,Finset.mem_univ _,
    mul_lt_mul_of_pos_left (lt_max_of_lt_right hu) (he j)⟩

theorem corner_two_lines (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hd : 0 < d) (hu : d < 1 / floorTotal s ell)
    (hx : scalarBudget ell (jointWeight s ell) x d t)
    (hc : scalarCertificate ell (jointWeight s ell) x g d t μ)
    (hc' : scalarCertificate ell (jointWeight s ell) x g' d t μ') (hm : μ ≠ μ') :
    jointCorner n s d := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  have hw := joint_weight_pos hs hl
  have hn' : 0 < (n:ℝ)^2 := by positivity
  have hp := (joint_price_pos hr he hw hx).2
  obtain ⟨z,v,_,_,hz,_,ht⟩ := joint_support hn hr hs hl (hd.trans hu).le le_rfl
  refine ⟨hd,⟨_,_,hu,div_pos hn' (joint_price_pos hr he hw hz).2,ht.1⟩,_,_,_,
    div_pos hn' hp,joint_certificate hn hr hs hl hd.le hx hc,
    joint_tangent hn hr hs hl hx hc,joint_tangent hn hr hs hl hx hc',?_⟩
  intro hsame
  unfold priceSlope at hsame
  have ha := mul_left_cancel₀ hn'.ne' ((div_left_inj₀ (pow_pos hp 2).ne').mp (neg_injective hsame))
  exact hm ((floor_price_identity hx hc).symm.trans (by rw [ha]; exact floor_price_identity hx hc'))

theorem joint_corner_criterion (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ i, 1 ≤ s i) (hl : floorLevel n s ell q) (hw : jointWeight s ell = h)
    (hi : ∃ i, h i = k) (hj : ∃ j, k < h j) (hθ : 1/k ≤ θ)
    (hf : ∀ i, cornerRatio k ≤ θ*(1+h i)) (hc : cornerSum ell h k θ < 1) :
    jointCorner n s (cornerLevel ell h k) := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  have hh : ∀ i, 0 < h i := hw ▸ joint_weight_pos hs hl
  have hk : 0 < k := by obtain ⟨i,hi⟩ := hi; exact (hh i).trans_eq hi
  have hd := threshold_level_pos he hh hi
  have hu := corner_is_interior hn hs hl hw hk hj
  obtain ⟨x,t,g,g',μ,μ',hx,hg,hg',hm⟩ := threshold_support he hh hi hj hθ hf hc
  subst h
  exact corner_two_lines hn hr hs hl hd hu hx hg hg' hm

end

section

/-! Many distinct interior corners under a common energy budget. -/

section ManyCorners

variable {n r : ℕ} {s ell h : Fin r → ℝ} {q k : ℝ}

/-- At the trial parameter each row spends at most its mass divided by twice
the total mass. The estimate includes rows tied at the cutoff. -/
theorem many_capacity (hn : 0 < n) (he : ∀ i, 0 < ell i)
    (hsum : ∑ i, ell i = (n:ℝ))
    (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ)) (k : ℝ) :
    cornerSum ell h k (1 / (4 * (n:ℝ))) ≤ 1 / 2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  let θ := 1 / (4 * (n:ℝ))
  have hu : 0 ≤ θ^2 * (8 * (n:ℝ)) := by positivity
  have hrow (i : Fin r) :
      (if k < h i then max 0 (θ^2 * h i - 1 / h i) else 0) ≤ θ^2 * (8 * (n:ℝ)) := by
    split
    · have hp : 0 < h i := lt_of_lt_of_le (by positivity) (hb i).1
      exact max_le hu ((sub_le_self _ (one_div_pos.mpr hp).le).trans
        (mul_le_mul_of_nonneg_left (hb i).2 (sq_nonneg θ)))
    exact hu
  calc
    cornerSum ell h k θ ≤ ∑ i, ell i * (θ^2 * (8 * (n:ℝ))) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (he i).le
    _ = 1 / 2 := by
      rw [← Finset.sum_mul,hsum]
      dsimp [θ]
      field_simp
      ring

theorem many_ratio (hn : 0 < n) (hk : 4 * (n:ℝ) ≤ k)
    {y : ℝ} (hy : 4 * (n:ℝ) ≤ y) :
    1 / k ≤ 1 / (4 * (n:ℝ)) ∧ cornerRatio k ≤ 1 / (4 * (n:ℝ)) * (1 + y) := by
  have hc : 0 < 4 * (n:ℝ) := by positivity
  have ht := one_div_le_one_div_of_le hc hk
  refine ⟨ht,?_⟩
  have he : cornerRatio k = 1 + 1 / k := by
    rw [cornerRatio,add_div,div_self (hc.trans_le hk).ne',add_comm]
  have hlow : 1 ≤ 1 / (4 * (n:ℝ)) * y := by
    rw [div_mul_eq_mul_div,one_mul,one_le_div hc]
    exact hy
  rw [he,mul_add,mul_one]
  linarith only [ht,hlow]

def manyStrength (h : Fin r → ℝ) (i : Fin r) := 1 + 1 / h i

theorem many_square_profile {h : Fin n → ℝ} (hn : 0 < n)
    (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ)) :
    (∀ i, 1 ≤ manyStrength h i) ∧
    floorLevel n (manyStrength h) (fun _ => 1) (1 + 1 / (8 * (n:ℝ))) ∧
    jointWeight (manyStrength h) (fun _ => 1) = h := by
  have hp (i : Fin n) : 0 < h i := lt_of_lt_of_le (by positivity) (hb i).1
  have hq : 0 < 1 / (8 * (n:ℝ)) := by positivity
  refine ⟨fun i => le_add_of_nonneg_right (one_div_pos.mpr (hp i)).le,
    ⟨lt_add_of_pos_right 1 hq,by simp,?_⟩,?_⟩
  · intro i
    apply (min_eq_left _).symm
    rw [one_le_div (add_pos zero_lt_one hq)]
    exact add_le_add_right (one_div_le_one_div_of_le (hp i) (hb i).2) _
  · funext i
    simp [jointWeight,manyStrength,one_div]

def manyWeights (n : ℕ) (i : Fin n) := 4 * (n:ℝ) + i.val

theorem many_weights_bound (n : ℕ) (i : Fin n) :
    4 * (n:ℝ) ≤ manyWeights n i ∧ manyWeights n i ≤ 8 * (n:ℝ) := by
  have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  unfold manyWeights
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem many_weights_strict (n : ℕ) : StrictMono (manyWeights n) := by
  intro i j hij
  have hval : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  exact add_lt_add_right hval _

theorem many_nonmaximal {h : Fin n → ℝ} (hn : 0 < n) (hinj : Function.Injective h) :
    ∃ p : Fin (n-1) → Fin n, Function.Injective p ∧ ∀ i, ∃ j, h (p i) < h j := by
  cases n with
  | zero => exact False.elim ((lt_irrefl _) hn)
  | succ m =>
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ h ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    refine ⟨k.succAbove,Fin.succAbove_right_injective,fun i => ⟨k,?_⟩⟩
    exact (hk _ (Finset.mem_univ _)).lt_of_ne (fun e => Fin.succAbove_ne k i (hinj e))

theorem many_enumerate {h : Fin n → ℝ} (hn : 0 < n) (hinj : Function.Injective h)
    {f : ℝ → ℝ} {P : ℝ → Prop}
    (hcorner : ∀ i, (∃ j, h i < h j) → P (f (h i)))
    (hlt : ∀ i j, h i < h j → (∃ k, h j < h k) → f (h i) < f (h j)) :
    ∃ levels : Fin (n-1) → ℝ, Function.Injective levels ∧ ∀ i, P (levels i) := by
  obtain ⟨p,hp,hbelow⟩ := many_nonmaximal hn hinj
  refine ⟨fun i => f (h (p i)),?_,fun i => hcorner _ (hbelow i)⟩
  intro i j he
  apply hp
  apply hinj
  rcases lt_trichotomy (h (p i)) (h (p j)) with hlt'|he'|hgt'
  · exact False.elim ((hlt _ _ hlt' (hbelow j)).ne he)
  · exact he'
  · exact False.elim ((hlt _ _ hgt' (hbelow i)).ne he.symm)

theorem many_large_corner (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ i, 1 ≤ s i) (hl : floorLevel n s ell q) (hw : jointWeight s ell = h)
    (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ))
    (i : Fin r) (hj : ∃ j, h i < h j) :
    jointCorner n s (cornerLevel ell h (h i)) := by
  have hθ := (many_ratio hn (hb i).1 (hb i).1).1
  exact joint_corner_criterion hn hr hs hl hw ⟨i,rfl⟩ hj hθ
    (fun j => (many_ratio hn (hb i).1 (hb j).1).2)
    ((many_capacity hn (fun j => (floor_basic hs hl j).1.1) hl.2.1 hb (h i)).trans_lt (by norm_num))

theorem many_square_corners {h : Fin n → ℝ} (hn : 0 < n)
    (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ)) (hinj : Function.Injective h) :
    ∃ levels : Fin (n-1) → ℝ, Function.Injective levels ∧
      ∀ i, jointCorner n (manyStrength h) (levels i) := by
  obtain ⟨hs,hl,hw⟩ := many_square_profile hn hb
  have hp (i : Fin n) : 0 < h i := lt_of_lt_of_le (by positivity) (hb i).1
  exact many_enumerate hn hinj (f:=cornerLevel (fun _ => 1) h)
    (many_large_corner hn hn hs hl hw hb)
    (fun i _ hij hj => corner_level_strict (fun _ => zero_lt_one) hp (hp i) hij hj)

theorem many_ramp (n i : ℕ) :
    (∑ j ∈ Finset.range n, max 0 ((j:ℝ) - i)) =
      max 0 ((n:ℝ) - i) * (max 0 ((n:ℝ) - i) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    rcases le_or_gt i n with h|h
    · have hi : (i:ℝ) ≤ n := by exact_mod_cast h
      have hi' : (i:ℝ) ≤ (↑(n+1) : ℝ) := by exact_mod_cast h.trans (Nat.le_succ n)
      rw [max_eq_right (sub_nonneg.mpr hi),max_eq_right (sub_nonneg.mpr hi'),Nat.cast_succ]
      ring
    · have hi : (n:ℝ) ≤ i := by exact_mod_cast h.le
      have hi' : (↑(n+1) : ℝ) ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      rw [max_eq_left (sub_nonpos.mpr hi),max_eq_left (sub_nonpos.mpr hi')]
      ring

theorem many_ramp_sum (n i : ℕ) (hi : i ≤ n) :
    (∑ j : Fin n, max 0 ((j.val:ℝ) - i)) = ((n:ℝ) - i) * ((n:ℝ) - i - 1) / 2 := by
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  rw [Fin.sum_univ_eq_sum_range (fun j => max 0 ((j:ℝ) - i)),many_ramp,
    max_eq_right (sub_nonneg.mpr hi')]

theorem many_term (n : ℕ) (i j : Fin n) :
    max (1 + manyWeights n j) (cornerRatio (manyWeights n i) * manyWeights n j) =
    (1 + 4 * (n:ℝ)) + j.val + max 0 ((j.val:ℝ) - i.val) / (4 * (n:ℝ) + i.val) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hp : 0 < 4 * (n:ℝ) + i.val := by positivity
  have he : cornerRatio (manyWeights n i) * manyWeights n j =
      1 + manyWeights n j + ((j.val:ℝ) - i.val) / (4 * (n:ℝ) + i.val) := by
    unfold cornerRatio manyWeights
    field_simp
    ring
  rw [he]
  rcases le_total (j.val:ℝ) i.val with h|h
  · rw [max_eq_left (add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)),
      max_eq_left (sub_nonpos.mpr h)]
    unfold manyWeights
    ring
  · rw [max_eq_right (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) hp.le)),
      max_eq_right (sub_nonneg.mpr h)]
    unfold manyWeights
    ring

def manyLevel (n i : ℕ) :=
  1 / ((n:ℝ) * (9 * n + 1) / 2 + ((n:ℝ) - i) * ((n:ℝ) - i - 1) / (2 * (4 * n + i)))

theorem many_level_formula (n : ℕ) (i : Fin n) :
    cornerLevel (fun _ => 1) (manyWeights n) (manyWeights n i) = manyLevel n i.val := by
  have hsum : ∑ j : Fin n, (j.val:ℝ) = (n:ℝ) * (n - 1) / 2 := by
    simpa [fun j : Fin n => max_eq_right (show 0 ≤ (j.val:ℝ) by positivity)]
      using many_ramp_sum n 0 (Nat.zero_le _)
  unfold cornerLevel manyLevel
  simp_rw [one_mul,many_term,Finset.sum_add_distrib,← Finset.sum_div,
    many_ramp_sum n i.val i.isLt.le,hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  field_simp
  ring

/-- The explicit family has a strictly increasing sequence of n−1 interior
corner levels. The channel indexed by n−1 attains the endpoint instead. -/
theorem many_explicit (hn : 2 ≤ n) :
    StrictMono (fun i : Fin (n-1) => manyLevel n i.val) ∧
    ∀ i : Fin (n-1), jointCorner n (manyStrength (manyWeights n)) (manyLevel n i.val) := by
  cases n with
  | zero => omega
  | succ m =>
    have hn' : 0 < m + 1 := Nat.succ_pos _
    have hp (i : Fin (m+1)) : 0 < manyWeights (m+1) i :=
      lt_of_lt_of_le (by positivity) (many_weights_bound _ i).1
    have hlt (i : Fin m) : ∃ j, manyWeights (m+1) i.castSucc < manyWeights (m+1) j :=
      ⟨Fin.last m,many_weights_strict _ (Fin.castSucc_lt_last i)⟩
    have he (i : Fin m) : manyLevel (m+1) i.val =
        cornerLevel (fun _ => 1) (manyWeights (m+1)) (manyWeights (m+1) i.castSucc) :=
      (many_level_formula _ i.castSucc).symm
    obtain ⟨hs,hl,hw⟩ := many_square_profile hn' (many_weights_bound _)
    constructor
    · intro i j hij
      change manyLevel (m+1) i.val < manyLevel (m+1) j.val
      rw [he i,he j]
      exact corner_level_strict (fun _ => zero_lt_one) hp (hp _)
        (many_weights_strict _ (Fin.castSucc_lt_castSucc_iff.mpr hij)) (hlt j)
    · intro i
      rw [he i]
      exact many_large_corner hn' hn' hs hl hw (many_weights_bound _) _ (hlt i)

/-- For each proposed finite bound there is a square design exceeding it. -/
theorem many_unbounded (m : ℕ) :
    ∃ (n : ℕ) (s : Fin n → ℝ) (levels : Fin (m+1) → ℝ),
      (∀ i, 1 ≤ s i) ∧ StrictMono levels ∧ ∀ i, jointCorner n s (levels i) := by
  refine ⟨m+2,manyStrength (manyWeights (m+2)),fun i => manyLevel (m+2) i.val,?_,?_⟩
  · exact (many_square_profile (Nat.succ_pos _) (many_weights_bound _)).1
  exact many_explicit (n:=m+2) (by omega)

end ManyCorners

end

section
/-! Characterization of nonunique supporting multipliers at an interior budget. -/

section SupportConverse

variable {r : ℕ} {ell h x g g' : Fin r → ℝ} {d t μ μ' : ℝ}

theorem threshold_free (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    (hx : scalarBudget ell h x d t) : ∃ i, d * (1 + h i) < x i := by
  by_contra! hn
  have hsum : (∑ i, ell i * (d * (1 + h i))) = 1 := by
    refine Eq.trans ?_ hx.2.1
    apply Finset.sum_congr rfl
    intro i _
    rw [(hx.2.2.1 i).antisymm (hn i)]
  exact hb.ne hsum

/-- A free row has larger multiplier in the certificate with larger slope.
A decrease elsewhere forces a tied row on its floor. -/
theorem threshold_exchange (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1) (hx : scalarBudget ell h x d t)
    (hc : scalarCertificate ell h x g d t μ) (hc' : scalarCertificate ell h x g' d t μ')
    (hlt : μ < μ') :
    (∀ i, d * (1 + h i) < x i → h i / x i = t) ∧
      ∃ j, x j = d * (1 + h j) ∧ h j / x j = t ∧ 0 < g j := by
  have hup (i : Fin r) (hi : d * (1 + h i) < x i) : g i < g' i := by
    have hs := (hc.2.2.2 i).2.resolve_left hi.ne'
    have hs' := (hc'.2.2.2 i).2.resolve_left hi.ne'
    have hlt' := hs.trans_lt (hlt.trans_eq hs'.symm)
    rw [div_lt_div_iff_of_pos_right (pow_pos (hx.1 i) 2),add_lt_add_iff_left,
      mul_lt_mul_iff_left₀ (hh i)] at hlt'
    exact hlt'
  constructor
  · intro i hi
    exact (hc'.2.2.1 i).resolve_left ((hc.1 i).trans_lt (hup i hi)).ne'
  · have hex : ∃ j, g' j < g j := by
      by_contra! hn
      obtain ⟨i,hi⟩ := threshold_free hb hx
      have hs : (∑ j, ell j * g j) < ∑ j, ell j * g' j :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hn j) (he j).le)
          ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hup i hi) (he i)⟩
      exact hs.ne (hc.2.1.trans hc'.2.1.symm)
    obtain ⟨j,hj⟩ := hex
    have hg := (hc'.1 j).trans_lt hj
    exact ⟨j, le_antisymm (le_of_not_gt fun hf => hj.not_ge (hup j hf).le) (hx.2.2.1 j),
      (hc.2.2.1 j).resolve_left hg.ne', hg⟩

theorem threshold_location {k a v : ℝ} (hk : 0 < k) (hd : 0 < d)
    (hv : 0 < v) (hf : d * (1 + a) ≤ v) (ht : a / v ≤ 1 / (cornerRatio k * d))
    (ha : d * (1 + a) < v → a / v = 1 / (cornerRatio k * d)) :
    v = d * max (1 + a) (cornerRatio k * a) ∧ (k < a ↔ d * (1 + a) < v) := by
  have hy : 0 < cornerRatio k * d := mul_pos (div_pos (add_pos zero_lt_one hk) hk) hd
  rw [div_le_div_iff₀ hv hy,one_mul,mul_comm] at ht
  have heq : v = max (d * (1 + a)) (cornerRatio k * d * a) := by
    refine le_antisymm ?_ (max_le hf ht)
    rcases hf.eq_or_lt with he|he
    · exact he.symm.trans_le (le_max_left _ _)
    · have hr := ha he
      rw [div_eq_div_iff hv.ne' hy.ne',one_mul,mul_comm] at hr
      exact hr.symm.trans_le (le_max_right _ _)
  rw [heq,mul_max_of_nonneg _ _ hd.le,
    show d * (cornerRatio k * a) = cornerRatio k * d * a from by ring]
  exact ⟨rfl,by simp [lt_max_iff, (threshold_ratio_order (a := a) hk hd).1]⟩

/-- A tie on the floor identifies the entire allocation when every free row
attains the surcharge. -/
theorem threshold_profile (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (hd : 0 < d)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1) (hx : scalarBudget ell h x d t)
    (hfree : ∀ i, d * (1 + h i) < x i → h i / x i = t)
    {j : Fin r} (hj : x j = d * (1 + h j)) (htj : h j / x j = t) :
    t = 1 / (cornerRatio (h j) * d) ∧
    (∀ i, x i = d * max (1 + h i) (cornerRatio (h j) * h i)) ∧
    (∀ i, h j < h i ↔ d * (1 + h i) < x i) ∧
    (∃ i, h j < h i) ∧ d = cornerLevel ell h (h j) := by
  have ht : t = 1 / (cornerRatio (h j) * d) := by
    rw [← htj,hj,cornerRatio]
    have hk := hh j
    field_simp
  have hrow (i : Fin r) := threshold_location (hh j) hd (hx.1 i) (hx.2.2.1 i)
    ((hx.2.2.2 i).trans_eq ht) (fun hv => (hfree i hv).trans ht)
  obtain ⟨i,hi⟩ := threshold_free hb hx
  refine ⟨ht,fun i => (hrow i).1,fun i => (hrow i).2,⟨i,(hrow i).2.mpr hi⟩,?_⟩
  have hp := one_div_pos.mp (threshold_level_pos he hh (k := h j) ⟨j,rfl⟩)
  apply (eq_div_iff hp.ne').mpr
  rw [Finset.mul_sum]
  refine Eq.trans ?_ hx.2.1
  apply Finset.sum_congr rfl
  intro k _
  rw [(hrow k).1]
  ring

theorem threshold_free_capacity {a y z v : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hz : 0 < z) (hv : 0 ≤ v) (hm : 0 ≤ μ) (ht : a / z = 1 / y)
    (hs : (1 + v * a) / z ^ 2 = μ) :
    max 0 ((y * Real.sqrt μ) ^ 2 * a - 1 / a) = v := by
  rw [div_eq_div_iff hz.ne' hy.ne',one_mul] at ht
  rw [div_eq_iff (pow_pos hz 2).ne',← ht] at hs
  have heq : (y * Real.sqrt μ) ^ 2 * a - 1 / a = v := by
    rw [mul_pow, Real.sq_sqrt hm]
    apply mul_right_cancel₀ ha.ne'
    rw [sub_mul,div_mul_cancel₀ _ ha.ne']
    linarith only [hs]
  rw [heq, max_eq_right hv]

/-- The strict sum omits exactly the multipliers on floor rows.
Equality with one forces all of these multipliers to vanish. -/
theorem threshold_band (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (hd : 0 < d)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    (hx : scalarBudget ell h x d t) (hc : scalarCertificate ell h x g d t μ)
    (hfree : ∀ i, d * (1 + h i) < x i → h i / x i = t)
    {j : Fin r} (hj : x j = d * (1 + h j)) (htj : h j / x j = t) :
    let θ := cornerRatio (h j) * d * Real.sqrt μ
    1 / h j ≤ θ ∧ (∀ i, cornerRatio (h j) ≤ θ * (1 + h i)) ∧
    cornerSum ell h (h j) θ ≤ 1 ∧
    (cornerSum ell h (h j) θ = 1 → ∀ i, x i = d * (1 + h i) → g i = 0) := by
  obtain ⟨ht,_,hord,_,_⟩ := threshold_profile he hh hd hb hx hfree hj htj
  let y := cornerRatio (h j) * d
  let θ := y * Real.sqrt μ
  have hk := hh j
  have hy : 0 < y := mul_pos (div_pos (add_pos zero_lt_one hk) hk) hd
  have hsq (i : Fin r) : 1 ≤ μ * x i ^ 2 :=
    (le_add_of_nonneg_right (mul_nonneg (hc.1 i) (hh i).le)).trans
      ((div_le_iff₀ (pow_pos (hx.1 i) 2)).mp (hc.2.2.2 i).1)
  have hm : 0 < μ := pos_of_mul_pos_left (zero_lt_one.trans_le (hsq j)) (sq_nonneg _)
  have hs (i : Fin r) : 1 ≤ Real.sqrt μ * x i := by
    have hv := Real.sqrt_le_sqrt (hsq i)
    rwa [Real.sqrt_one, Real.sqrt_mul hm.le, Real.sqrt_sq (hx.1 i).le] at hv
  have hekt : h j * y = x j := by
    have hi : h j / x j = 1 / y := htj.trans ht
    rwa [div_eq_div_iff (hx.1 j).ne' hy.ne',one_mul] at hi
  have ht0 : 1 / h j ≤ θ := by
    rw [div_le_iff₀ hk]
    calc
      _ ≤ Real.sqrt μ * x j := hs j
      _ = θ * h j := by rw [← hekt]; unfold θ; ring
  have hbound (i : Fin r) : cornerRatio (h j) ≤ θ * (1 + h i) := by
    rcases (hx.2.2.1 i).eq_or_lt with hi|hi
    · apply (mul_le_mul_iff_left₀ hd).mp
      calc
        _ = y * 1 := (mul_one _).symm
        _ ≤ y * (Real.sqrt μ * x i) := mul_le_mul_of_nonneg_left (hs i) hy.le
        _ = θ * (1 + h i) * d := by rw [← hi]; unfold θ; ring
    · calc
        _ = 1 / h j * (1 + h j) := by unfold cornerRatio; ring
        _ ≤ θ * (1 + h i) := mul_le_mul ht0
          (add_le_add le_rfl ((hord i).mpr hi).le) (add_pos zero_lt_one hk).le
          ((div_pos zero_lt_one hk).le.trans ht0)
  let f (i : Fin r) := if h j < h i then max 0 (θ ^ 2 * h i - 1 / h i) else 0
  have hrow (i : Fin r) : f i ≤ g i := by
    unfold f
    split
    · next hi =>
      have hv := (hord i).mp hi
      exact le_of_eq (threshold_free_capacity (hh i) hy (hx.1 i) (hc.1 i) hm.le
        ((hfree i hv).trans ht) ((hc.2.2.2 i).2.resolve_left hv.ne'))
    · exact hc.1 i
  have hle (i : Fin r) : ell i * f i ≤ ell i * g i :=
    mul_le_mul_of_nonneg_left (hrow i) (he i).le
  refine ⟨ht0,hbound,(Finset.sum_le_sum (fun i _ => hle i)).trans_eq hc.2.1,?_⟩
  intro heq i hi
  by_contra hn
  have hfi : f i = 0 := ite_eq_right (fun hlt => ((hord i).mp hlt).ne' hi)
  have hlt : (∑ l, ell l * f l) < ∑ l, ell l * g l := by
    apply Finset.sum_lt_sum fun l _ => hle l
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [hfi,mul_zero]
    exact mul_pos (he i) ((hc.1 i).lt_of_ne (Ne.symm hn))
  exact hlt.ne (heq.trans hc.2.1.symm)

/-- Distinct slopes in two support certificates imply a strict threshold test.
The parameter produced here uses the smaller of the two slopes. -/
theorem threshold_necessary (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (hd : 0 < d)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1)
    (hx : scalarBudget ell h x d t)
    (hc : scalarCertificate ell h x g d t μ)
    (hc' : scalarCertificate ell h x g' d t μ') (hne : μ ≠ μ') :
    ∃ k θ : ℝ, (∃ i, h i = k) ∧ (∃ j, k < h j) ∧ d = cornerLevel ell h k ∧
      1/k ≤ θ ∧ (∀ i, cornerRatio k ≤ θ * (1 + h i)) ∧ cornerSum ell h k θ < 1 := by
  have ordered {v w : Fin r → ℝ} {p q : ℝ} (hv : scalarCertificate ell h x v d t p)
      (hw : scalarCertificate ell h x w d t q) (hlt : p < q) :
      ∃ k θ : ℝ, (∃ i, h i = k) ∧ (∃ j, k < h j) ∧ d = cornerLevel ell h k ∧
        1/k ≤ θ ∧ (∀ i, cornerRatio k ≤ θ * (1 + h i)) ∧ cornerSum ell h k θ < 1 := by
    obtain ⟨hf,j,hj,htj,hvj⟩ := threshold_exchange he hh hb hx hv hw hlt
    obtain ⟨_,_,_,hi,hlev⟩ := threshold_profile he hh hd hb hx hf hj htj
    obtain ⟨ht,hfloor,hs,heq⟩ := threshold_band he hh hd hb hx hv hf hj htj
    exact ⟨h j,_,⟨j,rfl⟩,hi,hlev,ht,hfloor,hs.lt_of_ne (fun h => hvj.ne' (heq h j hj))⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact ordered hc hc' h
  · exact ordered hc' hc h

/-- Complete classification at positive levels strictly below the floor budget. -/
theorem threshold_iff (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (hd : 0 < d)
    (hb : (∑ i, ell i * (d * (1 + h i))) < 1) :
    (∃ x t g g' μ μ', scalarBudget ell h x d t ∧ scalarCertificate ell h x g d t μ ∧
      scalarCertificate ell h x g' d t μ' ∧ μ ≠ μ') ↔
    ∃ k θ : ℝ, (∃ i, h i = k) ∧ (∃ j, k < h j) ∧ d = cornerLevel ell h k ∧
      1/k ≤ θ ∧ (∀ i, cornerRatio k ≤ θ * (1 + h i)) ∧ cornerSum ell h k θ < 1 := by
  constructor
  · rintro ⟨x,t,g,g',μ,μ',hx,hg,hg',hne⟩
    exact threshold_necessary he hh hd hb hx hg hg' hne
  · rintro ⟨k,θ,hi,hj,rfl,hθ,hf,hs⟩
    exact threshold_support he hh hi hj hθ hf hs

end SupportConverse

/-! A finite test using two sums over rows strictly above the cutoff. -/

section ThresholdOrdering

variable {r : ℕ} {ell h : Fin r → ℝ} {k l θ : ℝ} {i : Fin r}

def thresholdMass (ell h : Fin r → ℝ) (k : ℝ) :=
  ∑ j ∈ Finset.univ.filter (fun j => k < h j), ell j * h j

def thresholdReciprocal (ell h : Fin r → ℝ) (k : ℝ) :=
  ∑ j ∈ Finset.univ.filter (fun j => k < h j), ell j / h j

theorem threshold_minimum (hh : ∀ j, 0 < h j) (hi : ∀ j, h i ≤ h j) (hk : ∃ j, h j = k) :
    0 < k ∧ 1 / k ≤ cornerRatio k / (1 + h i) ∧
      ∀ j, cornerRatio k ≤ (cornerRatio k / (1 + h i)) * (1 + h j) := by
  obtain ⟨j,hj⟩ := hk
  have hp := (hh j).trans_eq hj
  have hm := add_pos zero_lt_one (hh i)
  have hl : 1 / k ≤ cornerRatio k / (1 + h i) := by
    rw [cornerRatio,div_le_div_iff₀ hp hm,div_mul_cancel₀ _ hp.ne',one_mul]
    exact add_le_add le_rfl ((hi j).trans_eq hj)
  refine ⟨hp,hl,fun m => ?_⟩
  have ht := (div_pos zero_lt_one hp).le.trans hl
  apply (div_mul_cancel₀ (cornerRatio k) hm.ne').symm.trans_le
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hi m)) ht

theorem threshold_tail_positive {a : ℝ} (hk : 0 < k) (ha : k < a) (ht : 1/k ≤ θ) :
    0 < θ ^ 2 * a - 1 / a := by
  have hp := (div_pos zero_lt_one hk).trans_le ht
  have ht' := ((div_le_iff₀ hk).mp ht).trans_lt (mul_lt_mul_of_pos_left ha hp)
  rw [sub_pos, div_lt_iff₀ (hk.trans ha)]
  nlinarith only [show 1 < (θ * a) ^ 2 by nlinarith only [ht']]

theorem threshold_expansion (ell h : Fin r → ℝ) (hk : 0 < k) (ht : 1/k ≤ θ) :
    cornerSum ell h k θ =
      θ ^ 2 * thresholdMass ell h k - thresholdReciprocal ell h k := by
  unfold cornerSum thresholdMass thresholdReciprocal
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  · next hj =>
    rw [max_eq_right (threshold_tail_positive hk hj ht).le]
    ring
  · exact mul_zero _

/-- It suffices to evaluate the two sums once at the minimal parameter.
The comparison is strict, even when multiple rows attain the minimum. -/
theorem threshold_finite (he : ∀ j, 0 < ell j) (hh : ∀ j, 0 < h j)
    (hi : ∀ j, h i ≤ h j) (hk : ∃ j, h j = k) :
    (∃ θ, 1 / k ≤ θ ∧ (∀ j, cornerRatio k ≤ θ * (1 + h j)) ∧
      cornerSum ell h k θ < 1) ↔
    (cornerRatio k / (1 + h i)) ^ 2 * thresholdMass ell h k <
      1 + thresholdReciprocal ell h k := by
  obtain ⟨hp,hl,hf⟩ := threshold_minimum hh hi hk
  rw [← sub_lt_iff_lt_add,← threshold_expansion ell h hp hl]
  constructor
  · rintro ⟨θ,_,hb,hs⟩
    have hv := (div_le_iff₀ (add_pos zero_lt_one (hh i))).mpr (hb i)
    have ht := (div_pos zero_lt_one hp).le.trans hl
    exact (threshold_monotone he hh k ht (ht.trans hv) hv).trans_lt hs
  · exact fun hs => ⟨_,hl,hf,hs⟩

theorem threshold_nested (he : ∀ j, 0 < ell j) (hk : 0 < k)
    (hl : ∃ j, h j = l) (hkl : k < l) (ht : 1/k ≤ θ) :
    cornerSum ell h l θ < cornerSum ell h k θ := by
  apply Finset.sum_lt_sum
  · intro j _
    apply mul_le_mul_of_nonneg_left _ (he j).le
    by_cases hj : l < h j
    · simp only [ite_eq_left hj,ite_eq_left (hkl.trans hj), le_refl]
    · rw [ite_eq_right hj]
      exact ite_nonneg (le_max_left _ _) le_rfl
  · obtain ⟨j,hj⟩ := hl
    refine ⟨j,Finset.mem_univ _,?_⟩
    rw [hj,ite_eq_right (lt_irrefl l),ite_eq_left hkl]
    exact mul_lt_mul_of_pos_left (lt_max_of_lt_right (threshold_tail_positive hk hkl ht)) (he j)

/-- At the minimal parameter the tested sum decreases strictly through the
ordered list of distinct attained thresholds. -/
theorem threshold_decreasing (he : ∀ j, 0 < ell j) (hh : ∀ j, 0 < h j)
    (hi : ∀ j, h i ≤ h j) (hk : ∃ j, h j = k) (hl : ∃ j, h j = l) (hkl : k < l) :
    (cornerRatio l / (1 + h i)) ^ 2 * thresholdMass ell h l - thresholdReciprocal ell h l <
      (cornerRatio k / (1 + h i)) ^ 2 * thresholdMass ell h k - thresholdReciprocal ell h k := by
  obtain ⟨hp,ht,_⟩ := threshold_minimum hh hi hk
  obtain ⟨hp',ht',_⟩ := threshold_minimum hh hi hl
  have hs : cornerRatio l < cornerRatio k := by
    rw [cornerRatio,cornerRatio,div_lt_div_iff₀ hp' hp]
    linarith only [hkl]
  have hz := div_le_div_of_nonneg_right hs.le (add_pos zero_lt_one (hh i)).le
  have hz' := (div_pos zero_lt_one hp').le.trans ht'
  rw [← threshold_expansion ell h hp' ht',← threshold_expansion ell h hp ht]
  exact (threshold_monotone he hh l hz' (hz'.trans hz) hz).trans_lt
    (threshold_nested he hp hl hkl ht)

/-- The passing values form a terminal segment. For actual interior corners,
the greatest value must be discarded since its strict tail is empty. -/
theorem threshold_terminal (he : ∀ j, 0 < ell j) (hh : ∀ j, 0 < h j)
    (hi : ∀ j, h i ≤ h j) (hk : ∃ j, h j = k) (hl : ∃ j, h j = l) (hkl : k < l)
    (hs : (cornerRatio k / (1 + h i)) ^ 2 * thresholdMass ell h k <
      1 + thresholdReciprocal ell h k) :
    (cornerRatio l / (1 + h i)) ^ 2 * thresholdMass ell h l <
      1 + thresholdReciprocal ell h l :=
  sub_lt_iff_lt_add.mp ((threshold_decreasing he hh hi hk hl hkl).trans
    (sub_lt_iff_lt_add.mpr hs))

end ThresholdOrdering

end

section
/-! A supporting line in normalized coordinates gives a first variation on
the unnormalized cone of allocations. -/
def priceVariation {r : ℕ} (ell h x : Fin r → ℝ) (d y μ : ℝ) :=
  ∀ (v : Fin r → ℝ) (b : ℝ),
    (∀ i, x i = d*(1+h i) → 0 ≤ v i) →
    (∀ i, x i = y*h i → b*h i ≤ v i) →
    (∑ i, ell i * (v i / x i ^ 2)) + b/y^2 ≤ μ * (∑ i, ell i * v i)

def tangentPrice (n : ℕ) (d β L : ℝ) := ((n:ℝ)^2/L - d*β)*L^2/(n:ℝ)^2

variable {n r : ℕ} {s ell h x z : Fin r → ℝ} {q d y t β L : ℝ}

theorem price_perspective {w : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hl : floorLevel n s ell q) (hd : 0 ≤ d) (hw : 0 < w) (hz : ∀ i, 0 < z i)
    (hf : ∀ i, d * (1 + jointWeight s ell i) ≤ z i)
    (hc : ∀ i, w * jointWeight s ell i ≤ z i)
    (ha : jointTangent n s d ((n:ℝ)^2/L) β) :
    (n:ℝ)^2 / scalarPrice ell z (1/w) ≤
      (n:ℝ)^2/L + ((∑ i, ell i*z i) - 1) * ((n:ℝ)^2/L - d * β) := by
  let B := ∑ i, ell i*z i
  have hB : 0 < B := Finset.sum_pos (fun i _ =>
    mul_pos (floor_basic hs hl i).1.1 (hz i)) ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  let u (i : Fin r) := z i / B
  have hu : scalarBudget ell (jointWeight s ell) u (d/B) (B/w) := by
    refine ⟨fun i => div_pos (hz i) hB,?_,?_,?_⟩
    · unfold u
      simp_rw [← mul_div_assoc,← Finset.sum_div]
      exact div_self hB.ne'
    · intro i
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hf i) hB.le
    intro i
    rw [show u i = z i / B from rfl,div_div_eq_mul_div,div_le_div_iff₀ (hz i) hw]
    linarith only [mul_le_mul_of_nonneg_left (hc i) hB.le]
  have he : scalarPrice ell u (B/w) = B*scalarPrice ell z (1/w) := by
    rw [scalarPrice,scalarPrice,mul_add,mul_one_div,Finset.mul_sum]
    refine congrArg (· + B/w) (Finset.sum_congr rfl fun i _ => ?_)
    unfold u
    rw [div_div_eq_mul_div]
    ring
  have hp := (joint_price_pos hr (fun i => (floor_basic hs hl i).1.1)
    (joint_weight_pos hs hl) hu).2
  have hn' : 0 < (n:ℝ)^2 := by positivity
  have hg := div_pos hn' hp
  have hd' := div_nonneg hd hB.le
  have h := ha _ _ hd' hg ((joint_scalar_iff hn hr hs hl hg hd').mpr
    ⟨u,_,hu,le_of_eq (by field_simp)⟩)
  rw [he,mul_comm B,div_mul_eq_div_div] at h
  have hh := mul_le_mul_of_nonneg_right h hB.le
  rw [div_mul_cancel₀ _ hB.ne'] at hh
  change _ ≤ (n:ℝ)^2/L+(B-1)*_
  calc
    _ ≤ _ := hh
    _ = _ := by field_simp; ring

theorem price_approach {a c b v : ℝ} (h : a ≤ c) (he : c = a → b ≤ v) :
    ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), a + ε*b ≤ c + ε*v := by
  rcases h.eq_or_lt with h|h
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact add_le_add h.le (mul_le_mul_of_nonneg_left (he h.symm) (le_of_lt hε))
  have h₁ : Continuous (fun ε : ℝ => a + ε*b) := by fun_prop
  have h₂ : Continuous (fun ε : ℝ => c + ε*v) := by fun_prop
  have hf : ∀ᶠ ε in nhds (0:ℝ), a + ε*b < c + ε*v :=
    h₁.continuousAt.eventually_lt h₂.continuousAt (by simpa using h)
  exact (hf.mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds

theorem price_approach_div {a c b v : ℝ} (hc : 0 < c) (hv : 0 < c + a*v) :
    b/c - b/(c+a*v) = a*(b*(v/(c*(c+a*v)))) := by
  field_simp
  ring

theorem price_difference {N L M V C U ε : ℝ} (hn : 0 < N) (hl : 0 < L)
    (hm : 0 < M) (he : 0 < ε) (hd : L - M = ε * U)
    (hp : N/M ≤ N/L + ε*V*C) : U ≤ V*C*L*M/N := by
  field_simp at hp ⊢
  apply le_of_mul_le_mul_left _ he
  linarith only [hp,congrArg (fun z => N*z) hd]

theorem price_variation (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ i, 1 ≤ s i) (hl : floorLevel n s ell q) (hd : 0 ≤ d) (hy : 0 < y)
    (hx : scalarBudget ell (jointWeight s ell) x d (1/y))
    (ha : jointTangent n s d ((n:ℝ)^2/scalarPrice ell x (1/y)) β) :
    priceVariation ell (jointWeight s ell) x d y
      (tangentPrice n d β (scalarPrice ell x (1/y))) := by
  intro v b hf hc
  let F := nhdsWithin (0:ℝ) (Set.Ioi 0)
  let z (ε : ℝ) (i : Fin r) := x i + ε*v i
  let w (ε : ℝ) := y + ε*b
  let M (ε : ℝ) := scalarPrice ell (z ε) (1/(w ε))
  let U (ε : ℝ) := (∑ i, ell i * (v i/(x i*z ε i))) + b/(y*w ε)
  let L := scalarPrice ell x (1/y)
  let N := (n:ℝ)^2
  let V := ∑ i, ell i*v i
  have hN : 0 < N := by unfold N; positivity
  have hL : 0 < L := (joint_price_pos hr (fun i => (floor_basic hs hl i).1.1)
    (joint_weight_pos hs hl) hx).2
  have hzm (i : Fin r) : z 0 i ≠ 0 := by simp [z,(hx.1 i).ne']
  have hwm : w 0 ≠ 0 := by simp [w,hy.ne']
  have hM : ContinuousAt M 0 := by
    unfold M scalarPrice
    fun_prop (disch := first | exact hwm | exact hzm _)
  have hU : ContinuousAt U 0 := by
    unfold U
    fun_prop (disch := first | exact mul_ne_zero hy.ne' hwm |
      exact mul_ne_zero (hx.1 _).ne' (hzm _))
  have hz : ∀ᶠ ε in F, ∀ i, 0 < z ε i := by
    apply Filter.eventually_all.mpr
    intro i
    have hz' : Continuous (fun ε => z ε i) := by unfold z; fun_prop
    exact (hz'.continuousAt.eventually (lt_mem_nhds (show 0 < z 0 i by
      simpa [z] using hx.1 i))).filter_mono nhdsWithin_le_nhds
  have hw : ∀ᶠ ε in F, 0 < w ε := by
    have hw' : Continuous w := by unfold w; fun_prop
    exact (hw'.continuousAt.eventually (lt_mem_nhds (show 0 < w 0 by
      simpa [w] using hy))).filter_mono nhdsWithin_le_nhds
  have hfloor : ∀ᶠ ε in F, ∀ i, d*(1+jointWeight s ell i) ≤ z ε i := by
    apply Filter.eventually_all.mpr
    intro i
    simpa only [mul_zero,add_zero] using (price_approach (hx.2.2.1 i) (hf i))
  have hactive : ∀ᶠ ε in F, ∀ i, w ε * jointWeight s ell i ≤ z ε i := by
    apply Filter.eventually_all.mpr
    intro i
    have hh := hx.2.2.2 i
    rw [div_le_div_iff₀ (hx.1 i) hy,one_mul,mul_comm] at hh
    simpa only [w,add_mul,mul_assoc] using price_approach hh (hc i)
  let J (ε : ℝ) := V*(N/L-d*β)*L*M ε/N
  have hJ : ContinuousAt J 0 := by unfold J; fun_prop
  have hv : U ≤ᶠ[F] J := by
    filter_upwards [hz,hw,hfloor,hactive,show ∀ᶠ ε in F, 0 < ε from self_mem_nhdsWithin]
      with ε h₁ h₂ h₃ h₄ hε
    have hm : 0 < M ε := add_pos_of_nonneg_of_pos (Finset.sum_nonneg
      fun i _ => (div_pos (floor_basic hs hl i).1.1 (h₁ i)).le) (one_div_pos.mpr h₂)
    have hw' := price_perspective hn hr hs hl hd h₂ h₁ h₃ h₄ ha
    have ht : (∑ i, ell i * z ε i) - 1 = ε*V := by
      simp only [z,mul_add,Finset.sum_add_distrib,hx.2.1,add_sub_cancel_left]
      rw [show V = ∑ i, ell i*v i from rfl,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [ht] at hw'
    refine price_difference hN hL hm hε ?_ hw'
    unfold L M U scalarPrice
    rw [add_sub_add_comm,← Finset.sum_sub_distrib,mul_add,Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · exact price_approach_div (hx.1 i) (h₁ i)
    · simpa only [one_mul] using price_approach_div (b:=1) hy h₂
  have hu := le_of_tendsto_of_tendsto (hU.tendsto.mono_left nhdsWithin_le_nhds)
    (hJ.tendsto.mono_left nhdsWithin_le_nhds) hv
  have hm₀ : M 0 = L := by simp [M,L,z,w]
  unfold U J at hu
  rw [hm₀] at hu
  simp only [z,w,zero_mul,add_zero] at hu
  simp only [sq,tangentPrice]
  convert hu using 1
  unfold V L N
  ring

end

section
/-! Counting distinct nonmaximal levels in dimension n.

On an unsaturated row, sᵢ=qℓᵢ and hence hᵢ=1/(q−1). Every row has
hⱼ≤1/(q−1), so a row below the maximum consumes a full unit of
leverage. A maximizing row consumes a strictly positive amount outside
this class. The count of rows below the maximum is then strictly less
than the integer n. Taking distinct weights and mapping them to gain
levels can only reduce the count.

The upper bound on actual corners requires localization at these levels.
The lower bound on the explicit square example comes from the injective
sequence many_explicit. For natural cardinality it is important to have
finiteness first, since the natural cardinality of an infinite set is zero. -/

section CountingCorners

variable {n r : ℕ} {s ell h : Fin r → ℝ} {q k : ℝ}

/-- Distinct attained values strictly below another weight. -/
def cornerKeys (h : Fin r → ℝ) : Finset ℝ :=
  (Finset.univ.filter (fun i => ∃ j, h i < h j)).image h

/-- Possible gain levels indexed by the distinct nonmaximal weights. -/
def cornerLevels (ell h : Fin r → ℝ) : Finset ℝ :=
  (cornerKeys h).image (cornerLevel ell h)

theorem mem_corner_keys : k ∈ cornerKeys h ↔ ∃ i j, h i < h j ∧ h i = k := by
  constructor
  · intro hk
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hk
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨i,j,hj,he⟩
  · rintro ⟨i,j,hj,he⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj⟩,he⟩

theorem corner_saturated (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    {i j : Fin r} (hij : jointWeight s ell i < jointWeight s ell j) : ell i = 1 := by
  rcases (floor_basic hs hl i).1.2.eq_or_lt with he|hi
  · exact he
  rw [joint_weight_pool hs hl hi] at hij
  have hj := floor_basic hs hl j
  have hle : jointWeight s ell j ≤ 1/(q-1) := by
    rw [jointWeight, div_le_div_iff₀ (sub_pos.mpr hj.2.1) (sub_pos.mpr hl.1)]
    linarith only [hj.2.2.2]
  exact False.elim (hij.not_ge hle)

theorem corner_keys_card (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q) :
    (cornerKeys (jointWeight s ell)).card ≤ n-1 := by
  let h := jointWeight s ell
  let P (i : Fin r) := ∃ j, h i < h j
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image Finset.univ h ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  have hno : ¬P k := by
    rintro ⟨j,hj⟩
    exact hj.not_ge (hmax j (Finset.mem_univ j))
  have hsum : ∑ i, (if P i then (1:ℝ) else 0) < ∑ i, ell i := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k,hk,?_⟩
    · by_cases hi : P i
      · obtain ⟨j,hj⟩ := hi
        rw [ite_eq_left (show P i from ⟨j,hj⟩),corner_saturated hs hl hj]
      · rw [ite_eq_right hi]
        exact (floor_basic hs hl i).1.1.le
    · rw [ite_eq_right hno]
      exact (floor_basic hs hl k).1.1
  rw [hl.2.1, ← Finset.sum_filter P, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hcard : (Finset.univ.filter P).card < n := by exact_mod_cast hsum
  exact Finset.card_image_le.trans (Nat.le_sub_one_of_lt hcard)

theorem corner_levels_card (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q) :
    (cornerLevels ell (jointWeight s ell)).card ≤ n-1 :=
  Finset.card_image_le.trans (corner_keys_card hr hs hl)

/-- The localization hypothesis turns the combinatorial bound into a
finite covering of the actual corners. -/
theorem joint_corner_count (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hwhere : ∀ d, jointCorner n s d → ∃ i j, jointWeight s ell i < jointWeight s ell j ∧
      d = cornerLevel ell (jointWeight s ell) (jointWeight s ell i)) :
    {d | jointCorner n s d} ⊆ (↑(cornerLevels ell (jointWeight s ell)) : Set ℝ) ∧
      (cornerLevels ell (jointWeight s ell)).card ≤ n-1 := by
  refine ⟨?_,corner_levels_card hr hs hl⟩
  intro d hd
  obtain ⟨i,j,hij,he⟩ := hwhere d hd
  exact Finset.mem_image.mpr ⟨jointWeight s ell i,
    mem_corner_keys.mpr ⟨i,j,hij,rfl⟩,he.symm⟩

theorem joint_corner_ncard (hr : 0 < r) (hs : ∀ j, 1 ≤ s j) (hl : floorLevel n s ell q)
    (hwhere : ∀ d, jointCorner n s d → ∃ i j, jointWeight s ell i < jointWeight s ell j ∧
      d = cornerLevel ell (jointWeight s ell) (jointWeight s ell i)) :
    {d | jointCorner n s d}.Finite ∧ {d | jointCorner n s d}.ncard ≤ n-1 := by
  obtain ⟨hsub,hcard⟩ := joint_corner_count hr hs hl hwhere
  have hfin := (cornerLevels ell (jointWeight s ell)).finite_toSet
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact hcard

theorem many_corner_lower (hn : 2 ≤ n)
    (hfin : {d | jointCorner n (manyStrength (manyWeights n)) d}.Finite) :
    n-1 ≤ {d | jointCorner n (manyStrength (manyWeights n)) d}.ncard := by
  obtain ⟨hi,hc⟩ := many_explicit hn
  have hsub : Set.range (fun i : Fin (n-1) => manyLevel n i.val) ⊆
      {d | jointCorner n (manyStrength (manyWeights n)) d} := by
    rintro _ ⟨i,rfl⟩
    exact hc i
  have hc' := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_range_of_injective hi.injective] at hc'
  simpa using hc'

theorem many_corner_ncard (hn : 2 ≤ n)
    (hwhere : ∀ d, jointCorner n (manyStrength (manyWeights n)) d →
      ∃ i j, manyWeights n i < manyWeights n j ∧
        d = cornerLevel (fun _ => 1) (manyWeights n) (manyWeights n i)) :
    {d | jointCorner n (manyStrength (manyWeights n)) d}.Finite ∧
      {d | jointCorner n (manyStrength (manyWeights n)) d}.ncard = n-1 := by
  have hn' : 0 < n := by omega
  obtain ⟨hs,hl,hw⟩ := many_square_profile hn' (many_weights_bound _)
  have hupper := joint_corner_ncard hn' hs hl
  rw [hw] at hupper
  obtain ⟨hfin,hcard⟩ := hupper hwhere
  exact ⟨hfin,hcard.antisymm (many_corner_lower hn hfin)⟩

end CountingCorners

end

section

/-! Coordinate and surcharge variations recover the full scalar certificate. -/

section PriceVelocity

variable {r : ℕ} {ell h x : Fin r → ℝ} {d y μ u : ℝ}

theorem velocity_coordinate (he : ∀ i, 0 < ell i) (hv : priceVariation ell h x d y μ)
    (i : Fin r) (z : ℝ) (hf : x i = d*(1+h i) → 0 ≤ z)
    (hy : x i = y*h i → 0 ≤ z) : z / x i ^ 2 ≤ μ * z := by
  let v j := if j = i then z else 0
  have htest : (∑ j, ell j * (v j / x j ^ 2)) + 0/y^2 ≤ μ * (∑ j, ell j * v j) := by
    apply hv
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa [v] using hf hj
      simp [v,hji]
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa [v] using hy hj
      simp [v,hji]
  have hz : ell i * (z / x i ^ 2) ≤ μ * (ell i * z) := by
    simpa [v,ite_div,mul_ite] using htest
  rw [mul_left_comm] at hz
  exact (mul_le_mul_iff_right₀ (he i)).mp hz

theorem velocity_bound (he : ∀ i, 0 < ell i) (hv : priceVariation ell h x d y μ) (i : Fin r) :
    1 / x i ^ 2 ≤ μ ∧
      (x i ≠ d*(1+h i) → x i ≠ y*h i → μ ≤ 1 / x i ^ 2) := by
  constructor
  · simpa only [mul_one] using
      velocity_coordinate he hv i 1 (fun _ => zero_le_one) (fun _ => zero_le_one)
  intro hf hy
  have htest := velocity_coordinate he hv i (-1) (fun e => (hf e).elim) (fun e => (hy e).elim)
  simpa [neg_div] using htest

theorem velocity_clip (he : ∀ i, 0 < ell i) (hy : 0 < y)
    (hx : scalarBudget ell h x d (1/y)) (hv : priceVariation ell h x d y μ)
    (hu : 0 < u) (hm : μ = 1 / u ^ 2) (i : Fin r) :
    x i = max u (max (y*h i) (d*(1+h i))) := by
  have hf := hx.2.2.1 i
  have ht : y*h i ≤ x i := by
    simpa only [one_mul,mul_one,mul_comm] using (div_le_div_iff₀ (hx.1 i) hy).mp (hx.2.2.2 i)
  obtain ⟨hlo,hhi⟩ := velocity_bound he hv i
  rw [hm] at hlo hhi
  have hup : u ≤ x i := by
    rw [div_le_div_iff₀ (pow_pos (hx.1 i) 2) (pow_pos hu 2),one_mul,one_mul] at hlo
    exact le_of_sq_le_sq hlo (hx.1 i).le
  refine le_antisymm ?_ (max_le hup (max_le ht hf))
  by_cases hi : x i = d*(1+h i)
  · exact hi.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  by_cases hj : x i = y*h i
  · exact hj.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hupper := hhi hi hj
  rw [div_le_div_iff₀ (pow_pos hu 2) (pow_pos (hx.1 i) 2),one_mul,one_mul] at hupper
  exact le_max_of_le_left (le_of_sq_le_sq hupper hu.le)

theorem velocity_sum (ell x v : Fin r → ℝ) (y μ : ℝ) :
    (∑ i, ell i * (y^2 * (μ * v i - v i / x i ^ 2))) =
      y^2 * (μ * (∑ i, ell i * v i) - ∑ i, ell i * (v i / x i ^ 2)) := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem velocity_capacity_identity {h : ℝ} (hh : 0 < h) (hy : 0 < y) (hu : 0 < u)
    (hm : μ = 1 / u ^ 2) :
    ((y*h)^2/u^2 - 1)/h = y^2 * (μ*h - h/(y*h)^2) := by
  rw [hm]
  field_simp

theorem velocity_weak (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hy : 0 < y) (hx : scalarBudget ell h x d (1/y)) (hv : priceVariation ell h x d y μ)
    (hu : 0 < u) (hm : μ = 1 / u ^ 2) :
    1 ≤ ∑ i, ell i * scalarWeakCap (h i) d y u := by
  let v i := if x i = y*h i then h i else 0
  have htest : (∑ i, ell i * (v i / x i ^ 2)) + 1/y^2 ≤ μ * (∑ i, ell i * v i) := by
    apply hv
    · intro i _
      exact ite_nonneg (hh i).le le_rfl
    · intro i hi
      simp [v,hi]
  calc
    (1:ℝ) ≤ ∑ i, ell i * (y^2 * (μ * v i - v i / x i ^ 2)) := by
      rw [velocity_sum,mul_comm (y^2),← div_le_iff₀ (pow_pos hy 2)]
      linarith only [htest]
    _ ≤ ∑ i, ell i * scalarWeakCap (h i) d y u := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (he i).le
      by_cases hi : x i = y*h i
      · have hf := (hx.2.2.1 i).trans_eq hi
        have heq : v i = h i := by simp [v,hi]
        rw [heq,hi,← velocity_capacity_identity (hh i) hy hu hm,
          scalarWeakCap,ite_eq_left hf,scalarCapacity]
        exact le_max_right _ _
      · have hz : v i = 0 := by simp [v,hi]
        rw [hz,mul_zero,zero_div,sub_zero,mul_zero]
        exact (scalar_cap_order (h i) d y u).1.trans (scalar_cap_order (h i) d y u).2.1

theorem velocity_strict (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hy : 0 < y) (hx : scalarBudget ell h x d (1/y)) (hv : priceVariation ell h x d y μ)
    (hu : 0 < u) (hm : μ = 1 / u ^ 2) :
    ∑ i, ell i * scalarStrictCap (h i) d y u ≤ 1 := by
  let v i := if d*(1+h i) < y*h i then h i else 0
  have ht (i : Fin r) : y*h i ≤ x i := by
    simpa only [one_mul,mul_one,mul_comm] using (div_le_div_iff₀ (hx.1 i) hy).mp (hx.2.2.2 i)
  have htest : (∑ i, ell i * (-v i / x i ^ 2)) + (-1)/y^2 ≤ μ * (∑ i, ell i * -v i) := by
    refine hv (fun i => -v i) (-1) ?_ ?_
    · intro i hi
      have hn := not_lt.mpr ((ht i).trans_eq hi)
      simp [v,hn]
    · intro i _
      have hb : v i ≤ h i := by
        unfold v
        split
        · exact le_rfl
        exact (hh i).le
      simpa only [neg_mul,one_mul] using neg_le_neg hb
  calc
    ∑ i, ell i * scalarStrictCap (h i) d y u ≤
        ∑ i, ell i * (y^2 * (μ * v i - v i / x i ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (he i).le
      by_cases hi : d*(1+h i) < y*h i
      · have heq : v i = h i := by simp [v,hi]
        rw [heq,scalarStrictCap,ite_eq_left hi,scalarCapacity]
        refine max_le (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)) ?_
        · simpa only [← mul_div_assoc,mul_one,mul_comm] using
            mul_le_mul_of_nonneg_left (velocity_bound he hv i).1 (hh i).le
        · rw [velocity_capacity_identity (hh i) hy hu hm]
          exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
            (div_le_div_of_nonneg_left (hh i).le (pow_pos (mul_pos hy (hh i)) 2)
              (pow_le_pow_left₀ (mul_pos hy (hh i)).le (ht i) 2))) (sq_nonneg _)
      simp [scalarStrictCap,v,hi]
    _ ≤ 1 := by
      rw [velocity_sum,mul_comm (y^2),← le_div_iff₀ (pow_pos hy 2)]
      simp only [neg_div,mul_neg,Finset.sum_neg_distrib] at htest
      linarith only [htest]

theorem price_variation_certificate (hr : 0 < r) (he : ∀ i, 0 < ell i)
    (hh : ∀ i, 0 < h i) (hy : 0 < y) (hx : scalarBudget ell h x d (1/y))
    (hv : priceVariation ell h x d y μ) :
    ∃ gamma, scalarCertificate ell h x gamma d (1/y) μ := by
  let j : Fin r := ⟨0,hr⟩
  have hp := (one_div_pos.mpr (pow_pos (hx.1 j) 2)).trans_le (velocity_bound he hv j).1
  let z := 1 / Real.sqrt μ
  have hz : 0 < z := one_div_pos.mpr (Real.sqrt_pos.mpr hp)
  have hm : μ = 1 / z ^ 2 := by
    simp [z,Real.sq_sqrt hp.le]
  have hcert := (scalar_certificate_clip hh hz hy (velocity_clip he hy hx hv hz hm)
    hx.2.1 (velocity_strict he hh hy hx hv hz hm) (velocity_weak he hh hy hx hv hz hm)).2
  rw [← hm] at hcert
  exact hcert

end PriceVelocity

end

section
/-! Exact localization and sharp counting of the interior corners. -/
variable {n r : ℕ} {s ell x h : Fin r → ℝ} {q t d β β' : ℝ}

theorem tangent_certificate (hn : 0 < n) (hr : 0 < r) (hs : ∀ i, 1 ≤ s i)
    (hl : floorLevel n s ell q) (hd : 0 ≤ d)
    (hx : scalarBudget ell (jointWeight s ell) x d t)
    (ha : jointTangent n s d ((n:ℝ)^2/scalarPrice ell x t) β) :
    ∃ gamma, scalarCertificate ell (jointWeight s ell) x gamma d t
      (tangentPrice n d β (scalarPrice ell x t)) := by
  have he (i : Fin r) := (floor_basic hs hl i).1.1
  have hh := joint_weight_pos hs hl
  have ht := (joint_price_pos hr he hh hx).1
  have hy := one_div_pos.mpr ht
  have hu : 1 / (1/t) = t := by field_simp
  rw [← hu] at hx ha ⊢
  exact price_variation_certificate hr he hh hy hx (price_variation hn hr hs hl hd hy hx ha)

theorem tangent_price_injective {L : ℝ} (hn : 0 < n) (hd : 0 < d) (hp : 0 < L)
    (h : β ≠ β') : tangentPrice n d β L ≠ tangentPrice n d β' L := by
  intro he
  have hn' : 0 < (n:ℝ)^2 := by positivity
  have hi := (div_left_inj₀ hn'.ne').mp he
  have hj := mul_right_cancel₀ (pow_pos hp 2).ne' hi
  exact h (mul_left_cancel₀ hd.ne' (sub_right_injective hj))

theorem joint_corner_iff (hn : 0 < n) (hr : 0 < r) (hs : ∀ i, 1 ≤ s i)
    (hl : floorLevel n s ell q) (hw : jointWeight s ell = h) :
    jointCorner n s d ↔ ∃ k θ, (∃ i, h i = k) ∧ (∃ j, k < h j) ∧
      d = cornerLevel ell h k ∧ 1/k ≤ θ ∧
      (∀ i, cornerRatio k ≤ θ * (1+h i)) ∧ cornerSum ell h k θ < 1 := by
  constructor
  · subst h
    rintro ⟨hd,⟨e,G',he,_,w,hm,_,hf⟩,G,a,b,_,hg,ha,hb,hne⟩
    have hu := he.trans_le ((floor_optimum hn hr hs hl).2 (show e ∈ floorValues n s from
      ⟨w,hm,hf⟩))
    obtain ⟨x,t,_,_,hx,_,hg'⟩ := joint_support hn hr hs hl hd.le hu.le
    rw [hg.unique hg'] at ha hb
    obtain ⟨g,hc⟩ := tangent_certificate hn hr hs hl hd.le hx ha
    obtain ⟨g',hc'⟩ := tangent_certificate hn hr hs hl hd.le hx hb
    have hℓ (i : Fin r) := (floor_basic hs hl i).1.1
    have hh := joint_weight_pos hs hl
    have hμ := tangent_price_injective hn hd (joint_price_pos hr hℓ hh hx).2 hne
    refine threshold_necessary hℓ hh hd ?_ hx hc hc' hμ
    rw [joint_ceiling_sum hs hl]
    exact (lt_div_iff₀ (floor_total_pos hn hs hl)).mp hu
  · rintro ⟨k,θ,hi,hj,rfl,hθ,hf,hc⟩
    exact joint_corner_criterion hn hr hs hl hw hi hj hθ hf hc

theorem joint_corner_locations (hn : 0 < n) (hr : 0 < r) (hs : ∀ i, 1 ≤ s i)
    (hl : floorLevel n s ell q) (hw : jointWeight s ell = h) (d : ℝ) (hd : jointCorner n s d) :
    ∃ i j, h i < h j ∧ d = cornerLevel ell h (h i) := by
  obtain ⟨_,_,⟨i,rfl⟩,⟨j,hij⟩,he,_⟩ := (joint_corner_iff hn hr hs hl hw).mp hd
  exact ⟨i,j,hij,he⟩

theorem joint_corner_bound (hn : 0 < n) (hr : 0 < r) (hs : ∀ i, 1 ≤ s i)
    (hl : floorLevel n s ell q) :
    {d | jointCorner n s d}.Finite ∧ {d | jointCorner n s d}.ncard ≤ n-1 :=
  joint_corner_ncard hr hs hl (joint_corner_locations hn hr hs hl rfl)

theorem joint_corner_sharp (hn : 2 ≤ n) :
    {d | jointCorner n (manyStrength (manyWeights n)) d}.Finite ∧
    {d | jointCorner n (manyStrength (manyWeights n)) d}.ncard = n-1 := by
  have hn' : 0 < n := by omega
  obtain ⟨hs,hl,hw⟩ := many_square_profile hn' (many_weights_bound _)
  exact many_corner_ncard hn (joint_corner_locations hn' hn' hs hl hw)

theorem joint_corner_dimension (hn : 0 < n) (hr : 0 < r) (hs : ∀ i, 1 ≤ s i) :
    {d | jointCorner n s d}.Finite ∧ {d | jointCorner n s d}.ncard ≤ n-1 := by
  rcases floor_solution hn hr hs with ⟨_,h0⟩|⟨ell,q,hl,_⟩
  · have he : {d | jointCorner n s d} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro d ⟨hd,⟨e,_,he,_,w,hw,_,hf⟩,_⟩
      exact (hd.trans he).not_ge (h0.2 (show e ∈ floorValues n s from ⟨w,hw,hf⟩))
    simp [he]
  exact joint_corner_bound hn hr hs hl

end

section
/-! The finite corner test and a closed enumeration attaining the dimension bound. -/
variable {n r : ℕ} {s ell h : Fin r → ℝ} {d q : ℝ}

/-- Neither the optimal score nor a supporting multiplier has to be known. -/
theorem joint_corner_finite_test (hn : 0 < n) (hr : 0 < r) (hs : ∀ i, 1 ≤ s i)
    (hl : floorLevel n s ell q) (hw : jointWeight s ell = h)
    {i : Fin r} (hi : ∀ j, h i ≤ h j) :
    jointCorner n s d ↔ ∃ k, (∃ j, h j = k) ∧ (∃ j, k < h j) ∧
      d = cornerLevel ell h k ∧ (cornerRatio k / (1 + h i))^2 * thresholdMass ell h k <
        1 + thresholdReciprocal ell h k := by
  have he (j : Fin r) := (floor_basic hs hl j).1.1
  have hh : ∀ j, 0 < h j := hw ▸ joint_weight_pos hs hl
  rw [joint_corner_iff hn hr hs hl hw]
  constructor
  · rintro ⟨k,θ,hk,hj,hd,ht⟩
    exact ⟨k,hk,hj,hd,(threshold_finite he hh hi hk).mp ⟨θ,ht⟩⟩
  · rintro ⟨k,hk,hj,hd,ht⟩
    obtain ⟨θ,hθ⟩ := (threshold_finite he hh hi hk).mpr ht
    exact ⟨k,θ,hk,hj,hd,hθ⟩

theorem joint_corner_terminal {k l : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : ∀ i, 1 ≤ s i)
    (hl : floorLevel n s ell q) (hw : jointWeight s ell = h)
    (hk : ∃ i, h i = k) (hl' : ∃ j, h j = l) (hkl : k < l) (hj : ∃ j, l < h j)
    (hc : jointCorner n s (cornerLevel ell h k)) :
    jointCorner n s (cornerLevel ell h l) := by
  have he (j : Fin r) := (floor_basic hs hl j).1.1
  have hh : ∀ j, 0 < h j := hw ▸ joint_weight_pos hs hl
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ h ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  have hmin j := hi j (Finset.mem_univ _)
  obtain ⟨m,hm,hj',heq,ht⟩ := (joint_corner_finite_test hn hr hs hl hw hmin).mp hc
  have hkm : k = m := by
    rcases lt_trichotomy k m with h|h|h
    · obtain ⟨j,rfl⟩ := hk
      exact False.elim ((corner_level_strict he hh (hh j) h hj').ne heq)
    · exact h
    obtain ⟨j,rfl⟩ := hm
    obtain ⟨j',rfl⟩ := hl'
    exact False.elim ((corner_level_strict he hh (hh j) h ⟨j',hkl⟩).ne heq.symm)
  subst m
  exact (joint_corner_finite_test hn hr hs hl hw hmin).mpr
    ⟨l,hl',hj,rfl,threshold_terminal he hh hmin hk hl' hkl ht⟩

theorem joint_many_iff (hn : 2 ≤ n) :
    jointCorner n (manyStrength (manyWeights n)) d ↔
      ∃ i : Fin (n-1), d = manyLevel n i.val := by
  have hn' : 0 < n := by omega
  obtain ⟨hs,hl,hw⟩ := many_square_profile hn' (many_weights_bound _)
  constructor
  · intro hd
    obtain ⟨i,j,hij,he⟩ := joint_corner_locations hn' hn' hs hl hw d hd
    have hu : i < j := (many_weights_strict n).lt_iff_lt.mp hij
    have hv : i.val < n-1 := by omega
    exact ⟨⟨i.val,hv⟩,he.trans (many_level_formula n i)⟩
  · rintro ⟨i,rfl⟩
    exact (many_explicit hn).2 i

theorem joint_six_levels :
    jointCorner 6 (manyStrength (manyWeights 6)) d ↔
      d = 8/1325 ∨ d = 5/827 ∨ d = 13/2148 ∨ d = 9/1486 ∨ d = 28/4621 := by
  rw [joint_many_iff (by decide)]
  change (∃ i : Fin 5, d = manyLevel 6 i.val) ↔ _
  norm_num [Fin.exists_fin_succ,manyLevel]

theorem joint_six_ceiling :
    IsGreatest (floorValues 6 (manyStrength (manyWeights 6))) (1/165) := by
  obtain ⟨hs,hl,_⟩ := many_square_profile (show 0 < 6 by decide) (many_weights_bound _)
  have h := floor_optimum (by decide) (by decide) hs hl
  norm_num [floorTotal,floorTerm,Fin.sum_univ_succ,manyStrength,manyWeights] at h
  exact h

end

section
/-! Closed branch formulas when the scale ratios are large compared with dimension. -/

section LargeWeights

variable {n r : ℕ} {ell h x : Fin r → ℝ} {d y : ℝ} {J : Finset (Fin r)}

def branchMass (ell h : Fin r → ℝ) (J : Finset (Fin r)) :=
  ∑ i ∈ J, ell i * h i

def branchCost (ell h : Fin r → ℝ) (J : Finset (Fin r)) :=
  1 + ∑ i ∈ J, ell i / h i

def branchFloor (ell h : Fin r → ℝ) (J : Finset (Fin r)) :=
  ∑ i ∈ Jᶜ, ell i * (1 + h i)

def branchFixed (ell h : Fin r → ℝ) (J : Finset (Fin r)) :=
  ∑ i ∈ Jᶜ, ell i / (1 + h i)

def branchWeight (ell h : Fin r → ℝ) (J : Finset (Fin r)) (i : Fin r) :=
  if i ∈ J then branchCost ell h J / branchMass ell h J * h i - 1 / h i else 0

def branchActive (h : Fin r → ℝ) (d y : ℝ) :=
  Finset.univ.filter fun i => d * (1 + h i) < y * h i

def branchLevel (ell h : Fin r → ℝ) (J : Finset (Fin r)) :=
  Real.sqrt (branchCost ell h J / branchMass ell h J)

theorem branch_mass_pos (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (hJ : J.Nonempty) :
    0 < branchMass ell h J :=
  Finset.sum_pos (fun i _ => mul_pos (he i) (hh i)) hJ

theorem branch_cost_one (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (J : Finset (Fin r)) :
    1 ≤ branchCost ell h J :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (div_pos (he i) (hh i)).le)

/-- All rows lie above the baseline, including those assigned to the floors. -/
theorem large_level (hn : 0 < n) (he : ∀ i, 0 < ell i) (hsum : ∑ i, ell i = (n:ℝ))
    (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ)) (hJ : J.Nonempty) :
    0 < branchLevel ell h J ∧
    branchLevel ell h J ^ 2 = branchCost ell h J / branchMass ell h J ∧
    1 / (4 * (n:ℝ)) ≤ branchLevel ell h J ∧ ∀ i, 1 ≤ branchLevel ell h J * h i := by
  have h4 : 0 < 4 * (n:ℝ) := by positivity
  have hh (i : Fin r) := h4.trans_le (hb i).1
  have hH := branch_mass_pos he hh hJ
  have hC := branch_cost_one he hh J
  have hbound : branchMass ell h J ≤ (4 * (n:ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ i, ell i * h i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ J) (fun i _ _ => (mul_pos (he i) (hh i)).le)
      _ ≤ ∑ i, ell i * (8 * (n:ℝ)) := Finset.sum_le_sum
        fun i _ => mul_le_mul_of_nonneg_left (hb i).2 (he i).le
      _ ≤ _ := by rw [← Finset.sum_mul,hsum]; nlinarith only [sq_nonneg (n:ℝ)]
  have hv : 0 < branchCost ell h J / branchMass ell h J :=
    div_pos (zero_lt_one.trans_le hC) hH
  have ht : 0 < branchLevel ell h J := Real.sqrt_pos.mpr hv
  have hs : branchLevel ell h J ^ 2 = branchCost ell h J / branchMass ell h J :=
    Real.sq_sqrt hv.le
  have hlo : 1 / (4 * (n:ℝ)) ≤ branchLevel ell h J := by
    rw [← sq_le_sq₀ (div_pos zero_lt_one h4).le ht.le, hs, div_pow, one_pow,
      div_le_div_iff₀ (pow_pos h4 2) hH,one_mul]
    exact hbound.trans (le_mul_of_one_le_left (sq_nonneg _) hC)
  refine ⟨ht,hs,hlo,fun i => ?_⟩
  exact ((div_le_iff₀ h4).mp hlo).trans (mul_le_mul_of_nonneg_left (hb i).1 ht.le)

theorem branch_weight_sum (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i) (hJ : J.Nonempty) :
    (∑ i, ell i * branchWeight ell h J i) = 1 := by
  let b := branchCost ell h J / branchMass ell h J
  calc
    _ = ∑ i ∈ J, (b * (ell i * h i) - ell i / h i) := by
      rw [← Finset.sum_ite_mem_eq J]
      apply Finset.sum_congr rfl
      intro i _
      unfold branchWeight
      split
      · unfold b
        ring
      · exact mul_zero _
    _ = b * branchMass ell h J - ∑ i ∈ J, ell i / h i := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      rfl
    _ = 1 := by
      rw [show b * branchMass ell h J = branchCost ell h J from
        div_mul_cancel₀ _ (branch_mass_pos he hh hJ).ne']
      unfold branchCost
      ring

theorem large_row (hh : ∀ i, 0 < h i) (hy : 0 < y)
    (hx : ∀ i, x i = max (d * (1 + h i)) (y * h i))
    (ha : ∀ i ∈ J, x i = y * h i) (hf : ∀ i ∉ J, x i = d * (1 + h i))
    {θ : ℝ} (ht : 0 < θ) (hs : θ ^ 2 = branchCost ell h J / branchMass ell h J)
    (hl : ∀ i, 1 ≤ θ * h i) (i : Fin r) :
    x i = max (y / θ) (max (y * h i) (d * (1 + h i))) ∧
    scalarStrictCap (h i) d y (y / θ) ≤ branchWeight ell h J i ∧
    branchWeight ell h J i ≤ scalarWeakCap (h i) d y (y / θ) := by
  have hu : y / θ ≤ y * h i := by
    rw [div_le_iff₀ ht,mul_assoc,mul_comm (h i)]
    exact le_mul_of_one_le_right hy.le (hl i)
  refine ⟨?_,?_⟩
  · rw [max_eq_right (le_max_of_le_left hu),max_comm]
    exact hx i
  have hpos : 0 ≤ θ ^ 2 * h i - 1 / h i := by
    rw [sub_nonneg,div_le_iff₀ (hh i)]
    nlinarith only [hl i,sq_nonneg (θ * h i - 1)]
  obtain ⟨_,hsw,_⟩ := scalar_cap_order (h i) d y (y / θ)
  by_cases hi : i ∈ J
  · have hf' : d * (1 + h i) ≤ y * h i :=
      (le_max_left _ _).trans_eq ((hx i).symm.trans (ha i hi))
    have he : branchWeight ell h J i = scalarWeakCap (h i) d y (y / θ) := by
      rw [branchWeight,ite_eq_left hi,scalarWeakCap,ite_eq_left hf',
        threshold_capacity (hh i) hy ht,max_eq_right hpos,hs]
    exact ⟨hsw.trans_eq he.symm,he.le⟩
  · have hf' : y * h i ≤ d * (1 + h i) :=
      (le_max_right _ _).trans_eq ((hx i).symm.trans (hf i hi))
    have he : branchWeight ell h J i = scalarStrictCap (h i) d y (y / θ) := by
      rw [branchWeight,ite_eq_right hi,scalarStrictCap,ite_eq_right hf'.not_gt]
    exact ⟨he.ge,he.trans_le hsw⟩

/-- The selected rows may include any subset of ties. The formula gives
a certificate on each incident branch, including the terminal allocation. -/
theorem large_branch (hn : 0 < n) (he : ∀ i, 0 < ell i) (hsum : ∑ i, ell i = (n:ℝ))
    (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ)) (hy : 0 < y)
    (hx : ∀ i, x i = max (d * (1 + h i)) (y * h i)) (hm : ∑ i, ell i * x i = 1)
    (hJ : J.Nonempty) (ha : ∀ i ∈ J, x i = y * h i) (hf : ∀ i ∉ J, x i = d * (1 + h i)) :
    scalarBudget ell h x d (1 / y) ∧
    scalarCertificate ell h x (branchWeight ell h J) d (1 / y)
      (branchCost ell h J / branchMass ell h J / y ^ 2) := by
  have hh (i : Fin r) : 0 < h i := lt_of_lt_of_le (by positivity) (hb i).1
  obtain ⟨ht,hs,_,hl⟩ := large_level hn he hsum hb hJ
  let θ := branchLevel ell h J
  have hu : 0 < y / θ := div_pos hy ht
  have hrow (i : Fin r) := large_row hh hy hx ha hf ht hs hl i
  have hg := branch_weight_sum he hh hJ
  have hL : (∑ i, ell i * scalarStrictCap (h i) d y (y / θ)) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i).2.1 (he i).le).trans_eq hg
  have hU : 1 ≤ ∑ i, ell i * scalarWeakCap (h i) d y (y / θ) :=
    hg.symm.trans_le (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hrow i).2.2 (he i).le)
  have hm' := (scalar_certificate_clip hh hu hy (fun i => (hrow i).1) hm hL hU).1
  have hv (i : Fin r) := scalar_clip_row (hh i) hu hy (hrow i).1 (hrow i).2
  have hμ : branchCost ell h J / branchMass ell h J / y ^ 2 = 1 / (y / θ) ^ 2 := by
    rw [← hs,div_pow,one_div,inv_div]
  rw [hμ]
  exact ⟨hm',fun i => (hv i).1,hg,fun i => (hv i).2.1,fun i => (hv i).2.2⟩

/-- With strict floor slack one may select precisely the rows above their floors. -/
theorem large_clip (hn : 0 < n) (he : ∀ i, 0 < ell i) (hsum : ∑ i, ell i = (n:ℝ))
    (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ)) (hy : 0 < y)
    (hx : ∀ i, x i = max (d * (1 + h i)) (y * h i)) (hm : ∑ i, ell i * x i = 1)
    (ha : ∃ i, d * (1 + h i) < y * h i) :
    let A := branchActive h d y
    scalarBudget ell h x d (1 / y) ∧
    scalarCertificate ell h x (branchWeight ell h A) d (1 / y)
      (branchCost ell h A / branchMass ell h A / y ^ 2) := by
  obtain ⟨i,hi⟩ := ha
  refine large_branch hn he hsum hb hy hx hm
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩ ?_ ?_
  · intro j hj
    exact (hx j).trans (max_eq_right (Finset.mem_filter.mp hj).2.le)
  · intro j hj
    have hl : ¬d * (1 + h j) < y * h j := fun h' =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    exact (hx j).trans (max_eq_left (le_of_not_gt hl))

/-- The branch containing zero uses its finite endpoint value. -/
def branchPrice (ell h : Fin r → ℝ) (J : Finset (Fin r)) (d : ℝ) :=
  let H := branchMass ell h J
  let C := branchCost ell h J
  let B := branchFloor ell h J
  if d = 0 then C * H else branchFixed ell h J / d + C * H / (1 - B * d)

theorem large_price (he : ∀ i, 0 < ell i) (hh : ∀ i, 0 < h i)
    (hy : 0 < y) (hm : ∑ i, ell i * x i = 1)
    (hJ : J.Nonempty) (ha : ∀ i ∈ J, x i = y * h i) (hf : ∀ i ∉ J, x i = d * (1 + h i)) :
    0 < 1 - branchFloor ell h J * d ∧
    y = (1 - branchFloor ell h J * d) / branchMass ell h J ∧
    scalarPrice ell x (1 / y) = branchPrice ell h J d ∧
    branchCost ell h J / branchMass ell h J / y ^ 2 =
      branchCost ell h J * branchMass ell h J / (1 - branchFloor ell h J * d) ^ 2 := by
  let A := branchFixed ell h J
  let B := branchFloor ell h J
  let H := branchMass ell h J
  let C := branchCost ell h J
  have hH : 0 < H := branch_mass_pos he hh hJ
  have hb : y * H + B * d = 1 := by
    rw [← hm,← Finset.sum_add_sum_compl J]
    unfold H B branchMass branchFloor
    rw [Finset.mul_sum,Finset.sum_mul]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [ha i hi]
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hf i (Finset.mem_compl.mp hi)]
      ring
  have hw : y * H = 1 - B * d := eq_sub_iff_add_eq.mpr hb
  have hq : 0 < 1 - B * d := (mul_pos hy hH).trans_eq hw
  have hy' : y = (1 - B * d) / H := (eq_div_iff hH.ne').mpr hw
  have hv : scalarPrice ell x (1 / y) = A / d + C / y := by
    have h1 : (∑ i ∈ J, ell i / x i) = (∑ i ∈ J, ell i / h i) / y := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ha i hi,div_div,mul_comm]
    have h2 : (∑ i ∈ Jᶜ, ell i / x i) = A / d := by
      unfold A branchFixed
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hf i (Finset.mem_compl.mp hi),div_div,mul_comm]
    rw [scalarPrice,← Finset.sum_add_sum_compl J,h1,h2]
    unfold C branchCost
    ring
  refine ⟨hq,hy',?_,?_⟩
  · rw [hv,hy',div_div_eq_mul_div]
    change A / d + C * H / (1 - B * d) =
      if d = 0 then C * H else A / d + C * H / (1 - B * d)
    split
    · next hz => simp [hz]
    · rfl
  · change C / H / y ^ 2 = C * H / (1 - B * d) ^ 2
    rw [← hw]
    field_simp

/-- Squared trace optimum for a square profile with arbitrary admissible ties. -/
theorem large_square {h x : Fin n → ℝ} {J : Finset (Fin n)}
    (hn : 0 < n) (hb : ∀ i, 4 * (n:ℝ) ≤ h i ∧ h i ≤ 8 * (n:ℝ))
    (hd : 0 ≤ d) (hy : 0 < y) (hx : ∀ i, x i = max (d * (1 + h i)) (y * h i))
    (hm : ∑ i, x i = 1) (hJ : J.Nonempty)
    (ha : ∀ i ∈ J, x i = y * h i) (hf : ∀ i ∉ J, x i = d * (1 + h i)) :
    IsGreatest (jointValues n (manyStrength h) d)
      ((n:ℝ)^2 / branchPrice (fun _ => 1) h J d) := by
  have he (i : Fin n) : 0 < (fun _ : Fin n => (1:ℝ)) i := zero_lt_one
  have hh (i : Fin n) : 0 < h i := lt_of_lt_of_le (by positivity) (hb i).1
  have hm' : ∑ i, (1:ℝ) * x i = 1 := by simpa using hm
  obtain ⟨hv,hg⟩ := large_branch hn he (by simp) hb hy hx hm' hJ ha hf
  have hv' := (large_price he hh hy hm' hJ ha hf).2.2.1
  obtain ⟨hs,hl,hw⟩ := many_square_profile hn hb
  rw [← hv']
  rw [← hw] at hv hg
  exact joint_certificate hn hn hs hl hd hv hg

theorem large_six {x : Fin 6 → ℝ} {J : Finset (Fin 6)} (hd : 0 ≤ d) (hy : 0 < y)
    (hx : ∀ i, x i = max (d * (1 + manyWeights 6 i)) (y * manyWeights 6 i))
    (hm : ∑ i, x i = 1) (hJ : J.Nonempty)
    (ha : ∀ i ∈ J, x i = y * manyWeights 6 i)
    (hf : ∀ i ∉ J, x i = d * (1 + manyWeights 6 i)) :
    IsGreatest (jointValues 6 (manyStrength (manyWeights 6)) d)
      (36 / branchPrice (fun _ => 1) (manyWeights 6) J d) := by
  have hv := large_square (by decide : 0 < 6) (many_weights_bound 6) hd hy hx hm hJ ha hf
  norm_num at hv
  exact hv

end LargeWeights

end

section

/-! Sharpness at every prescribed number of probes. -/

section RedundantCorners

variable {n m p r : ℕ} {s ell h : Fin r → ℝ} {q k : ℝ}

def redundantTrial (n p : ℕ) : ℝ := (p:ℝ) + 1 / (4 * (n:ℝ))

def redundantStep (n p : ℕ) : ℝ :=
  (1 / (p:ℝ) - 1 / redundantTrial n p) / (n:ℝ)

def redundantRow (m p i : ℕ) : ℝ :=
  1 / (p:ℝ) - ((m:ℝ) - i) * redundantStep (m+1) p

def redundantLeverage (m p : ℕ) (i : Fin (m+p)) : ℝ :=
  if i.val < m then 1 else 1 / (p:ℝ)

def redundantWeight (m p : ℕ) (i : Fin (m+p)) : ℝ :=
  redundantRow m p (min i.val m)

def redundantStrength (m p : ℕ) (i : Fin (m+p)) : ℝ :=
  redundantLeverage m p i * (1 + 1 / redundantWeight m p i)

theorem redundant_trial_pos (n : ℕ) (hp : 0 < p) : 0 < redundantTrial n p := by
  unfold redundantTrial
  positivity

theorem redundant_step_pos (hn : 0 < n) (hp : 0 < p) : 0 < redundantStep n p := by
  have hl : (p:ℝ) < redundantTrial n p := by
    unfold redundantTrial
    exact lt_add_of_pos_right _ (by positivity)
  exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hl)) (by positivity)

theorem redundant_row_bounds (hp : 0 < p) {i : ℕ} (hi : i ≤ m) :
    1 / redundantTrial (m+1) p ≤ redundantRow m p i ∧
      redundantRow m p i ≤ 1 / (p:ℝ) := by
  have hs := redundant_step_pos (Nat.succ_pos m) hp
  have hmi : (i:ℝ) ≤ m := by exact_mod_cast hi
  have hn : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
  unfold redundantRow
  refine ⟨?_,sub_le_self _ (mul_nonneg (sub_nonneg.mpr hmi) hs.le)⟩
  have hu : (m:ℝ) - i ≤ ((m+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have he := mul_le_mul_of_nonneg_right hu hs.le
  rw [show ((m+1:ℕ):ℝ) * redundantStep (m+1) p =
    1 / (p:ℝ) - 1 / redundantTrial (m+1) p from mul_div_cancel₀ _ hn] at he
  linarith only [he]

theorem redundant_row_strict (hp : 0 < p) (m : ℕ) : StrictMono (redundantRow m p) := by
  intro i j hij
  have h : (i:ℝ) < j := by exact_mod_cast hij
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right (sub_lt_sub_left h (m:ℝ))
    (redundant_step_pos (Nat.succ_pos m) hp)) _

/-- Collapsing the p equal rows to a single row of total leverage one. -/
theorem redundant_sum (m : ℕ) (hp : 0 < p) (f : ℕ → ℝ) :
    ∑ i : Fin (m+p), redundantLeverage m p i * f (min i.val m) =
      ∑ j : Fin (m+1), f j.val := by
  rw [Fin.sum_univ_add,Fin.sum_univ_castSucc (fun j : Fin (m+1) => f j.val)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · simp [redundantLeverage,i.isLt]
  · have he (i : Fin p) :
        redundantLeverage m p (Fin.natAdd m i) * f (min (Fin.natAdd m i).val m) =
          1 / (p:ℝ) * f m := by
      simp [redundantLeverage,Fin.natAdd]
    simp_rw [he]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fin.val_last]
    field_simp

theorem redundant_profile (m : ℕ) (hp : 0 < p) :
    (∀ i, 1 < redundantStrength m p i) ∧
    floorLevel (m+1) (redundantStrength m p) (redundantLeverage m p) (1+(p:ℝ)) ∧
    jointWeight (redundantStrength m p) (redundantLeverage m p) = redundantWeight m p := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hq := add_pos zero_lt_one hp'
  have hh (i : Fin (m+p)) : 0 < redundantWeight m p i :=
    (one_div_pos.mpr (redundant_trial_pos _ hp)).trans_le
      (redundant_row_bounds hp (min_le_right i.val m)).1
  have he (i : Fin (m+p)) : 0 < redundantLeverage m p i := by
    unfold redundantLeverage
    exact ite_pos zero_lt_one (one_div_pos.mpr hp')
  have ht (i : Fin (m+p)) (hi : ¬ i.val < m) :
      redundantStrength m p i = (1+(p:ℝ)) / p := by
    simp only [redundantStrength,redundantLeverage,ite_eq_right hi,redundantWeight,
      min_eq_right (le_of_not_gt hi),redundantRow,sub_self,zero_mul,sub_zero]
    field_simp
  refine ⟨?_,⟨lt_add_of_pos_right _ hp',?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i.val < m
    · simp only [redundantStrength,redundantLeverage,ite_eq_left hi,one_mul]
      exact lt_add_of_pos_right _ (one_div_pos.mpr (hh i))
    rw [ht i hi,lt_div_iff₀ hp',one_mul]
    exact lt_add_of_pos_left _ zero_lt_one
  · simpa using redundant_sum m hp (fun _ => 1)
  · intro i
    by_cases hi : i.val < m
    · have hl : (p:ℝ) ≤ 1 / redundantWeight m p i := by
        rw [le_div_iff₀ (hh i),mul_comm,← le_div_iff₀ hp']
        exact (redundant_row_bounds hp (min_le_right i.val m)).2
      simp only [redundantStrength,redundantLeverage,ite_eq_left hi,one_mul]
      exact (min_eq_left ((one_le_div hq).mpr (add_le_add le_rfl hl))).symm
    rw [ht i hi,redundantLeverage,ite_eq_right hi,
      show (1+(p:ℝ))/p/(1+p) = 1/p by field_simp]
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
    exact (min_eq_right ((div_le_iff₀ hp').mpr (by simpa using hp1))).symm
  · funext i
    have hl := he i
    have hw := hh i
    rw [jointWeight,redundantStrength,mul_add,mul_one,add_sub_cancel_left]
    field_simp

theorem redundant_bound (hn : 0 < n) (hp : 0 < p)
    (he : ∀ i, 0 < ell i) (hsum : ∑ i, ell i = (n:ℝ))
    (hb : ∀ i, 1 / redundantTrial n p ≤ h i ∧ h i ≤ 1 / (p:ℝ)) (k : ℝ) :
    cornerSum ell h k (redundantTrial n p) ≤ 9/16 := by
  have hp' : 0 < (p:ℝ) := by positivity
  have ht := redundant_trial_pos n hp
  let θ := redundantTrial n p
  have hc : (n:ℝ)*(θ^2*(1/(p:ℝ))-p) = 1/2 + 1/(16*(n:ℝ)*p) := by
    unfold θ redundantTrial
    field_simp
    ring
  have hpos : 0 < θ^2*(1/(p:ℝ))-p :=
    pos_of_mul_pos_right (hc.trans_gt (by positivity)) (by positivity)
  calc
    cornerSum ell h k θ ≤ ∑ i, ell i * (θ^2*(1/(p:ℝ))-p) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (he i).le
      have hi := (one_div_pos.mpr ht).trans_le (hb i).1
      have hu : (p:ℝ) ≤ 1 / h i := by
        rw [le_div_iff₀ hi,mul_comm,← le_div_iff₀ hp']
        exact (hb i).2
      split
      · exact max_le hpos.le (sub_le_sub (mul_le_mul_of_nonneg_left
          (hb i).2 (sq_nonneg θ)) hu)
      exact hpos.le
    _ = 1/2 + 1/(16*(n:ℝ)*p) := by rw [← Finset.sum_mul,hsum,hc]
    _ ≤ 9/16 := by
      have hmul : (1:ℝ) ≤ (n:ℝ)*p := by exact_mod_cast Nat.mul_pos hn hp
      have hu : (1:ℝ)/(16*(n:ℝ)*p) ≤ 1/16 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hmul])
      linarith only [hu]

theorem redundant_corner (m : ℕ) (hp : 0 < p) (i : Fin m) :
    jointCorner (m+1) (redundantStrength m p)
      (cornerLevel (redundantLeverage m p) (redundantWeight m p) (redundantRow m p i.val)) := by
  obtain ⟨hs,hl,hw⟩ := redundant_profile m hp
  have hh (j : Fin (m+p)) : 1 / redundantTrial (m+1) p ≤ redundantWeight m p j ∧
      redundantWeight m p j ≤ 1 / (p:ℝ) :=
    redundant_row_bounds hp (min_le_right j.val m)
  have ht := redundant_trial_pos (m+1) hp
  have hi := (redundant_row_bounds hp i.isLt.le).1
  have hk := (one_div_pos.mpr ht).trans_le hi
  have hθ : 1 / redundantRow m p i.val ≤ redundantTrial (m+1) p := by
    rw [div_le_iff₀ hk,mul_comm,← div_le_iff₀ ht]
    exact hi
  have hs' := fun j => (hs j).le
  refine joint_corner_criterion (Nat.succ_pos m) (by omega) hs' hl hw
    ⟨i.castAdd p,?_⟩ ⟨⟨m,by omega⟩,?_⟩ hθ ?_ ?_
  · simp only [redundantWeight,Fin.val_castAdd,min_eq_left i.isLt.le]
  · simp only [redundantWeight,min_self]
    exact redundant_row_strict hp m i.isLt
  · intro j
    have hu : 1 ≤ redundantTrial (m+1) p * redundantWeight m p j := by
      rw [mul_comm,← div_le_iff₀ ht]
      exact (hh j).1
    rw [cornerRatio,add_div,div_self hk.ne',mul_add,mul_one]
    exact add_le_add hθ hu
  · exact (redundant_bound (Nat.succ_pos m) hp (fun j => (floor_basic hs' hl j).1.1)
      hl.2.1 hh _).trans_lt (by norm_num)

theorem redundant_explicit (m : ℕ) (hp : 0 < p) :
    {d | jointCorner (m+1) (redundantStrength m p) d}.Finite ∧
    {d | jointCorner (m+1) (redundantStrength m p) d}.ncard = m := by
  obtain ⟨hs,hl,hw⟩ := redundant_profile m hp
  have hs' := fun j => (hs j).le
  obtain ⟨hfin,hup⟩ := joint_corner_dimension (Nat.succ_pos m) (by omega) hs'
  let D (i : Fin m) := cornerLevel (redundantLeverage m p) (redundantWeight m p)
    (redundantRow m p i.val)
  have hmono : StrictMono D := by
    intro i j hij
    have hpos (k : Fin (m+p)) := (hw ▸ joint_weight_pos hs' hl :
      ∀ j, 0 < redundantWeight m p j) k
    have hlow := (one_div_pos.mpr (redundant_trial_pos _ hp)).trans_le
      (redundant_row_bounds hp i.isLt.le).1
    refine corner_level_strict (fun k => (floor_basic hs' hl k).1.1)
      hpos hlow (redundant_row_strict hp m (show i.val < j.val from hij)) ⟨⟨m,by omega⟩,?_⟩
    simp only [redundantWeight,min_self]
    exact redundant_row_strict hp m j.isLt
  have hsub : Set.range D ⊆ {d | jointCorner (m+1) (redundantStrength m p) d} := by
    rintro _ ⟨i,rfl⟩
    exact redundant_corner m hp i
  have hlower := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_range_of_injective hmono.injective] at hlower
  exact ⟨hfin,hup.antisymm (by simpa using hlower)⟩

/-- Every admissible pair of dimensions has a design with strictly partial
losses attaining the dimension bound for interior corners. -/
theorem joint_corner_sharp_redundant (hn : 0 < n) (hr : n ≤ r) :
    ∃ s : Fin r → ℝ, (∀ i, 1 < s i) ∧ {d | jointCorner n s d}.Finite ∧
      {d | jointCorner n s d}.ncard = n-1 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨p,hp,he⟩ : ∃ p : ℕ, 0 < p ∧ r = m+p := ⟨r-m,by omega,by omega⟩
    subst r
    exact ⟨redundantStrength m p,(redundant_profile m hp).1,redundant_explicit m hp⟩

def redundantLevel (n p j : ℕ) : ℝ :=
  let δ := redundantStep n p
  let H := 1 / (p:ℝ)
  1 / ((n:ℝ) * (1+H) - δ * n * ((n:ℝ)-1) / 2 +
    δ * j * ((j:ℝ)+1) / (2*(H-(j:ℝ)*δ)))

theorem redundant_term (hp : 0 < p) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    max (1+redundantRow m p j) (cornerRatio (redundantRow m p i) * redundantRow m p j) =
      (1 + 1/(p:ℝ) - ((m:ℝ) - j)*redundantStep (m+1) p) +
      max 0 ((j:ℝ)-i)*redundantStep (m+1) p / redundantRow m p i := by
  have hk := (one_div_pos.mpr (redundant_trial_pos _ hp)).trans_le
    (redundant_row_bounds hp hi).1
  have hs := redundant_step_pos (Nat.succ_pos m) hp
  have he : cornerRatio (redundantRow m p i) * redundantRow m p j =
      1 + redundantRow m p j + ((j:ℝ)-i)*redundantStep (m+1) p / redundantRow m p i := by
    unfold cornerRatio
    field_simp
    unfold redundantRow
    ring
  rw [he,add_sub_assoc]
  rcases le_total (j:ℝ) i with hl|hl
  · rw [max_eq_left (add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hl) hs.le) hk.le)),max_eq_left (sub_nonpos.mpr hl)]
    simp [redundantRow]
  · rw [max_eq_right (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hl) hs.le) hk.le)),
      max_eq_right (sub_nonneg.mpr hl)]
    rfl

/-- The level indexed by j=m−i uses the total leverage of all rows at
the maximum. At j=0 it equals the endpoint. -/
theorem redundant_level_formula (hp : 0 < p) {i : ℕ} (hi : i ≤ m) :
    cornerLevel (redundantLeverage m p) (redundantWeight m p) (redundantRow m p i) =
      redundantLevel (m+1) p (m-i) := by
  let f (j : ℕ) := max (1+redundantRow m p j)
    (cornerRatio (redundantRow m p i) * redundantRow m p j)
  change 1 / (∑ j : Fin (m+p), redundantLeverage m p j * f (min j.val m)) = _
  rw [redundant_sum m hp f]
  unfold f redundantLevel
  have hsum : ∑ j : Fin (m+1), (j.val:ℝ) = ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)-1)/2 := by
    simpa [fun j : Fin (m+1) => max_eq_right (show 0 ≤ (j.val:ℝ) by positivity)]
      using many_ramp_sum (m+1) 0 (Nat.zero_le _)
  simp_rw [redundant_term hp hi,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    ← Finset.sum_mul,Finset.sum_sub_distrib,many_ramp_sum (m+1) i (Nat.le_succ_of_le hi),
    hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hi]
  congr 1
  have hk := (one_div_pos.mpr (redundant_trial_pos _ hp)).trans_le
    (redundant_row_bounds hp hi).1
  unfold redundantRow at hk ⊢
  field_simp
  rw [Nat.cast_succ]
  ring

theorem redundant_levels (m : ℕ) (hp : 0 < p) {j : ℕ} (hj : 0 < j) (hu : j ≤ m) :
    jointCorner (m+1) (redundantStrength m p) (redundantLevel (m+1) p j) := by
  have hc := redundant_corner m hp ⟨m-j,by omega⟩
  simp only [redundant_level_formula hp (show m-j ≤ m by omega),Nat.sub_sub_self hu] at hc
  exact hc

theorem redundant_endpoint (m : ℕ) (hp : 0 < p) :
    redundantLevel (m+1) p 0 =
      1 / floorTotal (redundantStrength m p) (redundantLeverage m p) := by
  obtain ⟨hs,hl,hw⟩ := redundant_profile m hp
  have he := joint_ceiling_sum (fun i => (hs i).le) hl 1
  simp only [hw,one_mul] at he
  have ht := redundant_level_formula hp (le_refl m)
  rw [Nat.sub_self] at ht
  rw [← ht,cornerLevel,← he]
  refine congrArg (fun z : ℝ => 1 / z) (Finset.sum_congr rfl fun i _ => ?_)
  have hk := (one_div_pos.mpr (redundant_trial_pos _ hp)).trans_le
    (redundant_row_bounds hp (le_refl m)).1
  have hle : redundantWeight m p i ≤ redundantRow m p m :=
    (redundant_row_strict hp m).monotone (min_le_right i.val m)
  have hb : cornerRatio (redundantRow m p m) * redundantWeight m p i ≤
      1 + redundantWeight m p i := by
    rw [cornerRatio,div_mul_eq_mul_div,div_le_iff₀ hk]
    linarith only [hle]
  rw [max_eq_left hb]

end RedundantCorners

end

section
/-! Exact gain test for a linear interface correction. In a relaxed
Dirichlet–Neumann step M is the scaled exterior compliance and A is
the discrepancy between the exact and approximate reaction matrices. -/

variable {n r : ℕ} {s θ : Fin r → ℝ} {w : Fin r → Fin n → ℝ}
  {ρ η ε τ : ℝ} {T M A : Fin n → Fin n → ℝ}

def matrixGain (T : Fin n → Fin n → ℝ) (ρ : ℝ) :=
  ∀ x, vectorMass (reactionApply T x) ≤ ρ^2 * vectorMass x

def correctedStep (T M A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :=
  reactionApply T x + reactionApply M (reactionApply A x)

def stepBound (w : Fin r → Fin n → ℝ) (s : Fin r → ℝ) (ρ η ε τ : ℝ) :=
  ∀ θ, spreadBudget θ → ∀ T M A : Fin n → Fin n → ℝ,
    matrixGain T ρ → matrixGain M η → blockLoss A (spreadBlock w s θ) ≤ ε^2 →
    ∀ x, vectorMass (correctedStep T M A x) ≤ (ρ+τ)^2 * vectorMass x

theorem step_triangle {a b : Fin n → ℝ} {c : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 < τ)
    (ha : vectorMass a ≤ ρ^2*c) (hb : vectorMass b ≤ τ^2*c) :
    vectorMass (a+b) ≤ (ρ+τ)^2*c := by
  have h (i : Fin n) :
      ρ*τ*((a+b) i)^2 ≤ (ρ+τ)*τ*(a i)^2 + (ρ+τ)*ρ*(b i)^2 := by
    rw [Pi.add_apply]
    nlinarith only [sq_nonneg (τ*a i-ρ*b i)]
  rcases hρ.eq_or_lt with hρ|hρ
  · rw [← hρ] at ha ⊢
    have hz : a = 0 := by
      have hu := le_antisymm (show vectorMass a ≤ 0 by simpa using ha)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      funext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp hu i (Finset.mem_univ _))
    simpa [hz] using hb
  apply le_of_mul_le_mul_left _ (mul_pos hρ hτ)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hs
  exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq (by ring))

theorem step_forward (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hρ : 0 ≤ ρ) (hε : 0 < ε) (hτ : 0 < τ)
    (hd : directionSafe w s ((η*ε/τ)^2)) : stepBound w s ρ η ε τ := by
  intro θ hθ T M A hT hM hA x
  apply step_triangle hρ hτ (hT x)
  apply (hM _).trans
  have ha := reaction_floor_action hn hr hs hθ (sq_nonneg _) hd A x
  rw [reaction_floor_square] at ha
  have hx : 0 ≤ vectorMass x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu := ha.trans (mul_le_mul_of_nonneg_left hA hx)
  field_simp at hu
  linarith only [hu]

def gainIdentity (n : ℕ) (ρ : ℝ) (i j : Fin n) := ρ * testEye n i j

theorem gain_identity_action (ρ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    reactionApply (gainIdentity n ρ) x i = ρ*x i := by
  simp [reactionApply,gainIdentity,testEye,mul_ite,ite_mul]

theorem gain_identity_mass (ρ : ℝ) (x : Fin n → ℝ) :
    vectorMass (reactionApply (gainIdentity n ρ) x) = ρ^2 * vectorMass x := by
  unfold vectorMass
  simp_rw [gain_identity_action,mul_pow,Finset.mul_sum]

theorem gain_identity (n : ℕ) (ρ : ℝ) : matrixGain (gainIdentity n ρ) ρ :=
  fun x => (gain_identity_mass ρ x).le

def stepRankOne (x : Fin n → ℝ) (c : ℝ) (i j : Fin n) :=
  (c/vectorMass x) * x i * x j

theorem step_rank_action (x v : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    reactionApply (stepRankOne x c) v i =
      c / vectorMass x * x i * (∑ k, x k*v k) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem step_rank_loss (x : Fin n → ℝ) (hx : 0 < vectorMass x)
    (c : ℝ) (w : Fin r → Fin n → ℝ) :
    blockLoss (stepRankOne x c) w = c^2 / vectorMass x * samplePower w x := by
  rw [← reaction_floor_square,reactionLoss,samplePower]
  change (∑ j, vectorMass (reactionApply (stepRankOne x c) (w j))) =
    c^2 / vectorMass x * ∑ j, (∑ k, x k*w j k)^2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold vectorMass at *
  simp_rw [step_rank_action,mul_pow,← Finset.sum_mul,← Finset.mul_sum]
  unfold vectorMass
  field_simp

theorem step_rank_gain (x : Fin n → ℝ) (hx : 0 < vectorMass x)
    (c ρ η : ℝ) :
    vectorMass (correctedStep (gainIdentity n ρ) (gainIdentity n η) (stepRankOne x c) x) =
      (ρ+η*c)^2 * vectorMass x := by
  rw [← gain_identity_mass]
  apply congrArg vectorMass
  funext i
  rw [correctedStep,Pi.add_apply,gain_identity_action,gain_identity_action,
    step_rank_action,gain_identity_action]
  simp_rw [← sq]
  change ρ*x i + η*(c/vectorMass x*x i*vectorMass x) = _
  field_simp

theorem step_reverse (hρ : 0 ≤ ρ) (hη : 0 < η) (hτ : 0 < τ)
    (hb : stepBound w s ρ η ε τ) : directionSafe w s ((η*ε/τ)^2) := by
  intro j x
  by_contra! he
  let u := attenuate w j (s j)
  let P := samplePower u x
  have hp : 0 ≤ P := by unfold P samplePower vectorMass; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := pos_of_mul_pos_right (hp.trans_lt he) (sq_nonneg _)
  have hbase : (τ/η)^2 * P < ε^2 * vectorMass x := by
    change P < (η*ε/τ)^2 * vectorMass x at he
    field_simp at he ⊢
    linarith only [he]
  have hn : ∀ᶠ c in nhdsWithin (τ/η) (Set.Ioi (τ/η)), c^2*P < ε^2*vectorMass x :=
    ((show Continuous (fun c : ℝ => c^2*P) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hbase)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,hc'⟩ := (hn.and (show ∀ᶠ c in nhdsWithin (τ/η) (Set.Ioi (τ/η)),
    τ/η < c from self_mem_nhdsWithin)).exists
  have ha : blockLoss (stepRankOne x c) (spreadBlock w s (testEye r j)) ≤ ε^2 := by
    rw [(spread_vertex w s j).2,step_rank_loss _ hx,div_mul_eq_mul_div,div_le_iff₀ hx]
    exact hc.le
  have hv := hb _ (spread_vertex w s j).1 _ _ _ (gain_identity n ρ)
    (gain_identity n η) ha x
  rw [step_rank_gain _ hx] at hv
  have hi : ρ+τ < ρ+η*c := by linarith only [(div_lt_iff₀ hη).mp hc']
  exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hi (by positivity) (by decide : 2 ≠ 0))
    hx).not_ge hv

/-- A test for all linear discrepancies. The converse only needs
scalar exact steps, scalar compliances and rank-one discrepancies. -/
theorem step_bound_iff (hn : 0 < n) (hr : 0 < r) (hs : ∀ j, 1 ≤ s j)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) :
    stepBound w s ρ η ε τ ↔ directionSafe w s ((η*ε/τ)^2) :=
  ⟨step_reverse hρ hη hτ,step_forward hn hr hs hρ hε hτ⟩

theorem step_geometric (hb : stepBound w s ρ η ε τ)
    (hθ : spreadBudget θ) (hT : matrixGain T ρ) (hM : matrixGain M η)
    (ha : blockLoss A (spreadBlock w s θ) ≤ ε^2)
    (z : ℕ → Fin n → ℝ) (hz : ∀ k, z (k+1) = correctedStep T M A (z k)) (k : ℕ) :
    vectorMass (z k) ≤ ((ρ+τ)^2)^k * vectorMass (z 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hz,pow_succ',mul_assoc]
    exact (hb θ hθ T M A hT hM ha _).trans
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem step_six_iff (hε : 0 < ε) (hτ : 0 < τ) :
    (∃ w : Fin 6 → Fin 6 → ℝ, blockMass w = 1 ∧
      stepBound w (manyStrength (manyWeights 6)) (1/2) (1/4) ε τ) ↔
      Real.sqrt 165 * ε / 4 ≤ τ := by
  have hs := (many_square_profile (show 0 < 6 by decide) (many_weights_bound _)).1
  have hl (w : Fin 6 → Fin 6 → ℝ) := step_bound_iff (w:=w) (by decide) (by decide) hs
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) < 1/4) hε hτ
  have h₁ : 0 < Real.sqrt 165 * ε / 4 := by positivity
  have h₂ : (((1/4)*ε/τ)^2 ≤ 1/165) ↔ Real.sqrt 165 * ε / 4 ≤ τ := by
    rw [← sq_le_sq₀ h₁.le hτ.le,div_pow (Real.sqrt 165 * ε),mul_pow (Real.sqrt 165),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 165)]
    field_simp
  rw [← h₂]
  constructor
  · rintro ⟨w,hm,hw⟩
    exact joint_six_ceiling.2 ⟨w,hm,(hl w).mp hw⟩
  intro h
  obtain ⟨w,hm,hf⟩ := joint_six_ceiling.1
  refine ⟨w,hm,(hl w).mpr ?_⟩
  intro j x
  exact (mul_le_mul_of_nonneg_right h (show 0 ≤ vectorMass x from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hf j x)

def sixScale (i : Fin 6) := (1+manyWeights 6 i)/165
def sixProbe := scaleProbe (testEye 6) sixScale

theorem six_parseval :
    (∀ i k, momentEntry (testEye 6) i k = testEye 6 i k) ∧
    (∀ i, probeMass (testEye 6) i = 1) := by
  constructor
  · intro i k
    simp [momentEntry,testEye,eq_comm]
  intro i
  simp [probeMass,testEye]

theorem six_scale_pos (i : Fin 6) : 0 < sixScale i := by
  unfold sixScale manyWeights
  positivity

theorem six_probe_achieves :
    blockMass sixProbe = 1 ∧ directionSafe sixProbe (manyStrength (manyWeights 6)) (1/165) := by
  obtain ⟨hs,hl,hw⟩ := many_square_profile (show 0 < 6 by decide) (many_weights_bound _)
  constructor
  · change ∑ i, probeMass (scaleProbe (testEye 6) sixScale) i = 1
    rw [Finset.sum_congr rfl fun i _ => scale_mass six_scale_pos six_parseval.2 i]
    norm_num [sixScale, manyWeights,Fin.sum_univ_succ]
  · refine scale_safe hs hl (by norm_num) six_scale_pos ?_ six_parseval.1 six_parseval.2
    intro i
    rw [← joint_weight_floor hs hl,hw,sixScale]
    exact le_of_eq (by ring)

theorem six_probe_sample (j : Fin 6) :
    samplePower (attenuate sixProbe j (manyStrength (manyWeights 6) j)) (testEye 6 j) = 1/165 := by
  have hs := (many_square_profile (show 0 < 6 by decide) (many_weights_bound _)).1
  have ha (i : Fin 6) :
      momentSamples sixProbe (testEye 6 j) i = if i = j then Real.sqrt (sixScale i) else 0 := by
    change (∑ k, testEye 6 j k * sixProbe i k) = _
    simp [testEye,ite_mul,sixProbe,scaleProbe,eq_comm]
  rw [sample_loss _ _ _ (hs j),samplePower,vectorMass]
  simp_rw [ha]
  simp [Real.sq_sqrt (six_scale_pos j).le]
  have hp : 0 < manyWeights 6 j := by unfold manyWeights; positivity
  unfold sixScale manyStrength
  field_simp
  ring

/-- Simultaneous equality in the measured discrepancy and the step gain.
The discrepant map is chosen after the damaged row is specified. -/
theorem six_probe_witness (j : Fin 6) (ε : ℝ) :
    let s := manyStrength (manyWeights 6)
    let v := testEye 6 j
    let A := stepRankOne v (ε*Real.sqrt 165)
    blockLoss A (attenuate sixProbe j (s j)) = ε^2 ∧
      vectorMass (correctedStep (gainIdentity 6 (1/2)) (gainIdentity 6 (1/4)) A v) =
        (1/2+Real.sqrt 165*ε/4)^2 := by
  have hv : vectorMass (testEye 6 j) = 1 := six_parseval.2 j
  have hp := zero_lt_one.trans_eq hv.symm
  dsimp only
  constructor
  · rw [step_rank_loss _ hp,six_probe_sample,hv,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 165)]
    ring
  rw [step_rank_gain _ hp,hv]
  ring

end

section PassiveStep
/-! A scalar nominal iteration and a symmetric positive semidefinite trial reaction.
The matrix A is the discrepancy κI − N. Energies use the Euclidean pairing. -/

variable {n r : ℕ} {s θ : Fin r → ℝ} {w : Fin r → Fin n → ℝ}
  {ρ η κ ε c d g : ℝ} {A : Fin n → Fin n → ℝ}

def stepWork (x y : Fin n → ℝ) := ∑ i, x i * y i

def stepReciprocal (f : (Fin n → ℝ) → Fin n → ℝ) :=
  ∀ x y, stepWork x (f y) = stepWork y (f x)

def passiveDiscrepancy (κ : ℝ) (A : Fin n → Fin n → ℝ) :=
  stepReciprocal (reactionApply A) ∧
    ∀ x, stepWork x (reactionApply A x) ≤ κ * vectorMass x

def passiveGain (ρ η κ c : ℝ) := max (ρ + η * min c κ) (η*c - ρ)

def passiveBound (w : Fin r → Fin n → ℝ) (s : Fin r → ℝ) (ρ η κ ε g : ℝ) :=
  ∀ θ, spreadBudget θ → ∀ A, passiveDiscrepancy κ A →
    blockLoss A (spreadBlock w s θ) ≤ ε^2 →
    ∀ x, vectorMass (correctedStep (gainIdentity n ρ) (gainIdentity n η) A x)
      ≤ g^2 * vectorMass x

theorem step_work_self (x : Fin n → ℝ) : stepWork x x = vectorMass x := by
  simp [stepWork,vectorMass,sq]

theorem step_work_comm (x y : Fin n → ℝ) : stepWork x y = stepWork y x := by
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem step_work_add (x y z : Fin n → ℝ) :
    stepWork (x+y) z = stepWork x z + stepWork y z := by
  simp [stepWork,add_mul,Finset.sum_add_distrib]

theorem step_work_sub (x y z : Fin n → ℝ) :
    stepWork (x-y) z = stepWork x z - stepWork y z := by
  simp [stepWork,sub_mul,Finset.sum_sub_distrib]

theorem step_work_scale (t : ℝ) (x y : Fin n → ℝ) :
    stepWork (t • x) y = t * stepWork x y := by
  simp [stepWork,Finset.mul_sum,mul_assoc]

theorem passive_reaction_iff :
    passiveDiscrepancy κ A ↔
      stepReciprocal (reactionApply (gainIdentity n κ - A)) ∧
      ∀ x, 0 ≤ stepWork x (reactionApply (gainIdentity n κ - A) x) := by
  have h (x y : Fin n → ℝ) :
      stepWork x (reactionApply (gainIdentity n κ - A) y) =
      κ * stepWork x y - stepWork x (reactionApply A y) := by
    have hr : reactionApply (gainIdentity n κ - A) y =
        κ • y - reactionApply A y := by
      funext i
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← gain_identity_action]
      simp [reactionApply,sub_mul,Finset.sum_sub_distrib]
    rw [hr,step_work_comm,step_work_sub,step_work_scale,step_work_comm y,
      step_work_comm (reactionApply A y)]
  unfold passiveDiscrepancy stepReciprocal
  simp_rw [h, step_work_self, sub_nonneg]
  exact and_congr (forall_congr' fun x => forall_congr' fun y => by
    rw [step_work_comm y x,sub_right_inj]) Iff.rfl

theorem step_polarization {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : stepReciprocal f)
    (hb : ∀ x, -g * vectorMass x ≤ stepWork x (f x) ∧
      stepWork x (f x) ≤ g * vectorMass x) (x y : Fin n → ℝ) :
    2 * stepWork x (f y) ≤ g * (vectorMass x + vectorMass y) := by
  have h₁ := (hb (x+y)).2
  have h₂ := (hb (x-y)).1
  rw [step_work_add,hf x,hf y,step_work_add,step_work_add,hf y x] at h₁
  rw [step_work_sub,hf x,hf y,step_work_sub,step_work_sub,hf y x] at h₂
  have hp : vectorMass (x+y) + vectorMass (x-y) =
      2*(vectorMass x + vectorMass y) := by
    simp only [vectorMass,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  linarith only [h₁,h₂,congrArg (fun a => g*a) hp]

theorem step_reciprocal_gain {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : stepReciprocal f) (hg : 0 ≤ g)
    (hb : ∀ x, -g * vectorMass x ≤ stepWork x (f x) ∧
      stepWork x (f x) ≤ g * vectorMass x) (x : Fin n → ℝ) :
    vectorMass (f x) ≤ g^2 * vectorMass x := by
  rcases hg.eq_or_lt with h|h
  · have ha := step_polarization hf hb (f x) x
    rw [step_work_self,← h] at ha
    rw [← h]
    linarith only [ha]
  have ha := step_polarization hf hb (g • x) (f x)
  rw [step_work_scale,hf x,step_work_self] at ha
  have hm : vectorMass (g • x) = g^2*vectorMass x := by
    simp [vectorMass,mul_pow,Finset.mul_sum]
  rw [hm] at ha
  apply le_of_mul_le_mul_left _ h
  linarith only [ha]

theorem step_work_corrected (ρ η : ℝ) (A : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    stepWork x (correctedStep (gainIdentity n ρ) (gainIdentity n η) A y) =
    ρ * stepWork x y + η * stepWork x (reactionApply A y) := by
  unfold stepWork correctedStep
  simp_rw [Pi.add_apply,gain_identity_action,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
    (Finset.sum_congr rfl fun i _ => by ring)

theorem passive_gain_nonneg (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hc : 0 ≤ c) :
    0 ≤ passiveGain ρ η κ c := by
  have ha := mul_nonneg hη (le_min hc hκ)
  have hb := mul_nonneg hη hc
  unfold passiveGain
  exact le_max_iff.mpr (by rcases le_total 0 ρ with h|h
                           · left; linarith
                           · right; linarith)

theorem passive_work_bound (hη : 0 ≤ η) (hc : 0 ≤ c)
    (ha : passiveDiscrepancy κ A) (hm : matrixGain A c)
    (x : Fin n → ℝ) :
    let f := correctedStep (gainIdentity n ρ) (gainIdentity n η) A;
    -passiveGain ρ η κ c * vectorMass x ≤ stepWork x (f x) ∧
    stepWork x (f x) ≤ passiveGain ρ η κ c * vectorMass x := by
  have hx : 0 ≤ vectorMass x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : stepWork x (reactionApply A x)^2 ≤ (c*vectorMass x)^2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (reactionApply A x)).trans
      ((mul_le_mul_of_nonneg_left (hm x) hx).trans_eq (by ring))
  have hu := abs_le.mp (le_of_sq_le_sq (by simpa using hh :
    |stepWork x (reactionApply A x)|^2 ≤ (c*vectorMass x)^2) (mul_nonneg hc hx))
  have hm' : stepWork x (reactionApply A x) ≤ min c κ * vectorMass x := by
    rw [min_mul_of_nonneg _ _ hx]
    exact le_min hu.2 (ha.2 x)
  dsimp only
  rw [step_work_corrected,step_work_self]
  constructor
  · have h := mul_le_mul_of_nonneg_right
      (le_max_right (ρ+η*min c κ) (η*c-ρ)) hx
    unfold passiveGain
    linarith only [h,mul_le_mul_of_nonneg_left hu.1 hη]
  · have h := mul_le_mul_of_nonneg_right
      (le_max_left (ρ+η*min c κ) (η*c-ρ)) hx
    unfold passiveGain
    linarith only [h,mul_le_mul_of_nonneg_left hm' hη]

theorem passive_gain_upper (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ i, 1 ≤ s i) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hd : 0 < d) (he : ε^2 = c^2*d) (hw : directionSafe w s d) :
    passiveBound w s ρ η κ ε (passiveGain ρ η κ c) := by
  intro θ hθ A ha hm x
  have hk : matrixGain A c := by
    intro u
    have hy := reaction_floor_action hn hr hs hθ hd.le hw A u
    rw [reaction_floor_square] at hy
    have hp : 0 ≤ vectorMass u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply le_of_mul_le_mul_left _ hd
    exact hy.trans ((mul_le_mul_of_nonneg_left (hm.trans_eq he) hp).trans_eq (by ring))
  apply step_reciprocal_gain _ (passive_gain_nonneg hκ hη hc)
    (passive_work_bound hη hc ha hk)
  intro u v
  rw [step_work_corrected,step_work_corrected,ha.1 u v,step_work_comm u v]

theorem passive_rank (v : Fin n → ℝ) (hv : 0 < vectorMass v)
    (hκ : 0 ≤ κ) {t : ℝ} (ht : t ≤ κ) :
    passiveDiscrepancy κ (stepRankOne v t) := by
  have hl (x y : Fin n → ℝ) : stepWork x (reactionApply (stepRankOne v t) y) =
      t / vectorMass v * stepWork v x * stepWork v y := by
    unfold stepWork
    simp_rw [step_rank_action]
    rw [Finset.mul_sum (a := t/vectorMass v),Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro x y
    rw [hl,hl]
    ring
  intro x
  rw [hl, mul_assoc,← sq,div_mul_eq_mul_div,div_le_iff₀ hv]
  have h : stepWork v x ^ 2 ≤ vectorMass v * vectorMass x :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left h hκ).trans_eq (by ring))

theorem passive_rank_test (hb : passiveBound w s ρ η κ ε g) (hg : 0 ≤ g)
    (hκ : 0 ≤ κ) (j : Fin r) (x : Fin n → ℝ) (hx : 0 < vectorMass x)
    {t : ℝ} (ht : t ≤ κ)
    (hp : t^2 * samplePower (attenuate w j (s j)) x ≤ ε^2 * vectorMass x) :
    |ρ+η*t| ≤ g := by
  have hm : blockLoss (stepRankOne x t) (spreadBlock w s (testEye r j)) ≤ ε^2 := by
    rw [(spread_vertex w s j).2,step_rank_loss _ hx,div_mul_eq_mul_div,div_le_iff₀ hx]
    exact hp
  have hh := hb _ (spread_vertex w s j).1 _ (passive_rank x hx hκ ht) hm x
  rw [step_rank_gain _ hx] at hh
  exact le_of_sq_le_sq (by rw [sq_abs]; exact le_of_mul_le_mul_right hh hx) hg

theorem passive_sample_bound (hb : passiveBound w s ρ η κ ε g)
    (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (j : Fin r) (x : Fin n → ℝ) (hx : 0 < vectorMass x)
    (hp : c^2 * samplePower (attenuate w j (s j)) x ≤ ε^2 * vectorMass x) :
    passiveGain ρ η κ c ≤ g := by
  have hu : (min c κ)^2 ≤ c^2 := (sq_le_sq₀ (le_min hc hκ) hc).mpr (min_le_left _ _)
  have hq : 0 ≤ samplePower (attenuate w j (s j)) x := by
    unfold samplePower vectorMass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl := passive_rank_test hb hg hκ j x hx (min_le_right c κ)
    ((mul_le_mul_of_nonneg_right hu hq).trans hp)
  have hr := passive_rank_test hb hg hκ j x hx (neg_nonpos.mpr hc |>.trans hκ)
    (by simpa using hp)
  exact max_le ((le_abs_self _).trans hl) (by linarith only [(abs_le.mp hr).1])

theorem passive_floor_failure (hb : passiveBound w s ρ η κ ε g)
    (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hfail : ¬ directionSafe w s d) (he : c^2*d ≤ ε^2) :
    passiveGain ρ η κ c ≤ g := by
  unfold directionSafe at hfail
  push Not at hfail
  obtain ⟨j,x,hx⟩ := hfail
  have hp : 0 ≤ samplePower (attenuate w j (s j)) x := by
    unfold samplePower vectorMass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ vectorMass x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 < vectorMass x := by
    by_contra! hu
    rw [le_antisymm hu hm,mul_zero] at hx
    exact (not_lt_of_ge hp) hx
  apply passive_sample_bound hb hg hκ hc j x hv
  exact (mul_le_mul_of_nonneg_left hx.le (sq_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he hm)

open Filter Topology in
theorem passive_gain_lower (hb : passiveBound w s ρ η κ ε g)
    (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 < d)
    (he : ε^2 = c^2*d) (hm : blockMass w = 1)
    (hd' : IsGreatest (floorValues n s) d) : passiveGain ρ η κ c ≤ g := by
  by_contra! h
  have hc' : Continuous (passiveGain ρ η κ) := by unfold passiveGain; fun_prop
  have hs : ∀ᶠ t in nhdsWithin c (Set.Iio c), g < passiveGain ρ η κ t ∧ 0 < t :=
    ((hc'.continuousAt.eventually (lt_mem_nhds h)).and
      (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨ht,ht0⟩,htc⟩ := (hs.and (show ∀ᶠ t in nhdsWithin c (Set.Iio c),
    t < c from self_mem_nhdsWithin)).exists
  have hp : d < ε^2 / t^2 := by
    rw [he,lt_div_iff₀ (by positivity),mul_comm d]
    exact mul_lt_mul_of_pos_right ((sq_lt_sq₀ ht0.le hc.le).mpr htc) hd
  have hf : ¬ directionSafe w s (ε^2 / t^2) :=
    fun hf => (not_le_of_gt hp) (hd'.2 ⟨w,hm,hf⟩)
  exact (not_le_of_gt ht) (passive_floor_failure hb hg hκ ht0.le hf
    (le_of_eq (by field_simp)))

theorem passive_minimax (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ i, 1 ≤ s i) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hc : 0 < c)
    (hd : 0 < d) (he : ε^2 = c^2*d) (hd' : IsGreatest (floorValues n s) d) :
    IsLeast {g : ℝ | 0 ≤ g ∧ ∃ w : Fin r → Fin n → ℝ, blockMass w = 1 ∧
        passiveBound w s ρ η κ ε g} (passiveGain ρ η κ c) := by
  constructor
  · obtain ⟨w,hm,hw⟩ := hd'.1
    exact ⟨passive_gain_nonneg hκ hη hc.le, w, hm,
      passive_gain_upper hn hr hs hκ hη hc.le hd he hw⟩
  rintro g ⟨hg, w, hm, hw⟩
  exact passive_gain_lower hw hg hκ hc hd he hm hd'

open Filter Topology in
theorem passive_design_iff (hn : 0 < n) (hr : 0 < r)
    (hs : ∀ i, 1 ≤ s i) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hc : 0 < c)
    (hd : 0 < d) (he : ε^2 = c^2*d)
    (hstrict : ∀ t, c < t → passiveGain ρ η κ c < passiveGain ρ η κ t) :
    passiveBound w s ρ η κ ε (passiveGain ρ η κ c) ↔ directionSafe w s d := by
  refine ⟨?_,passive_gain_upper hn hr hs hκ hη hc.le hd he⟩
  intro hb j x
  by_contra! h
  let P := samplePower (attenuate w j (s j)) x
  have hp : 0 ≤ P := by
    unfold P samplePower vectorMass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := pos_of_mul_pos_right (hp.trans_lt h) hd.le
  have hm : c^2 * P < ε^2 * vectorMass x := by
    rw [he,mul_assoc]
    exact mul_lt_mul_of_pos_left h (sq_pos_of_pos hc)
  have hv : ∀ᶠ t in nhdsWithin c (Set.Ioi c), t^2 * P < ε^2 * vectorMass x :=
    ((show Continuous (fun t : ℝ => t^2 * P) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hm)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (hv.and (show ∀ᶠ t in nhdsWithin c (Set.Ioi c),
    c < t from self_mem_nhdsWithin)).exists
  exact (not_le_of_gt (hstrict t ht')) (passive_sample_bound hb
    (passive_gain_nonneg hκ hη hc.le) hκ (hc.le.trans ht'.le) j x hx ht.le)

def passiveSix (c : ℝ) := passiveGain (1/2) (1/4) 1 c

def passiveRadius (c : ℝ) := if c < 1 then c else max 5 c

def passiveFloor (c : ℝ) := if 1 ≤ c ∧ c ≤ 5 then c^2 / 4125 else 1/165

def passiveTrace (c : ℝ) : Set ℝ :=
  {g | ∃ w : Fin 6 → Fin 6 → ℝ, blockMass w = 1 ∧
     protects w (manyStrength (manyWeights 6)) g ∧
     passiveBound w (manyStrength (manyWeights 6)) (1/2) (1/4) 1
       (c/Real.sqrt 165) (passiveSix c)}

theorem passive_six_minimax (hc : 0 < c) :
    IsLeast {g : ℝ | 0 ≤ g ∧ ∃ w : Fin 6 → Fin 6 → ℝ, blockMass w = 1 ∧
      passiveBound w (manyStrength (manyWeights 6)) (1/2) (1/4) 1 (c/Real.sqrt 165) g}
      (passiveSix c) := by
  have hs := (many_square_profile (show 0 < 6 by decide) (many_weights_bound _)).1
  apply passive_minimax (by decide) (by decide) hs (by norm_num) (by norm_num)
    hc (by norm_num) _ joint_six_ceiling
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 165)]
  ring

theorem passive_six_formula (c : ℝ) :
    passiveSix c = if c < 1 then (2+c)/4 else if c ≤ 5 then 3/4 else (c-2)/4 := by
  unfold passiveSix passiveGain
  split_ifs with h h'
  · rw [min_eq_left h.le,max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_gt h),max_eq_left (by linarith)]
    norm_num
  rw [min_eq_right (le_of_not_gt h),max_eq_right (by linarith)]
  ring

theorem passive_rank_path (j : Fin 6) (t : ℝ) (k : ℕ) :
    let v := testEye 6 j
    let z := fun m : ℕ => ((1/2+t/4:ℝ)^m) • v
    z (k+1) = correctedStep (gainIdentity 6 (1/2)) (gainIdentity 6 (1/4))
      (stepRankOne v t) (z k) := by
  dsimp only
  funext i
  rw [correctedStep,Pi.add_apply,gain_identity_action,gain_identity_action,
    step_rank_action, show vectorMass (testEye 6 j) = 1 from six_parseval.2 j]
  simp [testEye,ite_mul, mul_ite, pow_succ]
  split <;> ring

theorem passive_six_zero :
    IsLeast {g : ℝ | 0 ≤ g ∧ ∃ w : Fin 6 → Fin 6 → ℝ, blockMass w = 1 ∧
      passiveBound w (manyStrength (manyWeights 6)) (1/2) (1/4) 1 0 g}
      (passiveSix 0) := by
  have hs := (many_square_profile (show 0 < 6 by decide) (many_weights_bound _)).1
  constructor
  · refine ⟨by norm_num [passive_six_formula],sixProbe,six_probe_achieves.1,?_⟩
    exact passive_gain_upper (by decide) (by decide) hs (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num) six_probe_achieves.2
  rintro g ⟨hg,w,_,hb⟩
  exact passive_sample_bound hb hg (by norm_num) le_rfl 0 (testEye 6 0)
    (show 0 < vectorMass (testEye 6 0) from zero_lt_one.trans_eq (six_parseval.2 0).symm)
    (by norm_num)

theorem passive_six_contraction : passiveSix c < 1 ↔ c < 6 := by
  rw [passive_six_formula]
  split_ifs <;> constructor <;> intro h <;> linarith

theorem passive_six_radius (hc : 0 < c) :
    0 < passiveRadius c ∧ 0 < passiveFloor c ∧
    (c/Real.sqrt 165)^2 = passiveRadius c ^2 * passiveFloor c ∧
    passiveSix (passiveRadius c) = passiveSix c ∧
    ∀ t, passiveRadius c < t → passiveSix (passiveRadius c) < passiveSix t := by
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 165)]
  by_cases hl : c < 1
  · rw [passiveRadius, ite_eq_left hl, passiveFloor, ite_eq_right (by simp [not_le.mpr hl])]
    refine ⟨hc, by norm_num, by ring, rfl, ?_⟩
    intro t ht
    rw [passive_six_formula,passive_six_formula]
    split_ifs <;> linarith
  by_cases hu : c ≤ 5
  · rw [passiveRadius, ite_eq_right hl, max_eq_left hu,passiveFloor,
      ite_eq_left ⟨le_of_not_gt hl,hu⟩]
    refine ⟨by norm_num, by positivity, by ring, ?_, ?_⟩
    · rw [passive_six_formula,passive_six_formula]
      split_ifs <;> linarith
    intro t ht
    rw [passive_six_formula,passive_six_formula]
    split_ifs <;> linarith
  rw [passiveRadius, ite_eq_right hl, max_eq_right (lt_of_not_ge hu).le,
    passiveFloor, ite_eq_right (by simp [hu])]
  refine ⟨hc, by norm_num, by ring, rfl, ?_⟩
  intro t ht
  rw [passive_six_formula,passive_six_formula]
  split_ifs <;> linarith

theorem passive_six_design (hc : 0 < c) (w : Fin 6 → Fin 6 → ℝ) :
    passiveBound w (manyStrength (manyWeights 6)) (1/2) (1/4) 1
      (c/Real.sqrt 165) (passiveSix c) ↔
    directionSafe w (manyStrength (manyWeights 6)) (passiveFloor c) := by
  obtain ⟨hp,hd,he,hg,hu⟩ := passive_six_radius hc
  have hs := (many_square_profile (show 0 < 6 by decide) (many_weights_bound _)).1
  rw [← hg]
  exact passive_design_iff (by decide) (by decide) hs (by norm_num) (by norm_num)
    hp hd he hu

theorem passive_trace_reduction (hc : 0 < c) :
    passiveTrace c = jointValues 6 (manyStrength (manyWeights 6)) (passiveFloor c) := by
  ext g
  simp only [passiveTrace,jointValues,Set.mem_ofPred_eq,passive_six_design hc]

theorem passive_trace_early (hd : 0 ≤ d) (hu : d ≤ 8/1325) :
    IsGreatest (jointValues 6 (manyStrength (manyWeights 6)) d)
      (171007200/927004397) := by
  have hx (i : Fin 6) : 1/159 * manyWeights 6 i =
      max (d * (1 + manyWeights 6 i)) (1/159 * manyWeights 6 i) := by
    symm
    apply max_eq_right
    have h : 24 ≤ manyWeights 6 i := by
      norm_num [manyWeights]
    nlinarith only [h,hu,mul_le_mul_of_nonneg_right hu (show 0 ≤ manyWeights 6 i by linarith)]
  have hm : ∑ i, 1/159 * manyWeights 6 i = 1 := by
    norm_num [manyWeights,Fin.sum_univ_succ]
  have hf := large_six hd (show (0:ℝ) < 1/159 by norm_num) hx hm
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 6)).Nonempty)
    (fun _ _ => rfl) (by simp)
  have hp : 36 / branchPrice (fun _ => 1) (manyWeights 6) Finset.univ d =
      171007200/927004397 := by
    unfold branchPrice
    split <;> norm_num [branchMass,branchCost,branchFloor,branchFixed,manyWeights,Fin.sum_univ_succ]
  rwa [hp] at hf

theorem passive_trace_ceiling :
    IsGreatest (jointValues 6 (manyStrength (manyWeights 6)) (1/165))
      (17100720/92932807) := by
  let y : ℝ := 30 / (165*29)
  let x := fun i => 1/165 * (1+manyWeights 6 i)
  have hx (i : Fin 6) : x i = max (1/165 * (1 + manyWeights 6 i)) (y * manyWeights 6 i) := by
    symm
    exact max_eq_left (by fin_cases i <;> norm_num [y,manyWeights])
  have hm : ∑ i, x i = 1 := by norm_num [x,manyWeights,Fin.sum_univ_succ]
  have hf := large_six (by norm_num) (show 0 < y by norm_num [y]) hx hm
    (Finset.singleton_nonempty 5) (by intro i hi; simp at hi; subst i; norm_num [x,y,manyWeights])
    (fun _ _ => rfl)
  have hp : 36 / branchPrice (fun _ => 1) (manyWeights 6) {5} (1/165) =
      17100720/92932807 := by
    have h (f : Fin 6 → ℝ) : ∑ i ∈ ({5} : Finset (Fin 6))ᶜ, f i =
        ∑ i, f i - f 5 := by
      rw [eq_sub_iff_add_eq,add_comm,← Finset.sum_singleton f 5,Finset.sum_add_sum_compl]
    norm_num [branchPrice,branchMass,branchCost,branchFloor,branchFixed,h,
      manyWeights,Fin.sum_univ_succ]
  rwa [hp] at hf

theorem passive_trace_outside (hc : 0 < c) (h : c < 1 ∨ 5 < c) :
    IsGreatest (passiveTrace c) (17100720/92932807) := by
  rw [passive_trace_reduction hc,passiveFloor,ite_eq_right (by rcases h with h|h <;> intro p <;> linarith [p.1,p.2])]
  exact passive_trace_ceiling

theorem passive_trace_top (hc : 1 ≤ c) (hu : c^2/4125 ≤ 8/1325) :
    IsGreatest (passiveTrace c) (171007200/927004397) := by
  have he : c ≤ 5 := by nlinarith
  rw [passive_trace_reduction (by linarith : 0 < c),passiveFloor,ite_eq_left ⟨hc,he⟩]
  exact passive_trace_early (by positivity) hu

theorem passive_trace_jump :
    (∀ c : ℝ, 0 < c → c < 1 → IsGreatest (passiveTrace c) (17100720/92932807)) ∧
    IsGreatest (passiveTrace 1) (171007200/927004397) ∧
    (1:ℝ) - (17100720/92932807) / (171007200/927004397) = 211243/84484370 ∧
    (17100720:ℝ)/92932807 < 171007200/927004397 := by
  exact ⟨fun _ hc hu => passive_trace_outside hc (.inl hu),
    passive_trace_top le_rfl (by norm_num), by norm_num, by norm_num⟩

open Filter Topology in
theorem passive_trace_discontinuous {f : ℝ → ℝ}
    (hf : ∀ c, 0 < c → IsGreatest (passiveTrace c) (f c)) :
    ¬ ContinuousAt f 1 := by
  intro h
  obtain ⟨hl,hr,_,hgap⟩ := passive_trace_jump
  have hv : 17100720/92932807 < f 1 := hgap.trans_eq (hr.unique (hf 1 zero_lt_one))
  have hi : ∀ᶠ t in nhdsWithin (1:ℝ) (Set.Iio 1), 17100720/92932807 < f t ∧ 0 < t :=
    ((h.eventually (lt_mem_nhds hv)).and (lt_mem_nhds zero_lt_one)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨ht,hp⟩,hu⟩ := (hi.and (show ∀ᶠ t in nhdsWithin (1:ℝ) (Set.Iio 1),
    t < 1 from self_mem_nhdsWithin)).exists
  exact ht.ne ((hl t hp hu).unique (hf t hp))

theorem passive_trace_exists (hc : 0 < c) :
    ∃ G, IsGreatest (passiveTrace c) G := by
  rw [passive_trace_reduction hc]
  obtain ⟨hs,hl,hw⟩ := many_square_profile (show 0 < 6 by decide) (many_weights_bound _)
  have hu : passiveFloor c ≤ 1 / floorTotal (manyStrength (manyWeights 6)) (fun _ => 1) := by
    have hk := (floor_optimum (by decide : 0 < 6) (by decide : 0 < 6) hs hl).unique joint_six_ceiling
    rw [hk]
    unfold passiveFloor
    split
    · rename_i h
      nlinarith [h.1,h.2]
    exact le_rfl
  obtain ⟨x,t,_,_,_,_,hg⟩ := joint_support (by decide) (by decide) hs hl
    (passive_six_radius hc).2.1.le hu
  exact ⟨_,hg⟩

def passiveAt (z : ℝ) := passiveTrace (5*Real.sqrt z)

def passiveSupport (z G m : ℝ) :=
  ∀ y g, 1/25 ≤ y → y ≤ 1 → 0 < g → g ∈ passiveAt y → g ≤ G + m*(y-z)

def passiveCorner (z : ℝ) :=
  1/25 < z ∧ z < 1 ∧ ∃ G a b, 0 < G ∧ IsGreatest (passiveAt z) G ∧
    passiveSupport z G a ∧ passiveSupport z G b ∧ a ≠ b

theorem passive_plateau {z : ℝ} (hl : 1/25 ≤ z) (hu : z ≤ 1) :
    passiveAt z = jointValues 6 (manyStrength (manyWeights 6)) (z/165) := by
  have hz : 0 < z := by linarith
  have h := Real.sq_sqrt hz.le
  have h₁ : 1 ≤ 5*Real.sqrt z := by nlinarith [Real.sqrt_nonneg z]
  have h₂ : 5*Real.sqrt z ≤ 5 := by nlinarith
  rw [passiveAt,passive_trace_reduction (by positivity),passiveFloor,ite_eq_left ⟨h₁,h₂⟩,
    mul_pow,h]
  ring_nf

theorem passive_support_restrict {z G m : ℝ}
    (h : jointTangent 6 (manyStrength (manyWeights 6)) (z/165) G m) :
    passiveSupport z G (m/165) := by
  intro y g hl hu hg hm
  rw [passive_plateau hl hu] at hm
  exact (h _ _ (by linarith) hg hm).trans_eq (by ring)

theorem passive_support_extend {z G m : ℝ} (hl : 1/25 < z) (hu : z < 1)
    (hm : IsGreatest (passiveAt z) G) (hp : passiveSupport z G m) :
    jointTangent 6 (manyStrength (manyWeights 6)) (z/165) G (165*m) := by
  have hk := passive_trace_early (show (0:ℝ) ≤ (1/25)/165 by norm_num) (by norm_num)
  have hb := hk.1
  rw [← passive_plateau le_rfl (by norm_num)] at hb
  have hr := hp (1/25) _ le_rfl (by norm_num) (by norm_num) hb
  rw [passive_plateau hl.le hu.le] at hm
  obtain ⟨w,hw,ht,hd⟩ := hm.1
  have hG : G ≤ 171007200/927004397 := by
    apply hk.2
    refine ⟨w,hw,ht,?_⟩
    intro i x
    exact (mul_le_mul_of_nonneg_right (by linarith : (1/25)/165 ≤ z/165)
      (show 0 ≤ vectorMass x from Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hd i x)
  have hn : m ≤ 0 := by
    by_contra! hh
    linarith only [hG,hr,mul_neg_of_pos_of_neg hh (sub_neg.mpr hl)]
  intro e g he hg' h
  by_cases h₁ : 1/25 ≤ 165*e
  · have h₂ : 165*e ≤ 1 := by
      obtain ⟨v,hv,_,hfloor⟩ := h
      linarith only [joint_six_ceiling.2 ⟨v,hv,hfloor⟩]
    have hj : g ∈ passiveAt (165*e) := by
      rw [passive_plateau h₁ h₂,show 165*e/165 = e by ring]
      exact h
    exact (hp _ _ h₁ h₂ hg' hj).trans_eq (by ring)
  have hy := (passive_trace_early he (by linarith)).2 h
  linarith only [hr,hy,mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (not_le.mp h₁).le)]

theorem passive_corner_transfer {z : ℝ} (hl : 1/25 < z) (hu : z < 1) :
    passiveCorner z ↔ jointCorner 6 (manyStrength (manyWeights 6)) (z/165) := by
  constructor
  · rintro ⟨_,_,G,a,b,hg,hm,ha,hb,hab⟩
    have h := hm
    rw [passive_plateau hl.le hu.le] at h
    exact ⟨by linarith,⟨1/165,_,by linarith,by norm_num,passive_trace_ceiling.1⟩,
      G,165*a,165*b,hg,h,passive_support_extend hl hu hm ha,
      passive_support_extend hl hu hm hb,fun hh => hab (by linarith)⟩
  rintro ⟨_,_,G,a,b,hg,hm,ha,hb,hab⟩
  rw [← passive_plateau hl.le hu.le] at hm
  exact ⟨hl,hu,G,a/165,b/165,hg,hm,passive_support_restrict ha,
    passive_support_restrict hb,fun hh => hab (by linarith)⟩

theorem passive_five_corners {z : ℝ} :
    passiveCorner z ↔
      z = 165*(8/1325) ∨ z = 165*(5/827) ∨ z = 165*(13/2148) ∨
      z = 165*(9/1486) ∨ z = 165*(28/4621) := by
  constructor
  · intro h
    have ha := (passive_corner_transfer h.1 h.2.1).mp h
    rw [joint_six_levels] at ha
    rcases ha with h|h|h|h|h
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (.inl (by linarith)))
    · exact .inr (.inr (.inr (.inl (by linarith))))
    exact .inr (.inr (.inr (.inr (by linarith))))
  intro h
  rw [passive_corner_transfer (show 1/25 < z by rcases h with h|h|h|h|h <;> linarith)
    (by rcases h with h|h|h|h|h <;> linarith),joint_six_levels]
  rcases h with h|h|h|h|h <;> subst z <;> norm_num

/-! Changing the relaxation parameter. The endpoints give the classical
Richardson choice after minimization over the measured designs. -/

def passiveRate (c ω : ℝ) := max (1-ω*(2-min c 1)) (ω*(2+c)-1)
def passiveRelax (c : ℝ) := 2/(4+c-min c 1)
def passiveBest (c : ℝ) := (c+min c 1)/(4+c-min c 1)

theorem passive_rate_minimax (hc : 0 < c) {ω : ℝ} (hω : 0 ≤ ω) :
    IsLeast {g : ℝ | 0 ≤ g ∧ ∃ w : Fin 6 → Fin 6 → ℝ, blockMass w = 1 ∧
      passiveBound w (manyStrength (manyWeights 6)) (1-2*ω) ω 1 (c/Real.sqrt 165) g}
      (passiveRate c ω) := by
  have h : passiveRate c ω = passiveGain (1-2*ω) ω 1 c := by
    unfold passiveRate passiveGain
    congr 1 <;> ring
  rw [h]
  have hs := (many_square_profile (show 0 < 6 by decide) (many_weights_bound _)).1
  apply passive_minimax (by decide) (by decide) hs (by norm_num) hω
    hc (by norm_num) _ joint_six_ceiling
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 165)]
  ring

theorem passive_balance (hc : 0 < c) :
    0 < passiveRelax c ∧ passiveBest c < 1 ∧
    1-passiveRelax c*(2-min c 1) = passiveBest c ∧
    passiveRelax c*(2+c)-1 = passiveBest c := by
  have hd : 0 < 4+c-min c 1 := by linarith [min_le_right c 1]
  unfold passiveRelax passiveBest
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_lt_iff₀ hd]
    linarith [min_le_right c 1]
  · field_simp
    ring
  field_simp
  ring

theorem passive_optimal_relaxation (hc : 0 < c) (ω : ℝ) :
    passiveBest c ≤ passiveRate c ω ∧
    (passiveRate c ω = passiveBest c ↔ ω = passiveRelax c) := by
  obtain ⟨_,_,hl,hr⟩ := passive_balance hc
  have he : passiveRate c (passiveRelax c) = passiveBest c := by
    rw [passiveRate,hl,hr,max_self]
  have hs (h : ω ≠ passiveRelax c) : passiveBest c < passiveRate c ω := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [← hl]
      exact lt_max_of_lt_left (by
        linarith only [mul_lt_mul_of_pos_right h (show 0 < 2-min c 1 by
          linarith [min_le_right c 1])])
    rw [← hr]
    exact lt_max_of_lt_right (by linarith only [mul_lt_mul_of_pos_right h (show 0 < 2+c by positivity)])
  by_cases h : ω = passiveRelax c
  · rw [h,he]
    simp
  exact ⟨(hs h).le,iff_of_false (hs h).ne' h⟩

theorem passive_relaxed_example :
    passiveSix 6 = 1 ∧ passiveRelax 6 = 2/9 ∧ passiveRate 6 (2/9) = 7/9 := by
  norm_num [passive_six_formula,passiveRelax,passiveRate]

/-! A nonreciprocal trial reaction of strictly positive work. -/
def stepShear (i j : Fin 6) := (9/5) * testEye 6 1 i * testEye 6 0 j
def shearInput (i : Fin 6) := 2 * testEye 6 0 i + testEye 6 1 i

theorem shear_action (x : Fin 6 → ℝ) (i : Fin 6) :
    reactionApply stepShear x i = 9/5 * testEye 6 1 i * x 0 := by
  simp [stepShear,reactionApply,testEye,mul_ite,ite_mul]

theorem shear_positive_work (x : Fin 6 → ℝ) :
    vectorMass x / 10 ≤ stepWork x (reactionApply (gainIdentity 6 1 - stepShear) x) := by
  have ht (i : Fin 6) : reactionApply (gainIdentity 6 1 - stepShear) x i =
      x i - (9/5)*testEye 6 1 i*x 0 := by
    rw [← shear_action]
    have hm := gain_identity_action 1 x i
    simp only [one_mul] at hm
    rw [show reactionApply (gainIdentity 6 1 - stepShear) x i =
      reactionApply (gainIdentity 6 1) x i - reactionApply stepShear x i by
        simp [reactionApply,sub_mul,Finset.sum_sub_distrib],hm]
  norm_num [stepWork,vectorMass,ht,testEye,Fin.sum_univ_succ]
  nlinarith only [sq_nonneg (x 0-x 1),sq_nonneg (x 2),sq_nonneg (x 3),
    sq_nonneg (x 4),sq_nonneg (x 5)]

theorem shear_not_reciprocal :
    ¬ stepReciprocal (reactionApply stepShear) := by
  intro h
  have ht := h (testEye 6 1) (testEye 6 0)
  norm_num [stepWork,shear_action,testEye,Fin.sum_univ_succ] at ht

theorem shear_loss (w : Fin 6 → Fin 6 → ℝ) :
    blockLoss stepShear w = (9/5)^2 * samplePower w (testEye 6 0) := by
  change (∑ j, vectorMass (reactionApply stepShear (w j))) = _
  unfold samplePower vectorMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  norm_num [shear_action,testEye,Fin.sum_univ_succ,momentSamples]
  ring

theorem shear_counterexample :
    blockLoss stepShear (attenuate sixProbe 0 (manyStrength (manyWeights 6) 0)) =
      (9/5)^2/165 ∧
    vectorMass (correctedStep (gainIdentity 6 (1/2)) (gainIdentity 6 (1/4))
      stepShear shearInput) = 74/125 * vectorMass shearInput ∧
    passiveSix (9/5)^2 < 74/125 := by
  rw [shear_loss,six_probe_sample]
  norm_num [vectorMass,correctedStep,gain_identity_action,shear_action,shearInput,
    testEye,Fin.sum_univ_succ,passive_six_formula]

end PassiveStep

section NestedReaction

/-! Signed defects for an inexact reaction followed by an inexact exterior solve.
The equivalence below retains the existence-of-limit assumption of (15) in
Birken, arXiv:1309.7766v2, pp. 6–7. -/
open Filter Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  {F : X → Y} {S : Y → X} {x : ℕ → X} {u z : X} {a : ℕ → Y} {b : ℕ → X}
  {p q : ℝ}

def nestedDefect (F : X → Y) (S : Y → X) (x : ℕ → X)
    (a : ℕ → Y) (b : ℕ → X) (k : ℕ) :=
  S (F (x k) + a k) + b k - S (F (x k))

theorem nested_fixed_unique (hq : 0 ≤ q) (hc : p*q < 1)
    (hf : ∀ x y, ‖F x - F y‖ ≤ p * ‖x-y‖)
    (hs : ∀ x y, ‖S x - S y‖ ≤ q * ‖x-y‖)
    (hu : S (F u) = u) (hz : S (F z) = z) : z = u := by
  have h := (hs (F z) (F u)).trans (mul_le_mul_of_nonneg_left (hf z u) hq)
  rw [hz,hu] at h
  by_contra hn
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  linarith only [h,mul_pos (sub_pos.mpr hc) ha]

theorem nested_defect_limit (hf : Continuous F) (hs : Continuous S)
    (hx : ∀ k, x (k+1) = S (F (x k) + a k) + b k)
    (hl : Tendsto x atTop (𝓝 z)) :
    Tendsto (nestedDefect F S x a b) atTop (𝓝 (z-S (F z))) := by
  have he : nestedDefect F S x a b = fun k => x (k+1)-S (F (x k)) := by
    funext k
    rw [nestedDefect,hx]
  rw [he]
  exact ((tendsto_add_atTop_iff_nat 1).mpr hl).sub
    ((hs.comp hf).continuousAt.tendsto.comp hl)

theorem nested_limit_iff (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : p*q < 1)
    (hf : ∀ x y, ‖F x - F y‖ ≤ p * ‖x-y‖)
    (hs : ∀ x y, ‖S x - S y‖ ≤ q * ‖x-y‖)
    (hu : S (F u) = u)
    (hx : ∀ k, x (k+1) = S (F (x k) + a k) + b k)
    (hl : Tendsto x atTop (𝓝 z)) :
    z = u ↔ Tendsto (nestedDefect F S x a b) atTop (𝓝 0) := by
  have hf' : LipschitzWith ⟨p,hp⟩ F := LipschitzWith.of_dist_le_mul
    (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact hf x y)
  have hs' : LipschitzWith ⟨q,hq⟩ S := LipschitzWith.of_dist_le_mul
    (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact hs x y)
  have ht := nested_defect_limit hf'.continuous hs'.continuous hx hl
  constructor
  · rintro rfl
    simpa only [hu,sub_self] using ht
  intro h
  exact nested_fixed_unique hq hc hf hs hu (sub_eq_zero.mp (tendsto_nhds_unique ht h)).symm

theorem nested_decay_suffices (hf : Continuous F) (hs : Continuous S)
    (hl : Tendsto x atTop (𝓝 z)) (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (nestedDefect F S x a b) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => F (x k)) atTop (𝓝 (F z)) :=
    hf.continuousAt.tendsto.comp hl
  have he : Tendsto (fun k => S (F (x k) + a k)) atTop (𝓝 (S (F z))) :=
    hs.continuousAt.tendsto.comp (by simpa only [add_zero] using ht.add ha)
  have hu : Tendsto (fun k => S (F (x k))) atTop (𝓝 (S (F z))) :=
    hs.continuousAt.tendsto.comp ht
  unfold nestedDefect
  simpa only [add_zero,sub_self] using (he.add hb).sub hu

theorem nested_separate_iff (hf : Continuous F) (hs : Continuous S)
    (hl : Tendsto x atTop (𝓝 z)) {C : ℝ}
    (h : ∀ k, ‖a k‖ + ‖b k‖ ≤ C * ‖nestedDefect F S x a b k‖) :
    Tendsto (nestedDefect F S x a b) atTop (𝓝 0) ↔
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  refine ⟨fun ht => ?_, fun h' => nested_decay_suffices hf hs hl h'.1 h'.2⟩
  have hu : Tendsto (fun k => C * ‖nestedDefect F S x a b k‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using ht.norm.const_mul C
  constructor
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (le_add_of_nonneg_right (norm_nonneg _)).trans (h k)) hu)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (le_add_of_nonneg_left (norm_nonneg _)).trans (h k)) hu)

def nestedLeft (x : ℝ) := x/2
def nestedRight (y : ℝ) := -y/2
def nestedBias (a b : ℝ) := (4*b-2*a)/5
def nestedPath (u a b : ℝ) (k : ℕ) :=
  nestedBias a b + (-1/4:ℝ)^k * (u-nestedBias a b)

theorem nested_half_maps :
    (∀ x y, ‖nestedLeft x - nestedLeft y‖ ≤ (1/2:ℝ)*‖x-y‖) ∧
    (∀ x y, ‖nestedRight x - nestedRight y‖ ≤ (1/2:ℝ)*‖x-y‖) ∧
    (1/2:ℝ)*(1/2) < 1 ∧ nestedRight (nestedLeft 0) = 0 := by
  refine ⟨?_,?_,by norm_num,by norm_num [nestedLeft,nestedRight]⟩
  · intro x y
    rw [show nestedLeft x - nestedLeft y = (1/2:ℝ)*(x-y) by unfold nestedLeft; ring,
      norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  intro x y
  rw [show nestedRight x - nestedRight y = -((1/2:ℝ)*(x-y)) by unfold nestedRight; ring,
    norm_neg,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

theorem nested_path_exact (u a b : ℝ) :
    nestedPath u a b 0 = u ∧
    (∀ k, nestedPath u a b (k+1) =
      nestedRight (nestedLeft (nestedPath u a b k) + a) + b) ∧
    Tendsto (nestedPath u a b) atTop (𝓝 (nestedBias a b)) := by
  refine ⟨by simp [nestedPath],?_,?_⟩
  · intro k
    unfold nestedPath nestedBias nestedRight nestedLeft
    rw [pow_succ]
    ring
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(-1/4:ℝ)‖ < 1 by norm_num)
  unfold nestedPath
  simpa only [zero_mul,add_zero] using
    (ht.mul_const (u-nestedBias a b)).const_add (nestedBias a b)

theorem nested_exact_bias (u a b : ℝ) :
    Tendsto (nestedPath u a b) atTop (𝓝 0) ↔ b = a/2 := by
  have ht := (nested_path_exact u a b).2.2
  constructor
  · intro h
    have hb := tendsto_nhds_unique ht h
    unfold nestedBias at hb
    linarith
  intro h
  rwa [show nestedBias a b = 0 by unfold nestedBias; linarith] at ht

theorem nested_counterexample (u : ℝ) :
    ∃ x a b : ℕ → ℝ, x 0 = u ∧ (∀ k, 0 < a k ∧ 0 < b k) ∧
      (∀ k, x (k+1) = nestedRight (nestedLeft (x k) + a k) + b k) ∧
      Tendsto x atTop (𝓝 0) ∧ ¬ Tendsto a atTop (𝓝 0) ∧ ¬ Tendsto b atTop (𝓝 0) := by
  obtain ⟨hi,hs,_⟩ := nested_path_exact u 1 (1/2)
  refine ⟨nestedPath u 1 (1/2),fun _ => 1,fun _ => 1/2,hi,
    fun _ => ⟨zero_lt_one,by norm_num⟩,hs,(nested_exact_bias ..).mpr rfl,?_,?_⟩
  · intro ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  intro ht
  have h : (1/2:ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at h


section Paired

variable [NormedSpace ℝ X] {y : ℕ → X}

theorem nested_pair_outer_bound
    (hs : ∀ v w, ‖S v - S w‖ ≤ q * ‖v-w‖)
    (hx : ∀ k, x (k+1) = S (F (x k) + a k) + b k)
    (hy : ∀ k, y (k+1) = S (F (y k) + a k) + (-b k)) (k : ℕ) :
    2 * ‖b k‖ ≤ ‖x (k+1) - y (k+1)‖ + q * ‖F (x k)-F (y k)‖ := by
  have hh : (2:ℝ) • b k =
      (x (k+1) - y (k+1)) - (S (F (x k)+a k) - S (F (y k)+a k)) := by
    rw [hx,hy,two_smul]
    abel
  rw [show 2 * ‖b k‖ = ‖(2:ℝ) • b k‖ by rw [norm_smul]; norm_num,hh]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (by
    simpa only [add_sub_add_right_eq_sub] using hs (F (x k)+a k) (F (y k)+a k)))

omit [NormedSpace ℝ X] in
theorem nested_pair_inner_bound {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v w, ‖F v-F w‖ ≤ p * ‖v-w‖)
    (hinv : ∀ v w, ‖v-w‖ ≤ C * ‖S v - S w‖)
    (hu : S (F u) = u) (hx : ∀ k, x (k+1) = S (F (x k) + a k) + b k) (k : ℕ) :
    ‖a k‖ ≤ C * (‖x (k+1) - u‖ + ‖b k‖) + p * ‖x k - u‖ := by
  have hd : S (F (x k)+a k) - S (F u) = x (k+1) - u - b k := by
    rw [hx,hu]
    abel
  calc
    ‖a k‖ = ‖(F (x k) + a k - F u) - (F (x k) - F u)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
      ((hinv _ _).trans (mul_le_mul_of_nonneg_left
        (by rw [hd]; exact norm_sub_le _ _) hC)) (hf _ _))

theorem nested_pair_outer (hf : Continuous F)
    (hs : ∀ v w, ‖S v - S w‖ ≤ q * ‖v-w‖)
    (hx : ∀ k, x (k+1) = S (F (x k) + a k) + b k)
    (hy : ∀ k, y (k+1) = S (F (y k) + a k) + (-b k))
    (hl : Tendsto x atTop (𝓝 u)) (hr : Tendsto y atTop (𝓝 u)) :
    Tendsto b atTop (𝓝 0) := by
  have hd : Tendsto (fun k => q * ‖F (x k) - F (y k)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,norm_zero,mul_zero] using
      ((hf.continuousAt.tendsto.comp hl).sub (hf.continuousAt.tendsto.comp hr)).norm.const_mul q
  have ht : Tendsto (fun k => S (F (x k)+a k)-S (F (y k)+a k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
      simpa only [add_sub_add_right_eq_sub] using hs (F (x k)+a k) (F (y k)+a k)) hd
  have hn : Tendsto (fun k => x (k+1) - y (k+1)) atTop (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hl).sub
      ((tendsto_add_atTop_iff_nat 1).mpr hr)
  have he : Tendsto (fun k => (2:ℝ) • b k) atTop (𝓝 0) := by
    have h (k : ℕ) : (2:ℝ) • b k =
        (x (k+1)-y (k+1)) - (S (F (x k)+a k)-S (F (y k)+a k)) := by
      rw [hx,hy,two_smul]
      abel
    simp_rw [h]
    simpa only [sub_self] using hn.sub ht
  have hb := he.const_smul (1/2:ℝ)
  simpa only [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,smul_zero] using hb

omit [NormedSpace ℝ X] in
theorem nested_pair_inner (hf : Continuous F) (hS : Continuous S)
    {C : ℝ} (hinv : ∀ v w, ‖v-w‖ ≤ C * ‖S v - S w‖)
    (hx : ∀ k, x (k+1) = S (F (x k) + a k) + b k)
    (hl : Tendsto x atTop (𝓝 u)) (hu : S (F u) = u)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have he := ((tendsto_add_atTop_iff_nat 1).mpr hl).sub hb
  have ht : Tendsto (fun k => S (F (x k)+a k)) atTop (𝓝 u) := by
    simpa only [hx,add_sub_cancel_right,sub_zero] using he
  have hd : Tendsto (fun k => C * ‖S (F (x k)+a k)-S (F (x k))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,hu,sub_self,norm_zero,mul_zero] using
      (ht.sub ((hS.comp hf).continuousAt.tendsto.comp hl)).norm.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => by simpa only [add_sub_cancel_left] using hinv (F (x k)+a k) (F (x k))) hd)

theorem nested_pair_iff {v : X} {C : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : p*q < 1)
    (hf : ∀ x y, ‖F x - F y‖ ≤ p * ‖x-y‖)
    (hs : ∀ x y, ‖S x - S y‖ ≤ q * ‖x-y‖)
    (hinv : ∀ v w, ‖v-w‖ ≤ C * ‖S v - S w‖)
    (hu : S (F u) = u)
    (hx : ∀ k, x (k+1) = S (F (x k) + a k) + b k)
    (hy : ∀ k, y (k+1) = S (F (y k) + a k) + (-b k))
    (hl : Tendsto x atTop (𝓝 z)) (hr : Tendsto y atTop (𝓝 v)) :
    z = u ∧ v = u ↔ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have hf' : LipschitzWith ⟨p,hp⟩ F := LipschitzWith.of_dist_le_mul
    (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact hf x y)
  have hs' : LipschitzWith ⟨q,hq⟩ S := LipschitzWith.of_dist_le_mul
    (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact hs x y)
  constructor
  · rintro ⟨rfl,rfl⟩
    have hb := nested_pair_outer hf'.continuous hs hx hy hl hr
    exact ⟨nested_pair_inner hf'.continuous hs'.continuous hinv hx hl hu hb,hb⟩
  rintro ⟨ha,hb⟩
  exact ⟨(nested_limit_iff hp hq hc hf hs hu hx hl).mpr
    (nested_decay_suffices hf'.continuous hs'.continuous hl ha hb),
    (nested_limit_iff hp hq hc hf hs hu (b := fun k => -b k) hy hr).mpr
    (nested_decay_suffices hf'.continuous hs'.continuous hr ha
      (by simpa only [neg_zero] using hb.neg))⟩

end Paired

end NestedReaction

section Oblique

set_option maxHeartbeats 1600000

/-! The positive branch of the work constraint has lower envelope
u(b) = 2 + 4/(2+b). For g ≥ 1 the equation g*r*(2+r)^3 - 8*r = 32
has a unique nonnegative root. Continuity brackets it on [0,2], and expansion
in nonnegative powers gives strict increase. At this root, u(r)*4/(2+r)^2 = g*r.
Subtracting the affine tangent from u(b) leaves a nonnegative multiple of
(b-r)^2. The first-order term in the cost is therefore nonnegative. The two
remaining squares certify both the minimum and uniqueness of its minimizer.
Rational endpoints enclose the root and cost without floating-point rounding. -/

theorem polar_root_exists {g : ℝ} (hg : 1 ≤ g) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2 ∧ g*r*(2+r)^3 = 8*(r+4) := by
  let f := fun t : ℝ => g*t*(2+t)^3 - 8*t
  have hf : Continuous f := by unfold f; fun_prop
  have hi : (32 : ℝ) ∈ Set.Icc (f 0) (f 2) := by
    constructor <;> unfold f <;> linarith
  obtain ⟨r,⟨hr,hu⟩,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2)
    hf.continuousOn hi
  refine ⟨r,hr,hu,?_⟩
  unfold f at he
  linarith

theorem polar_root_increasing {g r s : ℝ} (hg : 1 ≤ g) (hr : 0 ≤ r) (h : r < s) :
    g*r*(2+r)^3-8*r < g*s*(2+s)^3-8*s := by
  have hp : 0 < g := by linarith
  have h₁ := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hg)
  have h₂ := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hr (hr.trans h.le)).mpr h) hp
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h.le 3) hp.le
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h.le 4) hp.le
  linarith only [h₁,h₂,h₃,h₄]

theorem polar_root_unique {g r s : ℝ} (hg : 1 ≤ g) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr₀ : g*r*(2+r)^3 = 8*(r+4)) (hs₀ : g*s*(2+s)^3 = 8*(s+4)) : r = s := by
  rcases lt_trichotomy r s with h|h|h
  · linarith only [hr₀,hs₀,polar_root_increasing hg hr h]
  · exact h
  · linarith only [hr₀,hs₀,polar_root_increasing hg hs h]

theorem polar_feasible {r : ℝ} (hr : 0 ≤ r) :
    (2+r)*(2+4/(2+r)) = 8+2*r := by
  field_simp
  ring

theorem polar_tangent {a b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : (2+b)*a ≥ 8+2*b) :
    2+4/(2+r)-4/(2+r)^2*(b-r) ≤ a := by
  have hu : 2+4/(2+b) ≤ a := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2+b)
    rw [polar_feasible hb]
    exact h
  apply le_trans _ hu
  field_simp
  linarith only [sq_nonneg (b-r)]

theorem polar_remainder {a b r g : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hroot : g*r*(2+r)^3 = 8*(r+4)) (h : (2+b)*a ≥ 8+2*b) :
    (2+4/(2+r))^2 + g*r^2 + (a-(2+4/(2+r)))^2 + g*(b-r)^2 ≤ a^2+g*b^2 := by
  let u := 2+4/(2+r)
  have hp : 0 < u := by unfold u; positivity
  have he : u*(4/(2+r)^2) = g*r := by
    unfold u
    field_simp
    linarith only [hroot]
  have hv : 0 ≤ u*(a-u) + g*r*(b-r) := by
    rw [← he]
    have ht : u-4/(2+r)^2*(b-r) ≤ a := polar_tangent hb hr h
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  change u^2 + g*r^2 + (a-u)^2 + g*(b-r)^2 ≤ a^2+g*b^2
  linarith only [hv]

theorem polar_minimum {a b r g : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hg : 1 ≤ g)
    (hroot : g*r*(2+r)^3 = 8*(r+4)) (h : (2+b)*a ≥ 8+2*b) :
    (2+4/(2+r))^2 + g*r^2 ≤ a^2+g*b^2 := by
  have hp : 0 ≤ g := by linarith
  linarith only [polar_remainder hb hr hroot h,sq_nonneg (a-(2+4/(2+r))),
    mul_nonneg hp (sq_nonneg (b-r))]

theorem polar_minimum_eq_iff {a b r g : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hg : 1 ≤ g)
    (hroot : g*r*(2+r)^3 = 8*(r+4)) (h : (2+b)*a ≥ 8+2*b) :
    (2+4/(2+r))^2 + g*r^2 = a^2+g*b^2 ↔ a = 2+4/(2+r) ∧ b = r := by
  constructor
  · intro he
    have h₁ := polar_remainder hb hr hroot h
    have h₂ := mul_le_mul_of_nonneg_right hg (sq_nonneg (b-r))
    constructor
    · by_contra ha
      linarith only [he,h₁,h₂,sq_nonneg (b-r),sq_pos_of_ne_zero (sub_ne_zero.mpr ha)]
    · by_contra hx
      linarith only [he,h₁,h₂,sq_nonneg (a-(2+4/(2+r))),sq_pos_of_ne_zero (sub_ne_zero.mpr hx)]
  · rintro ⟨rfl,rfl⟩
    rfl

theorem polar_root_bracket {r : ℝ} (hr : 0 ≤ r)
    (hroot : 25*r*(2+r)^3 = 8*(r+4)) :
    1358345673678/10000000000000 < r ∧ r < 1358345673679/10000000000000 := by
  let P := fun x : ℝ => 25*x*(2+x)^3 - 8*x
  have hm {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : P x ≤ P y := by
    rcases h.eq_or_lt with e|e
    · rw [e]
    exact (polar_root_increasing (by norm_num : (1:ℝ) ≤ 25) hx e).le
  have hp : P r = 32 := by unfold P; linarith only [hroot]
  constructor
  · by_contra! h
    exact (not_lt_of_ge (hp.ge.trans (hm hr h))) (by unfold P; norm_num)
  · by_contra! h
    exact (not_lt_of_ge ((hm (by norm_num) h).trans hp.le)) (by unfold P; norm_num)

theorem polar_cost_bracket {r : ℝ} (hr : 0 ≤ r)
    (hroot : 25*r*(2+r)^3 = 8*(r+4)) :
    1545988830143/100000000000 < (2+4/(2+r))^2 + 25*r^2 ∧
    (2+4/(2+r))^2 + 25*r^2 < 1545988830144/100000000000 := by
  have hmono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
      (2+4/(2+y))^2 ≤ (2+4/(2+x))^2 := by
    have hy := hx.trans h
    have h₁ : 4/(2+y) ≤ 4/(2+x) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) 2
  obtain ⟨h₁,h₂⟩ := polar_root_bracket hr hroot
  constructor
  · apply lt_of_lt_of_le _ (add_le_add (hmono hr h₂.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₁.le 2)
       (by norm_num : (0:ℝ) ≤ 25)))
    norm_num
  · apply lt_of_le_of_lt (add_le_add (hmono (by norm_num) h₁.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h₂.le 2)
       (by norm_num : (0:ℝ) ≤ 25)))
    norm_num


theorem polar_dot {a b c d p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp2 : p^2 = a^2 + b^2) (hq2 : q^2 = c^2 + d^2) :
    a*c + b*d ≤ p*q := by
  have h : (a*c + b*d)^2 ≤ (p*q)^2 := by
    rw [mul_pow, hp2, hq2]
    linarith only [sq_nonneg (a*d-b*c)]
  exact le_of_sq_le_sq h (mul_nonneg hp hq)

theorem polar_shift {u v w z q x y : ℝ} (hq : 0 ≤ q)
    (hq2 : q^2 = v^2 + w^2) (hunit : x^2 + y^2 = 1)
    (hgain : 16 ≤ ((2+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (2+u-v)*y)^2) :
    ∃ t : ℝ, 0 ≤ t ∧ t^2 = (2+u)^2 + z^2 ∧ 4 ≤ t+q := by
  let t := Real.sqrt ((2+u)^2 + z^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = (2+u)^2 + z^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hc : t^2 = ((2+u)*x-z*y)^2 + (z*x+(2+u)*y)^2 := by
    calc
      t^2 = ((2+u)^2+z^2)*(x^2+y^2) := by rw [hunit, mul_one, ht2]
      _ = _ := by ring
  have ha : q^2 = (v*x+w*y)^2 + (w*x-v*y)^2 := by
    calc
      q^2 = (v^2+w^2)*(x^2+y^2) := by rw [hunit, mul_one, hq2]
      _ = _ := by ring
  refine ⟨t, ht, ht2, le_of_sq_le_sq ?_ (add_nonneg ht hq)⟩
  linarith only [hgain, hc, ha, polar_dot ht hq hc ha]

theorem polar_ge_two {u v w z p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp2 : p^2 = u^2 + z^2) (hq2 : q^2 = v^2 + w^2)
    (hunit : x^2 + y^2 = 1)
    (hgain : 16 ≤ ((2+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (2+u-v)*y)^2) :
    2 ≤ p+q := by
  obtain ⟨t, _, ht2, h⟩ := polar_shift hq hq2 hunit hgain
  have hu : u ≤ p := le_of_sq_le_sq (by linarith only [hp2, sq_nonneg z]) hp
  have ht : t ≤ 2+p :=
    le_of_sq_le_sq (by linarith only [ht2, hu, hp2]) (by linarith only [hp])
  linarith only [ht, h]

theorem polar_cap {u v w z p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp2 : p^2 = u^2 + z^2) (hq2 : q^2 = v^2 + w^2)
    (hwork : u + q ≤ 1) (hunit : x^2 + y^2 = 1)
    (hgain : 16 ≤ ((2+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (2+u-v)*y)^2) :
    8+2*|p-q| ≤ (2+|p-q|)*(p+q) := by
  have h2 := polar_ge_two hp hq hp2 hq2 hunit hgain
  have h0 : 0 ≤ p+q-2 := sub_nonneg.mpr h2
  by_cases h4 : 4 ≤ q
  · linarith only [hp, h4, mul_nonneg (abs_nonneg (p-q)) h0]
  obtain ⟨t, _, ht2, h⟩ := polar_shift hq hq2 hunit hgain
  have hs : (4-q)^2 ≤ t^2 :=
    pow_le_pow_left₀ (by linarith only [h4]) (by linarith only [h]) 2
  linarith only [hs, ht2, hp2, hwork, mul_le_mul_of_nonneg_right (le_abs_self (p-q)) h0]

theorem polar_cost {u v w z p q g : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp2 : p^2 = u^2 + z^2) (hq2 : q^2 = v^2 + w^2) (hg : 1 ≤ g) :
    (p+q)^2 + g*|p-q|^2 ≤ (u+v)^2 + (w+z)^2 + g*((w-z)^2 + (u-v)^2) := by
  have hb : |p-q|^2 ≤ (w-z)^2 + (u-v)^2 := by
    rw [sq_abs]
    linarith only [hp2, hq2, polar_dot hp hq hp2 hq2]
  have hs : (p+q)^2 + |p-q|^2 = (u+v)^2 + (w+z)^2 + ((w-z)^2 + (u-v)^2) := by
    rw [sq_abs]
    linarith only [hp2, hq2]
  linarith only [hs, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hg)]


/-- A two-dimensional measurement with a weak first test and relative price g on the second.
The discrepancy is [[u+v,w-z],[w+z,u-v]]. Loss includes a step of norm exactly one. -/
def obliqueFailure (g B : ℝ) : Prop :=
  ∃ u v w z x y : ℝ,
    (∀ X Y : ℝ, (u+v)*X^2 + 2*w*X*Y + (u-v)*Y^2 ≤ X^2+Y^2) ∧
    (u+v)^2 + (w+z)^2 + g*((w-z)^2 + (u-v)^2) ≤ B ∧
    x^2 + y^2 = 1 ∧
    16 ≤ ((2+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (2+u-v)*y)^2

theorem polar_work {u v w q : ℝ} (hq : 0 ≤ q) (he : q^2 = v^2+w^2) :
    (∀ X Y : ℝ, (u+v)*X^2 + 2*w*X*Y + (u-v)*Y^2 ≤ X^2+Y^2) ↔ u+q ≤ 1 := by
  constructor
  · intro h
    by_cases hw : w^2 + (q-v)^2 = 0
    · have : q = v := by nlinarith [sq_nonneg w, sq_nonneg (q-v)]
      linarith [h 1 0]
    have hn : 0 < w^2 + (q-v)^2 := lt_of_le_of_ne (by positivity) (Ne.symm hw)
    apply le_of_mul_le_mul_right _ hn
    linear_combination h w (q-v) + (q-v)*he
  · intro h X Y
    have hh : v*(X^2-Y^2) + w*(2*X*Y) ≤ q*(X^2+Y^2) := by
      have heq : (q*(X^2+Y^2))^2 = (v*(X^2-Y^2)+w*(2*X*Y))^2 +
          (w*(X^2-Y^2)-v*(2*X*Y))^2 := by
        linear_combination (X^2+Y^2)^2 * he
      nlinarith [show 0 ≤ q*(X^2+Y^2) by positivity, sq_nonneg (w*(X^2-Y^2)-v*(2*X*Y))]
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ X^2+Y^2 by positivity)]

theorem polar_unit_pair {a b : ℝ} (ha : 0 < a) :
    ∃ x y : ℝ, x^2+y^2 = 1 ∧ b*x = a*y ∧ 0 < x := by
  have hp : 0 < a^2+b^2 := by positivity
  have ht : 0 < Real.sqrt (a^2+b^2) := by positivity
  refine ⟨a/Real.sqrt (a^2+b^2), b/Real.sqrt (a^2+b^2), ?_, by ring, by positivity⟩
  rw [div_pow,div_pow,← add_div,Real.sq_sqrt hp.le,div_self hp.ne']

theorem polar_attained_gain {u v w z q t : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hq : 0 < q) (ht : 0 < t) (he : q^2 = v^2+w^2)
    (hf : t^2 = (2+u)^2+z^2) (htq : t+q=4) :
    ∃ x y : ℝ, x^2+y^2=1 ∧
      16 = ((2+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (2+u-v)*y)^2 := by
  obtain ⟨x,y,hxy,hx,_⟩ := polar_unit_pair (a := q*z+t*w) (b := q*(2+u)-t*v) (by positivity)
  have hy : (q*z-t*w)*x+(q*(2+u)+t*v)*y=0 := by
    apply mul_left_cancel₀ (show q*z+t*w ≠ 0 by positivity)
    linear_combination -(q*(2+u)+t*v)*hx + t^2*x*he - q^2*x*hf
  let X := (2+u+v)*x + (w-z)*y
  let Y := (w+z)*x + (2+u-v)*y
  have hX : q*X = 4*(v*x+w*y) := by
    unfold X
    linear_combination hx + (v*x+w*y)*htq
  have hY : q*Y = 4*(w*x-v*y) := by
    unfold Y
    linear_combination hy + (w*x-v*y)*htq
  refine ⟨x,y,hxy,?_⟩
  change 16 = X^2+Y^2
  apply mul_left_cancel₀ (show q^2 ≠ 0 by positivity)
  rw [mul_add, ← mul_pow, ← mul_pow, hX,hY]
  linear_combination 16*he - 16*(v^2+w^2)*hxy

theorem polar_attain {r g B : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hB : (2+4/(2+r))^2 + g*r^2 ≤ B) : obliqueFailure g B := by
  let a := 2+4/(2+r)
  have hsr : 0 < 2+r := by positivity
  have ha : a*(2+r) = 8+2*r := by
    unfold a
    field_simp
    ring
  have ha₀ : 3 ≤ a := by nlinarith
  have ha₁ : a ≤ 4 := by nlinarith
  let p := (a+r)/2
  let q := (a-r)/2
  let u := 1-q
  have hp : 0 < p := by unfold p; linarith
  have hq : 0 < q := by unfold q; linarith
  have ht : 0 < 4-q := by unfold q; linarith
  have hz₀ : 0 < p^2-u^2 := by
    rw [sq_sub_sq]
    exact mul_pos (by unfold u p q; linarith) (by unfold u p q; linarith)
  let z := Real.sqrt (p^2-u^2)
  have hz : 0 < z := Real.sqrt_pos.2 hz₀
  have hz₂ : z^2 = p^2-u^2 := Real.sq_sqrt hz₀.le
  let v := q*u/p
  let w := q*z/p
  have hw : 0 < w := by unfold w; positivity
  have hvp : v*p=q*u := div_mul_cancel₀ _ hp.ne'
  have hwp : w*p=q*z := div_mul_cancel₀ _ hp.ne'
  have he : q^2 = v^2+w^2 := by
    apply mul_right_cancel₀ (show p^2 ≠ 0 by positivity)
    rw [add_mul, ← mul_pow, ← mul_pow, ← mul_pow, hvp,hwp]
    linear_combination -(q^2)*hz₂
  have hf : (4-q)^2 = (2+u)^2+z^2 := by
    rw [hz₂]
    unfold u p q
    linear_combination -ha
  obtain ⟨x,y,hunit,hgain⟩ := polar_attained_gain hz hw hq ht he hf (by ring)
  refine ⟨u,v,w,z,x,y,(polar_work hq.le he).mpr (by unfold u; linarith),?_,hunit,hgain.le⟩
  have hc : u*v+w*z = p*q := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination u*hvp+z*hwp+q*hz₂
  have h₁ : (u+v)^2 + (w+z)^2 = a^2 := by
    have h : a = p+q := by unfold p q; ring
    rw [h]
    linear_combination hz₂ - he + 2*hc
  have h₂ : (w-z)^2 + (u-v)^2 = r^2 := by
    have h : r = p-q := by unfold p q; ring
    rw [h]
    linear_combination hz₂ - he - 2*hc
  rw [h₁,h₂]
  exact hB


/-- Exact boundary for loss of strict Euclidean contraction, with nonnegative work
and no symmetry constraint. The budget B is a squared measurement. -/
theorem polar_threshold {r g B : ℝ} (hg : 1 ≤ g) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (he : g*r*(2+r)^3 = 8*(r+4)) :
    obliqueFailure g B ↔ (2+4/(2+r))^2 + g*r^2 ≤ B := by
  refine ⟨?_, polar_attain hr hr'⟩
  rintro ⟨u,v,w,z,x,y,hw,hC,hU,hG⟩
  have hp := Real.sqrt_nonneg (u^2+z^2)
  have hq := Real.sqrt_nonneg (v^2+w^2)
  have hp2 := Real.sq_sqrt (show 0 ≤ u^2+z^2 by positivity)
  have hq2 := Real.sq_sqrt (show 0 ≤ v^2+w^2 by positivity)
  have cap := polar_cap hp hq hp2 hq2 ((polar_work hq hq2).mp hw) hU hG
  exact (polar_minimum (abs_nonneg _) hr hg he cap).trans
    ((polar_cost hp hq hp2 hq2 hg).trans hC)

theorem polar_critical {g : ℝ} (hg : 1 ≤ g) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2 ∧ g*r*(2+r)^3 = 8*(r+4) ∧
      (∀ s : ℝ, 0 ≤ s → g*s*(2+s)^3 = 8*(s+4) → s = r) ∧
      ∀ B : ℝ, obliqueFailure g B ↔ (2+4/(2+r))^2+g*r^2 ≤ B := by
  obtain ⟨r,hr,hr',he⟩ := polar_root_exists hg
  exact ⟨r,hr,hr',he,fun s hs hs' => polar_root_unique hg hs hr hs' he,
    fun _ => polar_threshold hg hr hr' he⟩

end Oblique

section Spectral

set_option maxHeartbeats 1600000

/-! Let the step be (t I + A)/(t+2), with t ≥ 0. The real and imaginary
parts of det((x + i y)I − t I − A) vanish precisely when the two equations
below hold. Its root gives a step eigenvalue (x + i y)/(t+2). The cost
bound is squared and the reaction I − A has nonnegative work. -/
def spectralFailure (t g B : ℝ) : Prop :=
  ∃ u v w z x y : ℝ,
    (∀ X Y : ℝ, (u+v)*X^2 + 2*w*X*Y + (u-v)*Y^2 ≤ X^2+Y^2) ∧
    (u+v)^2 + (w+z)^2 + g*((w-z)^2 + (u-v)^2) ≤ B ∧
    (x-t-u)^2 - y^2 + z^2 - (v^2+w^2) = 0 ∧
    (x-t-u)*y = 0 ∧ (t+2)^2 ≤ x^2+y^2

theorem spectral_crossing {x y u v w z q t : ℝ} (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hs : q^2 = v^2+w^2) (hw : u+q ≤ 1)
    (hr : (x-t-u)^2 - y^2 + z^2 - (v^2+w^2) = 0)
    (hi : (x-t-u)*y = 0) (hm : (t+2)^2 ≤ x^2+y^2) :
    (2*t+2+u)^2+z^2-(v^2+w^2) ≤ 0 ∨ (t+2)^2 ≤ (t+u)^2+z^2-(v^2+w^2) := by
  rcases mul_eq_zero.mp hi with hx|hy
  · right
    have : x = t+u := by linarith
    rw [this] at hm hr
    nlinarith
  subst y
  have hle : x-t-u ≤ q := by
    by_contra! h
    nlinarith [sq_nonneg z, mul_pos (sub_pos.mpr h) (show 0 < x-t-u+q by linarith)]
  have hx : x ≤ -(t+2) := by
    by_contra! h
    nlinarith [mul_pos (show 0 < t+2-x by linarith) (show 0 < x+(t+2) by linarith)]
  by_cases hu : 0 ≤ 2*t+2+u
  · left
    nlinarith [mul_nonneg (show 0 ≤ -(t+2)-x by linarith)
      (show 0 ≤ 3*t+2+2*u-x by linarith)]
  by_cases hn : (2*t+2+u)^2+z^2-(v^2+w^2) ≤ 0
  · exact Or.inl hn
  right
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+2 by linarith) (le_of_not_ge hu)]

theorem scaled_product_lower {a b g t : ℝ} (hg : 1 ≤ g) (ht : 0 ≤ t)
    (hcap : g ≤ 2*t) (hba : b ≤ a) (hab : 2*t+4 + t*(a-b) ≤ a*b) :
    (2*t+4)*(1+g) ≤ a^2 + g*b^2 := by
  by_cases hb : 2+t/2 ≤ b
  · have h0 : 0 ≤ 2+t/2 := by linarith only [ht]
    have ha2 : 2*t+4 ≤ a^2 := by
      linarith only [pow_le_pow_left₀ h0 (hb.trans hba) 2, sq_nonneg t]
    have hb2 : 2*t+4 ≤ b^2 := by
      linarith only [pow_le_pow_left₀ h0 hb 2, sq_nonneg t]
    linarith only [ha2, mul_le_mul_of_nonneg_left hb2 (show 0 ≤ g by linarith only [hg])]
  have hf : 0 ≤ t*(1+g) + a - g*b := by
    by_cases hbt : b ≤ t
    · linarith only [ht, hba, mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hbt)]
    have h1 := mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr (le_of_not_ge hbt))
    have h2 := mul_le_mul_of_nonneg_left (le_of_not_ge hb) (sub_nonneg.mpr (hg.trans hcap))
    linarith only [hba, h1, h2, sq_nonneg (t-5/4)]
  have hm := mul_le_mul_of_nonneg_left hab (show 0 ≤ 1+g by linarith only [hg])
  linarith only [hm, mul_nonneg (sub_nonneg.mpr hba) hf]

theorem scaled_product {a b g t : ℝ} (hg : 1 ≤ g) (ht : 0 ≤ t) (hba : b ≤ a)
    (hab : 2*t+4 + t*(a-b) ≤ a*b) :
    min ((2*t+2)^2) ((2*t+4)*(1+g)) ≤ a^2 + g*b^2 := by
  by_cases hc : g ≤ 2*t
  · exact (min_le_right _ _).trans (scaled_product_lower hg ht hc hba hab)
  refine (min_le_left _ _).trans ?_
  by_cases h1 : 1 ≤ 2*t
  · have hm := scaled_product_lower h1 ht le_rfl hba hab
    linarith only [ht, hm, mul_le_mul_of_nonneg_right (le_of_not_ge hc) (sq_nonneg b)]
  have h2 : 2*t ≤ 1 := le_of_not_ge h1
  linarith only [hab, h2, mul_le_mul_of_nonneg_right h2 ht, sq_nonneg (a-b),
    mul_nonneg ht (sub_nonneg.mpr hba), mul_le_mul_of_nonneg_right hg (sq_nonneg b)]

theorem scaled_lower_pq {u v w z p q g t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp2 : p^2 = u^2 + z^2) (hq2 : q^2 = v^2 + w^2) (hg : 1 ≤ g)
    (ht : 0 ≤ t) (hwork : u + q ≤ 1)
    (hfail : (2*t+2+u)^2 + z^2 - (v^2+w^2) ≤ 0 ∨ (t+2)^2 ≤ (t+u)^2 + z^2 - (v^2+w^2)) :
    min ((2*t+2)^2) ((2*t+4)*(1+g)) ≤
      (u+v)^2 + (w+z)^2 + g*((w-z)^2 + (u-v)^2) := by
  refine le_trans ?_ (polar_cost hp hq hp2 hq2 hg)
  rw [sq_abs]
  rcases hfail with hm | hd
  · have hu : -u ≤ p := le_of_sq_le_sq (by linarith only [hp2, sq_nonneg z]) hp
    have hv : 2*t+2+u ≤ q := le_of_sq_le_sq (by linarith only [hm, hq2, sq_nonneg z]) hq
    have h6 : 2*t+2 ≤ p+q := by linarith only [hu, hv]
    refine (min_le_left _ _).trans ?_
    linarith only [pow_le_pow_left₀ (show 0 ≤ 2*t+2 by linarith only [ht]) h6 2,
      mul_nonneg (show 0 ≤ g by linarith only [hg]) (sq_nonneg (p-q))]
  · apply scaled_product hg ht
    · linarith only [hq]
    · linarith only [hp2, hq2, mul_le_mul_of_nonneg_left hwork ht, hd]

theorem scaled_lower {u v w z g t : ℝ} (hg : 1 ≤ g) (ht : 0 ≤ t)
    (hwork : u + Real.sqrt (v^2+w^2) ≤ 1)
    (hfail : (2*t+2+u)^2 + z^2 - (v^2+w^2) ≤ 0 ∨ (t+2)^2 ≤ (t+u)^2 + z^2 - (v^2+w^2)) :
    min ((2*t+2)^2) ((2*t+4)*(1+g)) ≤
      (u+v)^2 + (w+z)^2 + g*((w-z)^2 + (u-v)^2) :=
  scaled_lower_pq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg z)))
    (Real.sq_sqrt (add_nonneg (sq_nonneg v) (sq_nonneg w))) hg ht hwork hfail

theorem spectral_budget {t g B : ℝ} (hg : 1 ≤ g) (ht : 0 ≤ t)
    (hf : spectralFailure t g B) :
    min ((2*t+2)^2) ((2*t+4)*(1+g)) ≤ B := by
  obtain ⟨u,v,w,z,x,y,hw,hC,hr,hi,hm⟩ := hf
  have hq := Real.sqrt_nonneg (v^2+w^2)
  have he := Real.sq_sqrt (show 0 ≤ v^2+w^2 by positivity)
  have h := (polar_work hq he).mp hw
  exact (scaled_lower hg ht h (spectral_crossing ht hq he h hr hi hm)).trans hC

theorem spectral_rotation {t g B : ℝ} (ht : 0 ≤ t) (hc : (2*t+4)*(1+g) ≤ B) :
    spectralFailure t g B := by
  have hs := Real.sq_sqrt (show 0 ≤ 2*t+3 by linarith)
  refine ⟨1,0,0,Real.sqrt (2*t+3),t+1,Real.sqrt (2*t+3),?_,?_,?_,?_,?_⟩
  · intro X Y
    norm_num
  · linarith [congrArg (fun r : ℝ => g*r) hs]
  · ring
  · ring
  · linarith

theorem spectral_flip {t g B : ℝ} (ht : 0 ≤ t) (hc : (2*t+2)^2 ≤ B) :
    spectralFailure t g B := by
  refine ⟨-t-1,-t-1,0,0,-(t+2),0,?_,?_,?_,?_,?_⟩
  · intro X Y
    nlinarith [sq_nonneg X, sq_nonneg Y, mul_nonneg ht (sq_nonneg X)]
  · linarith
  · ring
  · ring
  · linarith

theorem spectral_critical {g t B : ℝ} (hg : 1 ≤ g) (ht : 0 ≤ t) :
    spectralFailure t g B ↔ min ((2*t+2)^2) ((2*t+4)*(1+g)) ≤ B := by
  refine ⟨spectral_budget hg ht,fun h => ?_⟩
  rcases min_le_iff.mp h with h1|h2
  · exact spectral_flip ht h1
  · exact spectral_rotation ht h2

theorem spectral_quarter {g B : ℝ} (hg : 1 ≤ g) :
    spectralFailure 2 g B ↔ min 36 (8*(1+g)) ≤ B := by
  rw [spectral_critical hg (by norm_num)]
  norm_num

theorem spectral_relaxation {g t c ω : ℝ} (hg : 1 ≤ g) (ht : 0 ≤ t)
    (hc : 0 ≤ c) (hw : 0 < ω) (he : ω*(t+2) = 1) :
    ¬ spectralFailure t g (c^2) ↔ ω*(c+2) < 2 ∧ ω*c^2 < 2*(1+g) := by
  have h₁ : c^2 < (2*t+2)^2 ↔ ω*(c+2) < 2 := by
    rw [sq_lt_sq₀ hc (show 0 ≤ 2*t+2 by linarith), ← mul_lt_mul_iff_right₀ hw]
    constructor <;> intro h <;> linarith
  have h₂ : c^2 < (2*t+4)*(1+g) ↔ ω*c^2 < 2*(1+g) := by
    rw [← mul_lt_mul_iff_right₀ hw]
    constructor <;> intro h <;> linarith [congrArg (fun r : ℝ => r*g) he]
  rw [spectral_critical hg ht, not_le, lt_min_iff, h₁, h₂]

theorem spectral_gap {g r : ℝ} (hg : 1 ≤ g) (hr : 0 ≤ r)
    (he : g*r*(2+r)^3 = 8*(r+4)) :
    (2+4/(2+r))^2+g*r^2 < min 36 (8*(1+g)) := by
  have hk : (2+(0:ℝ))*4 ≥ 8+2*0 := by norm_num
  have hl := polar_minimum (le_refl 0) hr hg he hk
  have hn : (2+4/(2+r))^2+g*r^2 ≠ 4^2+g*0^2 := by
    intro h
    have hx := ((polar_minimum_eq_iff (le_refl 0) hr hg he hk).mp h).2
    rw [← hx] at he
    norm_num at he
  have ht := lt_of_le_of_ne hl hn
  exact lt_min (by linarith) (by linarith)

theorem spectral_separation {g r B : ℝ} (hg : 1 ≤ g) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (he : g*r*(2+r)^3 = 8*(r+4)) :
    (obliqueFailure g B ∧ ¬ spectralFailure 2 g B) ↔
      (2+4/(2+r))^2+g*r^2 ≤ B ∧ B < min 36 (8*(1+g)) := by
  rw [polar_threshold hg hr hr' he, spectral_quarter hg, not_le]

end Spectral

section ShiftedGain

set_option maxHeartbeats 1600000

/-! A nonnegative shift t gives relaxation 1/(t+2). The cap on the
singular lengths now depends on t. The two failure budgets coincide
only for t = 0. -/
theorem general_shift {u v w z q x y t : ℝ} (hq : 0 ≤ q)
    (hq2 : q^2 = v^2+w^2) (hU : x^2+y^2 = 1)
    (hG : (t+2)^2 ≤ ((t+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (t+u-v)*y)^2) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 = (t+u)^2+z^2 ∧ t+2 ≤ r+q := by
  let r := Real.sqrt ((t+u)^2+z^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = (t+u)^2+z^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hc : r^2 = ((t+u)*x-z*y)^2 + (z*x+(t+u)*y)^2 := by
    calc
      r^2 = ((t+u)^2+z^2)*(x^2+y^2) := by rw [hU, mul_one, hr2]
      _ = _ := by ring
  have ha : q^2 = (v*x+w*y)^2 + (w*x-v*y)^2 := by
    calc
      q^2 = (v^2+w^2)*(x^2+y^2) := by rw [hU, mul_one, hq2]
      _ = _ := by ring
  refine ⟨r, hr, hr2, le_of_sq_le_sq ?_ (add_nonneg hr hq)⟩
  linarith only [hG, hc, ha, polar_dot hr hq hc ha]

theorem general_cap {u v w z p q x y t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp2 : p^2 = u^2+z^2) (hq2 : q^2 = v^2+w^2) (ht : 0 ≤ t)
    (hw : u+q ≤ 1) (hU : x^2+y^2 = 1)
    (hG : (t+2)^2 ≤ ((t+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (t+u-v)*y)^2) :
    (2+|p-q|)*(p+q) ≥ (2*t+4)+2*|p-q| := by
  obtain ⟨r, _, hr2, h⟩ := general_shift hq hq2 hU hG
  have hu : u ≤ p := le_of_sq_le_sq (by linarith only [hp2, sq_nonneg z]) hp
  have hr : r ≤ t+p :=
    le_of_sq_le_sq (by linarith only [hr2, hp2, mul_le_mul_of_nonneg_left hu ht])
      (add_nonneg ht hp)
  have h0 : 0 ≤ p+q-2 := by linarith only [hr, h]
  by_cases hq' : t+2 ≤ q
  · linarith only [hp, hq', mul_nonneg (abs_nonneg (p-q)) h0]
  have hs : (t+2-q)^2 ≤ r^2 :=
    pow_le_pow_left₀ (by linarith only [hq']) (by linarith only [h]) 2
  linarith only [hs, hr2, hp2, mul_le_mul_of_nonneg_left hw ht,
    mul_le_mul_of_nonneg_right (le_abs_self (p-q)) h0]

theorem gain_endpoint {t : ℝ} (ht : 0 ≤ t) :
    ∃ R : ℝ, 0 ≤ R ∧ R*(2+R) = 2*t := by
  have hs := Real.sq_sqrt (show 0 ≤ 1+2*t by linarith)
  refine ⟨Real.sqrt (1+2*t)-1,?_,?_⟩
  · nlinarith [Real.sqrt_nonneg (1+2*t)]
  · linarith

theorem gain_root {t g : ℝ} (ht : 0 ≤ t) (hg : 1 ≤ g) :
    ∃ r : ℝ, 0 ≤ r ∧ r*(2+r) ≤ 2*t ∧ g*r*(2+r)^3 = 4*t*(2+r+t) := by
  obtain ⟨R,hR,hR2⟩ := gain_endpoint ht
  let f := fun s : ℝ => g*s*(2+s)^3-4*t*(2+s+t)
  have hf : Continuous f := by unfold f; fun_prop
  have hi : (0 : ℝ) ∈ Set.Icc (f 0) (f R) := by
    constructor
    · unfold f
      nlinarith
    · have id : R*(2+R)^3 = 4*t*(2+R+t) := by
        linear_combination ((2+R)^2+2*t)*hR2
      unfold f
      linarith only [id,mul_nonneg (sub_nonneg.mpr hg)
        (show 0 ≤ R*(2+R)^3 by positivity)]
  obtain ⟨r,⟨hr,hu⟩,he⟩ := intermediate_value_Icc hR hf.continuousOn hi
  refine ⟨r,hr,?_,sub_eq_zero.mp he⟩
  nlinarith [pow_le_pow_left₀ hr hu 2]

theorem gain_feasible {r t : ℝ} (hr : 0 ≤ r) :
    (2+r)*(2+2*t/(2+r)) = (2*t+4)+2*r := by
  field_simp
  ring

theorem gain_tangent {a b r t : ℝ} (ht0 : 0 ≤ t) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : (2+b)*a ≥ (2*t+4)+2*b) :
    2+2*t/(2+r)-2*t/(2+r)^2*(b-r) ≤ a := by
  have hu : 2+2*t/(2+b) ≤ a := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2+b)
    rw [gain_feasible (t := t) hb]
    exact h
  apply le_trans _ hu
  field_simp
  linarith only [mul_nonneg ht0 (sq_nonneg (b-r))]

theorem gain_remainder {a b r g t : ℝ} (ht0 : 0 ≤ t) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hroot : g*r*(2+r)^3 = 4*t*(2+r+t)) (h : (2+b)*a ≥ (2*t+4)+2*b) :
    (2+2*t/(2+r))^2 + g*r^2 + (a-(2+2*t/(2+r)))^2 + g*(b-r)^2 ≤ a^2+g*b^2 := by
  let u := 2+2*t/(2+r)
  have hp : 0 < u := by unfold u; positivity
  have he : u*(2*t/(2+r)^2) = g*r := by
    unfold u
    field_simp
    linarith only [hroot]
  have hv : 0 ≤ u*(a-u) + g*r*(b-r) := by
    rw [← he]
    have ht : u-2*t/(2+r)^2*(b-r) ≤ a := gain_tangent ht0 hb hr h
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  change u^2 + g*r^2 + (a-u)^2 + g*(b-r)^2 ≤ a^2+g*b^2
  linarith only [hv]

theorem gain_minimum {a b r g t : ℝ} (ht0 : 0 ≤ t) (hb : 0 ≤ b) (hr : 0 ≤ r) (hg : 1 ≤ g)
    (hroot : g*r*(2+r)^3 = 4*t*(2+r+t)) (h : (2+b)*a ≥ (2*t+4)+2*b) :
    (2+2*t/(2+r))^2 + g*r^2 ≤ a^2+g*b^2 := by
  have hp : 0 ≤ g := by linarith
  linarith only [gain_remainder ht0 hb hr hroot h,sq_nonneg (a-(2+2*t/(2+r))),
    mul_nonneg hp (sq_nonneg (b-r))]

theorem gain_unique {g t r s : ℝ} (ht : 0 ≤ t) (hg : 1 ≤ g)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : g*r*(2+r)^3 = 4*t*(2+r+t)) (hf : g*s*(2+s)^3 = 4*t*(2+s+t)) :
    r = s := by
  have a := gain_minimum ht hr hs hg hf (gain_feasible (t := t) hr).ge
  have b := gain_remainder ht hs hr he (gain_feasible (t := t) hs).ge
  by_contra hn
  linarith only [a,b,sq_nonneg ((2+2*t/(2+s))-(2+2*t/(2+r))),
    mul_pos (show 0 < g by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))]

def gainFailure (t g B : ℝ) : Prop :=
  ∃ u v w z x y : ℝ,
    (∀ X Y : ℝ, (u+v)*X^2 + 2*w*X*Y + (u-v)*Y^2 ≤ X^2+Y^2) ∧
    (u+v)^2 + (w+z)^2 + g*((w-z)^2 + (u-v)^2) ≤ B ∧
    x^2 + y^2 = 1 ∧
    (t+2)^2 ≤ ((t+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (t+u-v)*y)^2

theorem gain_attained_gain {u v w z q d t : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hq : 0 < q) (ht : 0 < d) (he : q^2 = v^2+w^2)
    (hf : d^2 = (t+u)^2+z^2) (htq : d+q=t+2) :
    ∃ x y : ℝ, x^2+y^2=1 ∧
      (t+2)^2 = ((t+u+v)*x + (w-z)*y)^2 + ((w+z)*x + (t+u-v)*y)^2 := by
  obtain ⟨x,y,hxy,hx,_⟩ := polar_unit_pair (a := q*z+d*w) (b := q*(t+u)-d*v) (by positivity)
  have hy : (q*z-d*w)*x+(q*(t+u)+d*v)*y=0 := by
    apply mul_left_cancel₀ (show q*z+d*w ≠ 0 by positivity)
    linear_combination -(q*(t+u)+d*v)*hx + d^2*x*he - q^2*x*hf
  let X := (t+u+v)*x + (w-z)*y
  let Y := (w+z)*x + (t+u-v)*y
  have hX : q*X = (t+2)*(v*x+w*y) := by
    unfold X
    linear_combination hx + (v*x+w*y)*htq
  have hY : q*Y = (t+2)*(w*x-v*y) := by
    unfold Y
    linear_combination hy + (w*x-v*y)*htq
  refine ⟨x,y,hxy,?_⟩
  change (t+2)^2 = X^2+Y^2
  apply mul_left_cancel₀ (show q^2 ≠ 0 by positivity)
  rw [mul_add, ← mul_pow q X, ← mul_pow q Y, hX,hY]
  linear_combination (t+2)^2*he - (t+2)^2*(v^2+w^2)*hxy

theorem gain_attain {r g B t : ℝ} (ht0 : 0 ≤ t) (hr : 0 ≤ r) (hr' : r*(2+r) ≤ 2*t)
    (hB : (2+2*t/(2+r))^2 + g*r^2 ≤ B) : gainFailure t g B := by
  let a := 2+2*t/(2+r)
  have hsr : 0 < 2+r := by positivity
  have ha : a*(2+r) = (2*t+4)+2*r := by
    unfold a
    field_simp
    ring
  have ha₀ : 2+r ≤ a := by nlinarith
  have ha₁ : a ≤ t+2 := by nlinarith [mul_nonneg ht0 hr]
  let p := (a+r)/2
  let q := (a-r)/2
  let u := 1-q
  have hp : 0 < p := by unfold p; linarith
  have hq : 0 < q := by unfold q; linarith
  have ht : 0 < t+2-q := by unfold q; linarith
  have hz₀ : 0 < p^2-u^2 := by
    rw [sq_sub_sq]
    exact mul_pos (by unfold u p q; linarith) (by unfold u p q; linarith)
  let z := Real.sqrt (p^2-u^2)
  have hz : 0 < z := Real.sqrt_pos.2 hz₀
  have hz₂ : z^2 = p^2-u^2 := Real.sq_sqrt hz₀.le
  let v := q*u/p
  let w := q*z/p
  have hw : 0 < w := by unfold w; positivity
  have hvp : v*p=q*u := div_mul_cancel₀ _ hp.ne'
  have hwp : w*p=q*z := div_mul_cancel₀ _ hp.ne'
  have he : q^2 = v^2+w^2 := by
    apply mul_right_cancel₀ (show p^2 ≠ 0 by positivity)
    rw [add_mul, ← mul_pow, ← mul_pow, ← mul_pow, hvp,hwp]
    linear_combination -(q^2)*hz₂
  have hf : (t+2-q)^2 = (t+u)^2+z^2 := by
    rw [hz₂]
    unfold u p q
    linear_combination -ha
  obtain ⟨x,y,hunit,hgain⟩ := gain_attained_gain (t := t) hz hw hq ht he hf (by ring)
  refine ⟨u,v,w,z,x,y,(polar_work hq.le he).mpr (by unfold u; linarith),?_,hunit,hgain.le⟩
  have hc : u*v+w*z = p*q := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination u*hvp+z*hwp+q*hz₂
  have h₁ : (u+v)^2 + (w+z)^2 = a^2 := by
    have h : a = p+q := by unfold p q; ring
    rw [h]
    linear_combination hz₂ - he + 2*hc
  have h₂ : (w-z)^2 + (u-v)^2 = r^2 := by
    have h : r = p-q := by unfold p q; ring
    rw [h]
    linear_combination hz₂ - he - 2*hc
  rw [h₁,h₂]
  exact hB

theorem gain_threshold {r g B t : ℝ} (ht0 : 0 ≤ t) (hg : 1 ≤ g) (hr : 0 ≤ r) (hr' : r*(2+r) ≤ 2*t)
    (he : g*r*(2+r)^3 = 4*t*(2+r+t)) :
    gainFailure t g B ↔ (2+2*t/(2+r))^2 + g*r^2 ≤ B := by
  refine ⟨?_, gain_attain ht0 hr hr'⟩
  rintro ⟨u,v,w,z,x,y,hw,hC,hU,hG⟩
  have hp := Real.sqrt_nonneg (u^2+z^2)
  have hq := Real.sqrt_nonneg (v^2+w^2)
  have hp2 := Real.sq_sqrt (show 0 ≤ u^2+z^2 by positivity)
  have hq2 := Real.sq_sqrt (show 0 ≤ v^2+w^2 by positivity)
  have cap := general_cap hp hq hp2 hq2 ht0 ((polar_work hq hq2).mp hw) hU hG
  exact (gain_minimum ht0 (abs_nonneg _) hr hg he cap).trans
    ((polar_cost hp hq hp2 hq2 hg).trans hC)

theorem gain_critical {g t : ℝ} (ht : 0 ≤ t) (hg : 1 ≤ g) :
    ∃ r : ℝ, 0 ≤ r ∧ r*(2+r) ≤ 2*t ∧ g*r*(2+r)^3 = 4*t*(2+r+t) ∧
      (∀ s : ℝ, 0 ≤ s → g*s*(2+s)^3 = 4*t*(2+s+t) → s = r) ∧
      ∀ B : ℝ, gainFailure t g B ↔ (2+2*t/(2+r))^2+g*r^2 ≤ B := by
  obtain ⟨r,hr,hu,he⟩ := gain_root ht hg
  exact ⟨r,hr,hu,he,fun s hs hs' => gain_unique ht hg hs hr hs' he,
    fun _ => gain_threshold ht hg hr hu he⟩

theorem gain_gap {g t r : ℝ} (ht : 0 < t) (hg : 1 ≤ g) (hr : 0 ≤ r)
    (he : g*r*(2+r)^3 = 4*t*(2+r+t)) :
    (2+2*t/(2+r))^2+g*r^2 < min ((2*t+2)^2) ((2*t+4)*(1+g)) := by
  refine lt_min ?_ ?_
  · have h := gain_minimum ht.le (le_refl 0) hr hg he
      (show (2+(0:ℝ))*(2+t) ≥ (2*t+4)+2*0 by linarith)
    nlinarith
  obtain ⟨R,hR,hR2⟩ := gain_endpoint ht.le
  have h := gain_minimum ht.le hR hr hg he
    (show (2+R)*(2+R) ≥ (2*t+4)+2*R by linarith)
  linarith only [h,hR2,hg,mul_nonneg (sub_nonneg.mpr hg)
    (show 0 ≤ 2*t-R^2 by linarith)]

theorem gain_window {g t r B : ℝ} (ht : 0 ≤ t) (hg : 1 ≤ g) (hr : 0 ≤ r)
    (hu : r*(2+r) ≤ 2*t) (he : g*r*(2+r)^3 = 4*t*(2+r+t)) :
    (gainFailure t g B ∧ ¬ spectralFailure t g B) ↔
      (2+2*t/(2+r))^2+g*r^2 ≤ B ∧ B < min ((2*t+2)^2) ((2*t+4)*(1+g)) := by
  rw [gain_threshold ht hg hr hu he, spectral_critical hg ht, not_le]

theorem gain_window_exists {g t : ℝ} (ht : 0 ≤ t) (hg : 1 ≤ g) :
    (∃ B : ℝ, gainFailure t g B ∧ ¬ spectralFailure t g B) ↔ 0 < t := by
  constructor
  · rintro ⟨B,h⟩
    by_contra! hn
    have h0 := le_antisymm hn ht
    subst t
    have hw := (gain_window (le_refl 0) hg (le_refl 0) (by norm_num) (by ring)).mp h
    have hU := hw.2.trans_le (min_le_left _ _)
    linarith [hw.1]
  intro h
  obtain ⟨r,hr,hu,he⟩ := gain_root ht hg
  exact ⟨_,(gain_window ht hg hr hu he).mpr ⟨le_rfl,gain_gap h hg hr he⟩⟩

end ShiftedGain

section Completion

/-- Real part of the work on (x+i y,z+i w) for the two columns
(1,3) and (u+i s,v+i t), written in real coordinates. -/
def completionWork (u s v t : ℝ) : Prop :=
  ∀ x y z w : ℝ, 0 ≤
    x*(x+u*z-s*w) + y*(y+s*z+u*w) + z*(3*x+v*z-t*w) + w*(3*y+t*z+v*w)

def completionCost (u s v t : ℝ) : ℝ := 10+u^2+s^2+v^2+t^2

theorem completion_real_iff {u v : ℝ} :
    completionWork u 0 v 0 ↔ ∀ x z : ℝ, 0 ≤ x*(x+u*z) + z*(3*x+v*z) := by
  constructor
  · intro h x z
    linarith only [h x 0 z 0]
  · intro h x y z w
    linarith only [h x z, h y w]

theorem completion_gap {u s v t : ℝ} (hw : completionWork u s v t) :
    12 + (u+1)^2 + s^2 + (v-1)^2 + t^2 ≤ completionCost u s v t := by
  unfold completionCost
  linarith only [hw (-1) 0 1 0]

theorem completion_lower {u s v t : ℝ} (hw : completionWork u s v t) :
    12 ≤ completionCost u s v t := by
  linarith only [completion_gap hw, sq_nonneg (u+1), sq_nonneg s, sq_nonneg (v-1), sq_nonneg t]

theorem completion_equal_iff {u s v t : ℝ} (hw : completionWork u s v t) :
    completionCost u s v t = 12 ↔ u = -1 ∧ s = 0 ∧ v = 1 ∧ t = 0 := by
  constructor
  · intro he
    have h := completion_gap hw
    have hu : (u+1)^2 = 0 := by
      linarith only [h, he, sq_nonneg (u+1), sq_nonneg s, sq_nonneg (v-1), sq_nonneg t]
    have hv : (v-1)^2 = 0 := by
      linarith only [h, he, hu, sq_nonneg s, sq_nonneg (v-1), sq_nonneg t]
    have hs : s^2 = 0 := by linarith only [h, he, hu, hv, sq_nonneg s, sq_nonneg t]
    have ht : t^2 = 0 := by linarith only [h, he, hu, hv, hs, sq_nonneg t]
    exact ⟨by linarith only [sq_eq_zero_iff.mp hu], sq_eq_zero_iff.mp hs,
      sub_eq_zero.mp (sq_eq_zero_iff.mp hv), sq_eq_zero_iff.mp ht⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [completionCost]

theorem completion_witness :
    completionWork (-1) 0 1 0 ∧ completionCost (-1) 0 1 0 = 12 := by
  constructor
  · intro x y z w
    linarith only [sq_nonneg (x+z), sq_nonneg (y+w)]
  · norm_num [completionCost]

theorem completion_minimum :
    IsLeast {r : ℝ | ∃ u s v t : ℝ, completionWork u s v t ∧ completionCost u s v t = r} 12 := by
  refine ⟨⟨-1,0,1,0,completion_witness⟩, ?_⟩
  rintro _ ⟨u,s,v,t,hw,rfl⟩
  exact completion_lower hw

theorem completion_real_minimum :
    IsLeast {r : ℝ | ∃ u v : ℝ, (∀ x z : ℝ, 0 ≤ x*(x+u*z) + z*(3*x+v*z)) ∧
      completionCost u 0 v 0 = r} 12 := by
  refine ⟨⟨-1,1,completion_real_iff.mp completion_witness.1,completion_witness.2⟩, ?_⟩
  rintro _ ⟨u,v,hw,rfl⟩
  exact completion_lower (completion_real_iff.mpr hw)

theorem completion_comparison :
    completionWork (-3) 0 0 0 ∧ completionCost (-3) 0 0 0 = 19 ∧
    completionCost (-1) 0 1 0 < completionCost (-3) 0 0 0 := by
  constructor
  · intro x y z w
    linarith only [sq_nonneg x, sq_nonneg y]
  · norm_num [completionCost]

/-- For x=e₁ and y=(1,3), the expression 2‖y‖²−|x* y|² gives 19.
The actual minimum is 12 even if complex second columns are allowed. -/
theorem completion_counterexample :
    IsLeast {r : ℝ | ∃ u s v t : ℝ, completionWork u s v t ∧ completionCost u s v t = r} 12 ∧
    IsLeast {r : ℝ | ∃ u v : ℝ, (∀ x z : ℝ, 0 ≤ x*(x+u*z) + z*(3*x+v*z)) ∧
      completionCost u 0 v 0 = r} 12 ∧
    (∀ u s v t : ℝ, completionWork u s v t →
      (completionCost u s v t = 12 ↔ u = -1 ∧ s = 0 ∧ v = 1 ∧ t = 0)) ∧
    completionWork (-1) 0 1 0 ∧ completionWork (-3) 0 0 0 ∧
    completionCost (-1) 0 1 0 < completionCost (-3) 0 0 0 ∧
    completionCost (-3) 0 0 0 = 2*(1^2+3^2)-1^2 ∧
    completionCost (-3) 0 0 0 = 19 :=
  ⟨completion_minimum, completion_real_minimum, fun _ _ _ _ h => completion_equal_iff h,
    completion_witness.1, completion_comparison.1, completion_comparison.2.2,
    by norm_num [completionCost], completion_comparison.2.1⟩

/-! A real first column with positive leading entry and a complex
second column. The real optimum also minimizes over the complex class. -/
def completionFamilyWork (a b u s v t : ℝ) : Prop :=
  ∀ x y z w : ℝ, 0 ≤ x*(a*x+u*z-s*w) + y*(a*y+s*z+u*w) +
    z*(b*x+v*z-t*w) + w*(b*y+t*z+v*w)

def completionFamilyCost (a b u s v t : ℝ) : ℝ := a^2+b^2+u^2+s^2+v^2+t^2

theorem completion_family_strict : StrictMono (fun r : ℝ => r^3+2*r) := by
  intro r s h
  have hq : 0 < r^2 + r*s + s^2 + 2 := by
    linarith only [sq_nonneg (r+s), sq_nonneg r, sq_nonneg s]
  change r^3+2*r < s^3+2*s
  linarith only [mul_pos (sub_pos.mpr h) hq]

theorem completion_family_root {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃! r : ℝ, b = a*(r^3+2*r) := by
  let f := fun r : ℝ => r^3+2*r
  have hf : Continuous f := by unfold f; fun_prop
  have hn := abs_nonneg (b/a)
  have hc := pow_nonneg hn 3
  have hi : b/a ∈ Set.Icc (f (-|b/a|)) (f |b/a|) := by
    constructor <;> unfold f <;> linarith only [hn, hc, le_abs_self (b/a), neg_le_abs (b/a)]
  obtain ⟨r, _, he⟩ := intermediate_value_Icc (neg_le_self hn) hf.continuousOn hi
  refine ⟨r, ?_, ?_⟩
  · change b = a*f r
    rw [mul_comm a]
    exact (div_eq_iff ha.ne').mp he.symm
  · intro s hs
    apply completion_family_strict.injective
    change f s = f r
    rw [he, eq_div_iff ha.ne']
    unfold f
    linarith only [hs]

theorem completion_family_witness {a b r : ℝ} (ha : 0 < a) (hb : b = a*(r^3+2*r)) :
    completionFamilyWork a b (-a*r^3) 0 (a*r^2) 0 := by
  intro x y z w
  rw [hb]
  linarith only [mul_nonneg ha.le (add_nonneg (sq_nonneg (x+r*z)) (sq_nonneg (y+r*w)))]

theorem completion_family_identity {a b r : ℝ} (hb : b = a*(r^3+2*r)) (u s v t : ℝ) :
    completionFamilyCost a b u s v t - completionFamilyCost a b (-a*r^3) 0 (a*r^2) 0 =
      (u+a*r^3)^2 + s^2 + (v-a*r^2)^2 + t^2 + 2*a*r^2*(a*r^2-r*(u+b)+v) := by
  rw [hb]
  unfold completionFamilyCost
  ring

theorem completion_family_bound {a b r u s v t : ℝ} (ha : 0 < a) (hb : b = a*(r^3+2*r))
    (hw : completionFamilyWork a b u s v t) :
    completionFamilyCost a b (-a*r^3) 0 (a*r^2) 0 ≤ completionFamilyCost a b u s v t ∧
    (completionFamilyCost a b u s v t = completionFamilyCost a b (-a*r^3) 0 (a*r^2) 0 →
      u = -a*r^3 ∧ s = 0 ∧ v = a*r^2 ∧ t = 0) := by
  have hl : 0 ≤ a*r^2-r*(u+b)+v := by linarith only [hw (-r) 0 1 0]
  have hm := mul_nonneg (mul_nonneg (show 0 ≤ 2*a by linarith only [ha]) (sq_nonneg r)) hl
  have hh := completion_family_identity hb u s v t
  have hu := sq_nonneg (u+a*r^3)
  have hv := sq_nonneg (v-a*r^2)
  have hs := sq_nonneg s
  have ht := sq_nonneg t
  constructor
  · linarith only [hm, hh, hu, hv, hs, ht]
  · intro he
    have h0 : (u+a*r^3)^2 = 0 := by linarith only [hm, hh, hu, hv, hs, ht, he]
    have h1 : (v-a*r^2)^2 = 0 := by linarith only [hm, hh, hu, hv, hs, ht, he]
    exact ⟨by linarith only [sq_eq_zero_iff.mp h0],
      sq_eq_zero_iff.mp (by linarith only [hm, hh, hu, hv, hs, ht, he]),
      sub_eq_zero.mp (sq_eq_zero_iff.mp h1),
      sq_eq_zero_iff.mp (by linarith only [hm, hh, hu, hv, hs, ht, he])⟩

theorem completion_family_minimum {a b r : ℝ} (ha : 0 < a) (hb : b = a*(r^3+2*r)) :
    IsLeast {c : ℝ | ∃ u s v t : ℝ, completionFamilyWork a b u s v t ∧
      completionFamilyCost a b u s v t = c} (completionFamilyCost a b (-a*r^3) 0 (a*r^2) 0) := by
  refine ⟨⟨-a*r^3,0,a*r^2,0,completion_family_witness ha hb,rfl⟩, ?_⟩
  rintro _ ⟨u,s,v,t,hw,rfl⟩
  exact (completion_family_bound ha hb hw).1

theorem completion_family_gap {a b r : ℝ} (ha : 0 < a) (hb : b = a*(r^3+2*r)) :
    a^2+2*b^2 - completionFamilyCost a b (-a*r^3) 0 (a*r^2) 0 = a^2*(3*r^4+4*r^2) ∧
    (completionFamilyCost a b (-a*r^3) 0 (a*r^2) 0 < a^2+2*b^2 ↔ r ≠ 0) := by
  have he : a^2+2*b^2 - completionFamilyCost a b (-a*r^3) 0 (a*r^2) 0 = a^2*(3*r^4+4*r^2) := by
    rw [hb]
    unfold completionFamilyCost
    ring
  refine ⟨he, ?_⟩
  rw [← sub_pos, he]
  constructor
  · intro h hr
    rw [hr] at h
    norm_num at h
  · intro hr
    have hp := sq_pos_of_ne_zero hr
    exact mul_pos (pow_pos ha 2) (by linarith only [hp, sq_nonneg (r^2)])

end Completion

end DualPrimal

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `DualPrimal)
  unless names.contains `DualPrimal.primal_dual && names.contains `DualPrimal.unit_exception &&
      names.contains `DualPrimal.equal_norms do
    throwError "Missing spectral results"
  let sorted := fun (xs : Array Name) => (xs.map Name.toString).qsort (· < ·)
  for n in names do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    let body := match ci with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | _ => ∅
    let record := Json.mkObj [
      ("id", toJson n.toString), ("axioms", toJson (sorted axs)),
      ("typeRefs", toJson (sorted ci.type.getUsedConstants)),
      ("bodyRefs", toJson (sorted body))]
    IO.println ("DUAL " ++ record.compress)

#print axioms DualPrimal.lift
#print axioms DualPrimal.projection
#print axioms DualPrimal.fixed_on_mode
#print axioms DualPrimal.excess
#print axioms DualPrimal.interval
#print axioms DualPrimal.reduced_bounds
#print axioms DualPrimal.lift_iff
#print axioms DualPrimal.cross_mode
#print axioms DualPrimal.nonzero_multiplicity
#print axioms DualPrimal.eigen_bounds
#print axioms DualPrimal.zero_space
#print axioms DualPrimal.equal_multiplicity
#print axioms DualPrimal.eigen_transfer
#print axioms DualPrimal.shared_spectrum
#print axioms DualPrimal.unit_iff
#print axioms DualPrimal.shifted_symmetry
#print axioms DualPrimal.no_chain
#print axioms DualPrimal.semisimple
#print axioms DualPrimal.algebraic_multiplicity
#print axioms DualPrimal.adjoint_left
#print axioms DualPrimal.unit_kernel
#print axioms DualPrimal.unit_balance
#print axioms DualPrimal.dual_reduced
#print axioms DualPrimal.dual_adjoint
#print axioms DualPrimal.adjoint_dimension
#print axioms DualPrimal.primal_dual
#print axioms DualPrimal.unit_exception
#print axioms DualPrimal.dual_bounds
#print axioms DualPrimal.rescaled
#print axioms DualPrimal.swap_bound
#print axioms DualPrimal.complementary_bound
#print axioms DualPrimal.equal_norms
#print axioms DualPrimal.leg_sum
#print axioms DualPrimal.right_triangle
#print axioms DualPrimal.legs_injective
#print axioms DualPrimal.side_onto
#print axioms DualPrimal.lifting_energy
#print axioms DualPrimal.harmonic_dimension
#print axioms DualPrimal.corners_onto
#print axioms DualPrimal.splits_dim
#print axioms DualPrimal.coarse_dimension
#print axioms DualPrimal.fine_dimension
#print axioms DualPrimal.star_mem
#print axioms DualPrimal.partial_solve
#print axioms DualPrimal.partial_unique
#print axioms DualPrimal.gain_excess
#print axioms DualPrimal.gain_ge
#print axioms DualPrimal.exact_weight
#print axioms DualPrimal.average_solution
#print axioms DualPrimal.exact_correction
#print axioms DualPrimal.corner_mode
#print axioms DualPrimal.edge_mode
#print axioms DualPrimal.ratio_unique
#print axioms DualPrimal.project_pair
#print axioms DualPrimal.correction_symmetric
#print axioms DualPrimal.correction_positive
#print axioms DualPrimal.two_modes
#print axioms DualPrimal.attained
#print axioms DualPrimal.mesh_ratio
#print axioms DualPrimal.stiffness_eq
#print axioms DualPrimal.trace_grid
#print axioms DualPrimal.harmonic_form
#print axioms DualPrimal.assembled_form
#print axioms DualPrimal.endpoint_match
#print axioms DualPrimal.coarse_values
#print axioms DualPrimal.minimum_trace
#print axioms DualPrimal.minimum_corners
#print axioms DualPrimal.solve_and_average
#print axioms DualPrimal.mirror_bddc
#print axioms DualPrimal.refinement_invariant
#print axioms DualPrimal.form_nonneg
#print axioms DualPrimal.form_zero
#print axioms DualPrimal.form_regular
#print axioms DualPrimal.form_unique
#print axioms DualPrimal.solve_test
#print axioms DualPrimal.harmonic_trace
#print axioms DualPrimal.harmonic_stationary
#print axioms DualPrimal.schur_min
#print axioms DualPrimal.schur_order
#print axioms DualPrimal.schur_upper
#print axioms DualPrimal.blend_diag
#print axioms DualPrimal.weighted_square
#print axioms DualPrimal.envelope_ge
#print axioms DualPrimal.comparison_average
#print axioms DualPrimal.balance_values
#print axioms DualPrimal.gain_rise
#print axioms DualPrimal.gain_fall
#print axioms DualPrimal.minimax_weight
#print axioms DualPrimal.energy_difference
#print axioms DualPrimal.mode_of_eq
#print axioms DualPrimal.aux_test
#print axioms DualPrimal.action_sym
#print axioms DualPrimal.action_lower
#print axioms DualPrimal.stable_iff
#print axioms DualPrimal.sharp_mode
#print axioms DualPrimal.mode_bounds
#print axioms DualPrimal.joint_mean
#print axioms DualPrimal.jump_in
#print axioms DualPrimal.joint_of_no_jump
#print axioms DualPrimal.joint_energy
#print axioms DualPrimal.mean_stable
#print axioms DualPrimal.bddc_interval
#print axioms DualPrimal.jump_kernel
#print axioms DualPrimal.bddc_unit
#print axioms DualPrimal.extremal_pair
#print axioms DualPrimal.proportional_mode
#print axioms DualPrimal.sharp_endpoints
#print axioms DualPrimal.weighted_sym
#print axioms DualPrimal.weighted_pos
#print axioms DualPrimal.weighted_assembly
#print axioms DualPrimal.grid_compare
#print axioms DualPrimal.trace_right
#print axioms DualPrimal.trace_compare
#print axioms DualPrimal.endpoint_pair
#print axioms DualPrimal.proper_edge
#print axioms DualPrimal.active_edge
#print axioms DualPrimal.scaled_between
#print axioms DualPrimal.weighted_bounds
#print axioms DualPrimal.endpoint_witness
#print axioms DualPrimal.sharp_ceiling
#print axioms DualPrimal.minimax_grid
#print axioms DualPrimal.swap_energy
#print axioms DualPrimal.swap_projection
#print axioms DualPrimal.complementary_energy
#print axioms DualPrimal.jump_energy
#print axioms DualPrimal.jump_criterion
#print axioms DualPrimal.split_test
#print axioms DualPrimal.parallel_identity
#print axioms DualPrimal.parallel_min
#print axioms DualPrimal.parallel_pos
#print axioms DualPrimal.parallel_le_cost
#print axioms DualPrimal.parallel_quarter
#print axioms DualPrimal.jump_floor
#print axioms DualPrimal.reduce_jump
#print axioms DualPrimal.energy_iff_jumps
#print axioms DualPrimal.jump_expansion
#print axioms DualPrimal.one_direction
#print axioms DualPrimal.two_jump_bound
#print axioms DualPrimal.radius_test
#print axioms DualPrimal.interpolate_jumps
#print axioms DualPrimal.exists_best
#print axioms DualPrimal.optimum_gap
#print axioms DualPrimal.optimum_unique
#print axioms DualPrimal.chart_energy
#print axioms DualPrimal.chart_parallel
#print axioms DualPrimal.parallel_smul
#print axioms DualPrimal.cost_smul
#print axioms DualPrimal.violating_test
#print axioms DualPrimal.active_toward
#print axioms DualPrimal.optimum_interior
#print axioms DualPrimal.optimum_bracket
#print axioms DualPrimal.parallel_parallelogram
#print axioms DualPrimal.cost_parallelogram
#print axioms DualPrimal.active_sum
#print axioms DualPrimal.slope_smul
#print axioms DualPrimal.zero_slope_between
#print axioms DualPrimal.single_jump
#print axioms DualPrimal.direction_square
#print axioms DualPrimal.direction_lower
#print axioms DualPrimal.exact_direction
#print axioms DualPrimal.maximin_identity
#print axioms DualPrimal.stationarity
#print axioms DualPrimal.relative_gap
#print axioms DualPrimal.swap_attained
#print axioms DualPrimal.jump_mode
#print axioms DualPrimal.extreme_modes
#print axioms DualPrimal.peak_jump
#print axioms DualPrimal.peak_spectrum
#print axioms DualPrimal.spectrum_iff_jumps
#print axioms DualPrimal.spectral_saddle
#print axioms DualPrimal.strict_spectral_loss
#print axioms DualPrimal.inverse_test
#print axioms DualPrimal.optimal_grid
#print axioms DualPrimal.in_free
#print axioms DualPrimal.free_active
#print axioms DualPrimal.free_proper
#print axioms DualPrimal.hidden_wire
#print axioms DualPrimal.wire_den
#print axioms DualPrimal.wire_split
#print axioms DualPrimal.wire_parallel
#print axioms DualPrimal.entry_bounds
#print axioms DualPrimal.wire_criterion
#print axioms DualPrimal.channel_floor
#print axioms DualPrimal.wire_floor
#print axioms DualPrimal.disconnected_best
#print axioms DualPrimal.connected_best
#print axioms DualPrimal.no_restricted_rule
#print axioms DualPrimal.competitive_iff
#print axioms DualPrimal.compromise_interval
#print axioms DualPrimal.compromise_match
#print axioms DualPrimal.unavoidable
#print axioms DualPrimal.penalty_minimum
#print axioms DualPrimal.sharp_penalty
#print axioms DualPrimal.restriction_price
#print axioms DualPrimal.ratio_pos
#print axioms DualPrimal.shunt_pos
#print axioms DualPrimal.branch_solution
#print axioms DualPrimal.branch_parallel
#print axioms DualPrimal.direct_parallel
#print axioms DualPrimal.branch_exchange
#print axioms DualPrimal.twin_member
#print axioms DualPrimal.twin_active
#print axioms DualPrimal.twin_proper
#print axioms DualPrimal.same_blocks
#print axioms DualPrimal.twin_parallel
#print axioms DualPrimal.mass_pos
#print axioms DualPrimal.mass_gain
#print axioms DualPrimal.twin_cost
#print axioms DualPrimal.twin_criterion
#print axioms DualPrimal.twin_spectrum
#print axioms DualPrimal.reverse_gain
#print axioms DualPrimal.informed_optimum
#print axioms DualPrimal.common_factor
#print axioms DualPrimal.price_identity
#print axioms DualPrimal.price_pos
#print axioms DualPrimal.price_lower
#print axioms DualPrimal.sharp_block_price
#print axioms DualPrimal.unbounded_price
#print axioms DualPrimal.optimal_twin_value
#print axioms DualPrimal.spectral_obstruction
#print axioms DualPrimal.half_cost
#print axioms DualPrimal.half_bound
#print axioms DualPrimal.half_spectrum
#print axioms DualPrimal.twin_comparable
#print axioms DualPrimal.guarantee_on_twins
#print axioms DualPrimal.forced_half
#print axioms DualPrimal.minimax_completions
#print axioms DualPrimal.faceAverage_joint
#print axioms DualPrimal.residual_face
#print axioms DualPrimal.faceAverage_criterion
#print axioms DualPrimal.compare_face_cost
#print axioms DualPrimal.scalar_from_matrix
#print axioms DualPrimal.deluxe_identity
#print axioms DualPrimal.deluxe_stable
#print axioms DualPrimal.stable_peak
#print axioms DualPrimal.face_unit
#print axioms DualPrimal.face_peak
#print axioms DualPrimal.face_top_stable
#print axioms DualPrimal.deluxe_minimum
#print axioms DualPrimal.scalar_to_matrix_ratio
#print axioms DualPrimal.scalar_as_face
#print axioms DualPrimal.price_envelope
#print axioms DualPrimal.half_against_matrix
#print axioms DualPrimal.against_scalars
#print axioms DualPrimal.minimax_matrices
#print axioms DualPrimal.twin_equal_value
#print axioms DualPrimal.twin_deluxe
#print axioms DualPrimal.twin_common_deluxe
#print axioms DualPrimal.residual_floor
#print axioms DualPrimal.residual_minimum
#print axioms DualPrimal.proportional_spectra
#print axioms DualPrimal.deluxe_mass
#print axioms DualPrimal.reciprocal_cost
#print axioms DualPrimal.reciprocal_spectrum
#print axioms DualPrimal.crossed_deluxe
#print axioms DualPrimal.crossed_reciprocal
#print axioms DualPrimal.completion_invariant
#print axioms DualPrimal.pivot_pos
#print axioms DualPrimal.reduced_pos
#print axioms DualPrimal.link_solution
#print axioms DualPrimal.parallel_work
#print axioms DualPrimal.link_mass_pos
#print axioms DualPrimal.link_parallel
#print axioms DualPrimal.height_pos
#print axioms DualPrimal.link_gain
#print axioms DualPrimal.link_blocks
#print axioms DualPrimal.fixed_observation
#print axioms DualPrimal.link_denominator
#print axioms DualPrimal.link_numerator
#print axioms DualPrimal.link_criterion
#print axioms DualPrimal.link_spectrum
#print axioms DualPrimal.half_peak
#print axioms DualPrimal.link_deluxe
#print axioms DualPrimal.equal_link_minimum
#print axioms DualPrimal.equal_link_gap
#print axioms DualPrimal.middle_example
#print axioms DualPrimal.cost_difference
#print axioms DualPrimal.isolated_cost
#print axioms DualPrimal.isolated_min
#print axioms DualPrimal.imbalance_pos
#print axioms DualPrimal.crossing_data
#print axioms DualPrimal.crossing_min
#print axioms DualPrimal.reflect_peak
#print axioms DualPrimal.unique_link_choice
#print axioms DualPrimal.optimal_links
#print axioms DualPrimal.parts_definite
#print axioms DualPrimal.jointMin_pos
#print axioms DualPrimal.jointMin_split
#print axioms DualPrimal.jointMin_least
#print axioms DualPrimal.diagCost_formula
#print axioms DualPrimal.all_active
#print axioms DualPrimal.mix_identity
#print axioms DualPrimal.mix_lower
#print axioms DualPrimal.fixed_pair_minimum
#print axioms DualPrimal.tailor_pair
#print axioms DualPrimal.single_test_maximum
#print axioms DualPrimal.two_weight_gap
#print axioms DualPrimal.window_order
#print axioms DualPrimal.window_mono
#print axioms DualPrimal.fixed_window_mono
#print axioms DualPrimal.test_window_antitone
#print axioms DualPrimal.window_iff
#print axioms DualPrimal.clip_lower
#print axioms DualPrimal.clip_nonnegative
#print axioms DualPrimal.clip_attained
#print axioms DualPrimal.scaled_diagonal
#print axioms DualPrimal.fit_lower
#print axioms DualPrimal.fit_attained
#print axioms DualPrimal.test_iff_fit
#print axioms DualPrimal.jump_scale
#print axioms DualPrimal.jump_range
#print axioms DualPrimal.faceDen_positive
#print axioms DualPrimal.fit_scale
#print axioms DualPrimal.fit_sort
#print axioms DualPrimal.jump_fold
#print axioms DualPrimal.fit_signed
#print axioms DualPrimal.peak_greatest
#print axioms DualPrimal.peak_directions
#print axioms DualPrimal.end_slack
#print axioms DualPrimal.endpoint_bound
#print axioms DualPrimal.endpoint_test
#print axioms DualPrimal.endpoint_unique
#print axioms DualPrimal.box_fixed_optimum
#print axioms DualPrimal.end_positive
#print axioms DualPrimal.first_window_peak
#print axioms DualPrimal.first_unique_ratio
#print axioms DualPrimal.fit_two_arcs
#print axioms DualPrimal.arc_comparison
#print axioms DualPrimal.outer_below
#print axioms DualPrimal.tied_ratios
#print axioms DualPrimal.fit_antitone
#print axioms DualPrimal.zero_ratio
#print axioms DualPrimal.axis_strict
#print axioms DualPrimal.plateau_peak
#print axioms DualPrimal.contact_root
#print axioms DualPrimal.contact_exists
#print axioms DualPrimal.contact_square
#print axioms DualPrimal.contact_equation
#print axioms DualPrimal.contact_larger_root
#print axioms DualPrimal.interior_contact
#print axioms DualPrimal.contact_bounds
#print axioms DualPrimal.interior_peak
#print axioms DualPrimal.fitted_peak
#print axioms DualPrimal.box_fitted_optimum
#print axioms DualPrimal.all_peak_directions
#print axioms DualPrimal.middle_strict
#print axioms DualPrimal.opening_threshold
#print axioms DualPrimal.fixed_threshold
#print axioms DualPrimal.saturation_threshold
#print axioms DualPrimal.gap_saturates
#print axioms DualPrimal.bounded_thresholds
#print axioms DualPrimal.printed_denominator
#print axioms DualPrimal.ray_value
#print axioms DualPrimal.ray_test_iff
#print axioms DualPrimal.max_of_ray_minima
#print axioms DualPrimal.fixed_attains
#print axioms DualPrimal.fixed_upper_iff
#print axioms DualPrimal.min_of_fixed_maxima
#print axioms DualPrimal.active_ratio_iff
#print axioms DualPrimal.first_threshold_ties
#print axioms DualPrimal.plateau_directions
#print axioms DualPrimal.window_forms
#print axioms DualPrimal.window_pair_surjective
#print axioms DualPrimal.window_input
#print axioms DualPrimal.window_output
#print axioms DualPrimal.diagonal_floor
#print axioms DualPrimal.assembled_criterion
#print axioms DualPrimal.window_top_iff
#print axioms DualPrimal.corner_extrema
#print axioms DualPrimal.bounded_bddc
#print axioms DualPrimal.ratio_homogeneous
#print axioms DualPrimal.ratio_swap
#print axioms DualPrimal.ratio_chart_max
#print axioms DualPrimal.fixed_ratio_max
#print axioms DualPrimal.spectrum_equals_peak
#print axioms DualPrimal.fitting_strict
#print axioms DualPrimal.fitted_strict_before
#print axioms DualPrimal.fitted_value_drop
#print axioms DualPrimal.gap_growth
#print axioms DualPrimal.full_interval
#print axioms DualPrimal.den_strict
#print axioms DualPrimal.axis_unrestricted
#print axioms DualPrimal.real_ray_value
#print axioms DualPrimal.excess_nonneg
#print axioms DualPrimal.excess_axis
#print axioms DualPrimal.ratio_positive
#print axioms DualPrimal.excess_scaled
#print axioms DualPrimal.excess_aligned
#print axioms DualPrimal.excess_comparison
#print axioms DualPrimal.excess_zero_iff
#print axioms DualPrimal.change_radius_spec
#print axioms DualPrimal.change_sign_factor
#print axioms DualPrimal.change_before
#print axioms DualPrimal.change_after
#print axioms DualPrimal.split_distance
#print axioms DualPrimal.early_distance
#print axioms DualPrimal.distance_under_full
#print axioms DualPrimal.early_envelope
#print axioms DualPrimal.distance_square
#print axioms DualPrimal.distance_outer
#print axioms DualPrimal.arc_ratio_lt
#print axioms DualPrimal.distance_arc_bound
#print axioms DualPrimal.distance_antitone
#print axioms DualPrimal.strict_ceiling
#print axioms DualPrimal.early_distance_eq
#print axioms DualPrimal.arc_excess_margin
#print axioms DualPrimal.excess_threshold
#print axioms DualPrimal.excess_ceiling
#print axioms DualPrimal.excess_approach
#print axioms DualPrimal.excess_before
#print axioms DualPrimal.sharp_excess
#print axioms DualPrimal.excess_active_iff
#print axioms DualPrimal.pointwise_exact
#print axioms DualPrimal.not_uniform
#print axioms DualPrimal.excess_limit
#print axioms DualPrimal.distance_tail
#print axioms DualPrimal.cone_identity
#print axioms DualPrimal.distance_order
#print axioms DualPrimal.cone_maximum
#print axioms DualPrimal.scaled_identity
#print axioms DualPrimal.profile_identity
#print axioms DualPrimal.profile_all
#print axioms DualPrimal.profile_side
#print axioms DualPrimal.correction_identity
#print axioms DualPrimal.correction_peak
#print axioms DualPrimal.correction_uniform
#print axioms DualPrimal.scaled_absolute
#print axioms DualPrimal.profile_uniform
#print axioms DualPrimal.sharp_profile_bracket
#print axioms DualPrimal.sharp_profile_limit
#print axioms DualPrimal.soft_residual
#print axioms DualPrimal.filter_identity
#print axioms DualPrimal.fixed_active_iff
#print axioms DualPrimal.small_ratio_bounds
#print axioms DualPrimal.scaled_range
#print axioms DualPrimal.finite_peak_root
#print axioms DualPrimal.peak_cross
#print axioms DualPrimal.peak_slack_pos
#print axioms DualPrimal.inverse_width
#print axioms DualPrimal.finite_profile_eq
#print axioms DualPrimal.finite_strict_peak
#print axioms DualPrimal.finite_peak_characterization
#print axioms DualPrimal.peak_displacement
#print axioms DualPrimal.finite_peak_limit
#print axioms DualPrimal.factor_order
#print axioms DualPrimal.finite_peak_moves
#print axioms DualPrimal.displacement_remainder
#print axioms DualPrimal.scaled_shift_above
#print axioms DualPrimal.second_shift_limit
#print axioms DualPrimal.phase_den_pos
#print axioms DualPrimal.switch_strict
#print axioms DualPrimal.first_small
#print axioms DualPrimal.switch_data
#print axioms DualPrimal.choice_data
#print axioms DualPrimal.phase_slack
#print axioms DualPrimal.phase_bound_best
#print axioms DualPrimal.phase_fixed_unique
#print axioms DualPrimal.phase_fixed_least
#print axioms DualPrimal.phase_axis
#print axioms DualPrimal.phase_equal
#print axioms DualPrimal.phase_one_pos
#print axioms DualPrimal.phase_peak_exists
#print axioms DualPrimal.phase_floor
#print axioms DualPrimal.phase_peak_unique
#print axioms DualPrimal.phase_fold
#print axioms DualPrimal.phase_peak_greatest
#print axioms DualPrimal.phase_minimax
#print axioms DualPrimal.phase_no_gain
#print axioms DualPrimal.phase_arcs
#print axioms DualPrimal.phase_lim_small
#print axioms DualPrimal.phase_lim_large
#print axioms DualPrimal.phase_saturation_upper
#print axioms DualPrimal.phase_saturation_iff
#print axioms DualPrimal.phase_balanced
#print axioms DualPrimal.phase_open_data
#print axioms DualPrimal.phase_open_iff
#print axioms DualPrimal.phase_middle_root
#print axioms DualPrimal.phase_contact
#print axioms DualPrimal.phase_mid_solution
#print axioms DualPrimal.phase_tied
#print axioms DualPrimal.phase_after_tie
#print axioms DualPrimal.phase_scale_criterion
#print axioms DualPrimal.phase_reference
#print axioms DualPrimal.phase_quarter
#print axioms DualPrimal.primalCoupling_range
#print axioms DualPrimal.primalCoupling_inverse
#print axioms DualPrimal.primalCoupling_anchors
#print axioms DualPrimal.primal_squares
#print axioms DualPrimal.primal_positive
#print axioms DualPrimal.primal_positive_iff
#print axioms DualPrimal.primal_split
#print axioms DualPrimal.primal_minimum
#print axioms DualPrimal.primal_normalization
#print axioms DualPrimal.primal_family_anchor
#print axioms DualPrimal.phase_forms
#print axioms DualPrimal.phase_input
#print axioms DualPrimal.phase_output
#print axioms DualPrimal.phase_cost_unit
#print axioms DualPrimal.primal_scale_positive
#print axioms DualPrimal.phase_assembled_criterion
#print axioms DualPrimal.phase_spectrum
#print axioms DualPrimal.phase_spectrum_iff
#print axioms DualPrimal.primalCoupling_quarter
#print axioms DualPrimal.primalCoupling_two_fifths
#print axioms DualPrimal.phase_forms_anchor
#print axioms DualPrimal.phase_spectrum_anchor
#print axioms DualPrimal.phase_relative_contact
#print axioms DualPrimal.phase_relative
#print axioms DualPrimal.relative_radicals_three
#print axioms DualPrimal.phase_relative_three
#print axioms DualPrimal.phase_relative_sharp
#print axioms DualPrimal.physical_parameter_strict
#print axioms DualPrimal.physical_left_strict
#print axioms DualPrimal.physical_right_strict
#print axioms DualPrimal.physical_right_transform
#print axioms DualPrimal.physical_gap_contact
#print axioms DualPrimal.physical_two_bounds
#print axioms DualPrimal.phase_physical_core
#print axioms DualPrimal.phase_physical_sharp
#print axioms DualPrimal.phase_corner_iff
#print axioms DualPrimal.phase_two_sharp_bounds
#print axioms DualPrimal.phase_attained
#print axioms DualPrimal.phase_best_spectrum
#print axioms DualPrimal.phase_path_signs
#print axioms DualPrimal.phase_fan
#print axioms DualPrimal.phase_path_limit
#print axioms DualPrimal.phase_selection_limit
#print axioms DualPrimal.phase_no_continuous_selection
#print axioms DualPrimal.phase_before_axis
#print axioms DualPrimal.phase_rate_balance
#print axioms DualPrimal.phase_rate_formula
#print axioms DualPrimal.phase_rate_value
#print axioms DualPrimal.phase_root_continuous
#print axioms DualPrimal.phase_finite_rate_limit
#print axioms DualPrimal.phase_infinite_rate_limit
#print axioms DualPrimal.phase_quarter_limit
#print axioms DualPrimal.phase_mean_jump
#print axioms DualPrimal.phase_mean_center
#print axioms DualPrimal.phase_mean_direction
#print axioms DualPrimal.phase_moment_pos
#print axioms DualPrimal.phase_diagonal_data
#print axioms DualPrimal.phase_mixed_excess
#print axioms DualPrimal.phase_mixed_iff
#print axioms DualPrimal.phase_mixed_rank
#print axioms DualPrimal.phase_mixed_weights
#print axioms DualPrimal.phase_mixed_value
#print axioms DualPrimal.phase_mixed_mass
#print axioms DualPrimal.phase_mixed_pair
#print axioms DualPrimal.phase_single_test
#print axioms DualPrimal.phase_single_improves
#print axioms DualPrimal.phase_moment_slack
#print axioms DualPrimal.phase_mean_slack
#print axioms DualPrimal.phase_mean_down
#print axioms DualPrimal.phase_support_iff
#print axioms DualPrimal.phase_mean_le
#print axioms DualPrimal.phase_mixed_criterion
#print axioms DualPrimal.phase_mixed_equal
#print axioms DualPrimal.phase_mixed_zero
#print axioms DualPrimal.phase_mixed_threshold
#print axioms DualPrimal.phase_mixed_rank_one
#print axioms DualPrimal.phase_mixed_exists
#print axioms DualPrimal.phase_mixed_all_rank_two
#print axioms DualPrimal.phase_mixed_some_rank_two
#print axioms DualPrimal.phase_mixed_value_all
#print axioms DualPrimal.phase_moment_columns
#print axioms DualPrimal.phase_moment_single_iff
#print axioms DualPrimal.phase_moment_two_tests
#print axioms DualPrimal.phase_mixed_unique_iff
#print axioms DualPrimal.reference_pair_coefficients
#print axioms DualPrimal.reference_mass_data
#print axioms DualPrimal.reference_envelope_square
#print axioms DualPrimal.reference_pair_optimum
#print axioms DualPrimal.reference_envelope_max
#print axioms DualPrimal.reference_envelope_values
#print axioms DualPrimal.reference_pair_maximin
#print axioms DualPrimal.reference_pair_moment
#print axioms DualPrimal.reference_test_offset
#print axioms DualPrimal.reference_single_optimum
#print axioms DualPrimal.reference_single_maximin
#print axioms DualPrimal.reference_envelope_comparison
#print axioms DualPrimal.reference_diagonal_plot
#print axioms DualPrimal.reference_envelope_plot
#print axioms DualPrimal.reference_envelope_interval
#print axioms DualPrimal.growth_parameters
#print axioms DualPrimal.growth_component
#print axioms DualPrimal.growth_lower
#print axioms DualPrimal.growth_square
#print axioms DualPrimal.growth_ray
#print axioms DualPrimal.growth_spectral_sharp
#print axioms DualPrimal.growth_reference
#print axioms DualPrimal.phase_at_first
#print axioms DualPrimal.phase_fitted_drop
#print axioms DualPrimal.phase_first_before_last
#print axioms DualPrimal.phase_gap_peak
#print axioms DualPrimal.phase_physical_extrema
#print axioms DualPrimal.slope_denominator_pos
#print axioms DualPrimal.physical_slope_formula
#print axioms DualPrimal.slope_polynomial_order
#print axioms DualPrimal.slope_polynomial_strict
#print axioms DualPrimal.slope_root
#print axioms DualPrimal.slope_root_signs
#print axioms DualPrimal.slope_divided_difference
#print axioms DualPrimal.slope_remainder_lower
#print axioms DualPrimal.slope_remainder_pos
#print axioms DualPrimal.slope_small_argument
#print axioms DualPrimal.physical_slope_gt_iff
#print axioms DualPrimal.physical_slope_derivative
#print axioms DualPrimal.physical_slope_increasing
#print axioms DualPrimal.physical_slope_decreasing
#print axioms DualPrimal.physical_slope_peak
#print axioms DualPrimal.physical_peak_bracket
#print axioms DualPrimal.physical_peak_values
#print axioms DualPrimal.growth_curvature_data
#print axioms DualPrimal.growth_curvature_component
#print axioms DualPrimal.growth_quadratic
#print axioms DualPrimal.growth_step_identity
#print axioms DualPrimal.growth_step_admissible
#print axioms DualPrimal.growth_step_square
#print axioms DualPrimal.growth_step_optimal
#print axioms DualPrimal.growth_spectral_quadratic
#print axioms DualPrimal.growth_curvature_sharp
#print axioms DualPrimal.growth_curvature_example
#print axioms DualPrimal.growth_curvature_anchor
#print axioms DualPrimal.reference_curvature_test
#print axioms DualPrimal.reference_curvature_component
#print axioms DualPrimal.reference_curvature_lower
#print axioms DualPrimal.reference_curvature_ray
#print axioms DualPrimal.reference_curvature_data
#print axioms DualPrimal.reference_curvature_spectrum
#print axioms DualPrimal.reference_curvature_sharp
#print axioms DualPrimal.reflection_injective
#print axioms DualPrimal.reflection_span
#print axioms DualPrimal.reflection_independent
#print axioms DualPrimal.reflection_space
#print axioms DualPrimal.reflection_symmetric
#print axioms DualPrimal.reflection_target
#print axioms DualPrimal.reflection_norm
#print axioms DualPrimal.reflection_circle_compact
#print axioms DualPrimal.reflection_euclidean
#print axioms DualPrimal.reflection_scalar_fit
#print axioms DualPrimal.reflection_per_jump
#print axioms DualPrimal.reflection_worst_exists
#print axioms DualPrimal.reflection_axis_mean
#print axioms DualPrimal.reflection_fixed_floor
#print axioms DualPrimal.reflection_zero_worst
#print axioms DualPrimal.reflection_unique_best
#print axioms DualPrimal.reflection_minimax_gap
#print axioms DualPrimal.trace_annihilator
#print axioms DualPrimal.trace_identity
#print axioms DualPrimal.trace_diagonal
#print axioms DualPrimal.trace_axis
#print axioms DualPrimal.trace_fixed
#print axioms DualPrimal.trace_fewer
#print axioms DualPrimal.trace_full
#print axioms DualPrimal.trace_two_blocks
#print axioms DualPrimal.moment_action
#print axioms DualPrimal.moment_inner
#print axioms DualPrimal.moment_entry_symm
#print axioms DualPrimal.moment_map_injective
#print axioms DualPrimal.moment_exists_inverse
#print axioms DualPrimal.moment_dual_row
#print axioms DualPrimal.moment_inverse_symm
#print axioms DualPrimal.moment_inverse_injective
#print axioms DualPrimal.moment_inverse_diag
#print axioms DualPrimal.moment_trace_pos
#print axioms DualPrimal.moment_loss_nonneg
#print axioms DualPrimal.moment_singular
#print axioms DualPrimal.moment_fit_admissible
#print axioms DualPrimal.moment_loss_rows
#print axioms DualPrimal.moment_scaled_row
#print axioms DualPrimal.moment_scaled_expansion
#print axioms DualPrimal.moment_scaled_gap
#print axioms DualPrimal.moment_scaled_minimum
#print axioms DualPrimal.moment_minimum
#print axioms DualPrimal.moment_gap
#print axioms DualPrimal.moment_zero_iff
#print axioms DualPrimal.moment_unique
#print axioms DualPrimal.moment_map_eye
#print axioms DualPrimal.moment_optimal_iff
#print axioms DualPrimal.attenuation_entry
#print axioms DualPrimal.attenuation_map
#print axioms DualPrimal.attenuation_dual
#print axioms DualPrimal.attenuation_sum_leverage
#print axioms DualPrimal.attenuation_sum_dual
#print axioms DualPrimal.attenuation_leverage_eq
#print axioms DualPrimal.attenuation_leverage
#print axioms DualPrimal.attenuation_trace
#print axioms DualPrimal.attenuation_trace_pos
#print axioms DualPrimal.attenuation_equation
#print axioms DualPrimal.attenuation_value
#print axioms DualPrimal.attenuation_singular
#print axioms DualPrimal.attenuation_injective
#print axioms DualPrimal.attenuation_criterion
#print axioms DualPrimal.attenuation_budget
#print axioms DualPrimal.attenuation_cost
#print axioms DualPrimal.attenuation_no_reserve
#print axioms DualPrimal.probe_square
#print axioms DualPrimal.probe_gap_row
#print axioms DualPrimal.probe_gap_identity
#print axioms DualPrimal.probe_gap_nonneg
#print axioms DualPrimal.probe_stability
#print axioms DualPrimal.probe_bound
#print axioms DualPrimal.probe_matching
#print axioms DualPrimal.probe_uniform_bound
#print axioms DualPrimal.frame_identity_inverse
#print axioms DualPrimal.frame_unit_orthogonal
#print axioms DualPrimal.reserve_sum
#print axioms DualPrimal.reserve_pos
#print axioms DualPrimal.reserve_cost
#print axioms DualPrimal.reserve_balance
#print axioms DualPrimal.level_mass
#print axioms DualPrimal.level_unit
#print axioms DualPrimal.level_separation
#print axioms DualPrimal.level_spans
#print axioms DualPrimal.level_action
#print axioms DualPrimal.level_dual
#print axioms DualPrimal.level_statistics
#print axioms DualPrimal.reserve_short
#print axioms DualPrimal.reserve_above_one
#print axioms DualPrimal.reserve_zero_gap
#print axioms DualPrimal.reserve_stationary
#print axioms DualPrimal.reserve_mass_relations
#print axioms DualPrimal.reserve_leverage
#print axioms DualPrimal.reserve_unique_masses
#print axioms DualPrimal.reserve_all_designs
#print axioms DualPrimal.level_attains
#print axioms DualPrimal.sample_pair
#print axioms DualPrimal.sample_loss
#print axioms DualPrimal.floor_basic
#print axioms DualPrimal.floor_total_pos
#print axioms DualPrimal.floor_direction_spans
#print axioms DualPrimal.floor_cauchy
#print axioms DualPrimal.floor_probe_necessary
#print axioms DualPrimal.floor_square
#print axioms DualPrimal.floor_support
#print axioms DualPrimal.floor_support_total
#print axioms DualPrimal.floor_budget
#print axioms DualPrimal.floor_stability
#print axioms DualPrimal.floor_bound
#print axioms DualPrimal.floor_unique_masses
#print axioms DualPrimal.floor_short
#print axioms DualPrimal.frame_interior_iff
#print axioms DualPrimal.frame_binary_count
#print axioms DualPrimal.frame_binary
#print axioms DualPrimal.frame_fractional_pair
#print axioms DualPrimal.frame_pair_sum
#print axioms DualPrimal.frame_boundary_values
#print axioms DualPrimal.frame_mix_coefficients
#print axioms DualPrimal.frame_boundary_orthogonal
#print axioms DualPrimal.frame_mix_mass
#print axioms DualPrimal.frame_mix_preserves
#print axioms DualPrimal.frame_boundary_shrink
#print axioms DualPrimal.frame_mix_restore
#print axioms DualPrimal.frame_realization
#print axioms DualPrimal.design_quad_admissible
#print axioms DualPrimal.design_quad_sum
#print axioms DualPrimal.design_quad_budget
#print axioms DualPrimal.design_quad_profile
#print axioms DualPrimal.design_quad_level
#print axioms DualPrimal.design_quad_active
#print axioms DualPrimal.design_quad_lower
#print axioms DualPrimal.design_quad_plateau
#print axioms DualPrimal.design_quad_upper
#print axioms DualPrimal.design_quad_masses
#print axioms DualPrimal.design_quad_active_masses
#print axioms DualPrimal.design_quad_plateau_masses
#print axioms DualPrimal.spread_vertex
#print axioms DualPrimal.spread_loss
#print axioms DualPrimal.spread_vertex_loss
#print axioms DualPrimal.spread_affine
#print axioms DualPrimal.spread_protects_iff
#print axioms DualPrimal.spread_values
#print axioms DualPrimal.floor_frame_dot
#print axioms DualPrimal.floor_frame_diag
#print axioms DualPrimal.floor_frame_weight
#print axioms DualPrimal.floor_frame_pair
#print axioms DualPrimal.floor_frame_remainder
#print axioms DualPrimal.floor_frame_scale
#print axioms DualPrimal.floor_frame_mass
#print axioms DualPrimal.floor_frame_sample
#print axioms DualPrimal.floor_frame_power
#print axioms DualPrimal.floor_frame_gap
#print axioms DualPrimal.floor_frame_safe
#print axioms DualPrimal.floor_frame_equal
#print axioms DualPrimal.floor_attains
#print axioms DualPrimal.floor_plane_term
#print axioms DualPrimal.floor_plane_low
#print axioms DualPrimal.floor_plane_high
#print axioms DualPrimal.floor_quad_profile
#print axioms DualPrimal.floor_plane_low_masses
#print axioms DualPrimal.floor_plane_high_masses
#print axioms DualPrimal.floor_quad_masses
#print axioms DualPrimal.floor_plane_trace_active_mass
#print axioms DualPrimal.floor_plane_trace_plateau_mass
#print axioms DualPrimal.floor_plane_middle_difference
#print axioms DualPrimal.floor_plane_plateau_difference
#print axioms DualPrimal.floor_plane_mass_switch
#print axioms DualPrimal.floor_plane_examples
#print axioms DualPrimal.plane_axes_mass
#print axioms DualPrimal.plane_axes_inverse
#print axioms DualPrimal.plane_axes_statistics
#print axioms DualPrimal.plane_axes_reserve
#print axioms DualPrimal.plane_axes_protects
#print axioms DualPrimal.plane_axes_tail
#print axioms DualPrimal.plane_axes_trace_iff
#print axioms DualPrimal.plane_axes_samples
#print axioms DualPrimal.plane_axes_power
#print axioms DualPrimal.plane_axes_safe
#print axioms DualPrimal.plane_axes_floor_iff
#print axioms DualPrimal.reserve_leverage_level
#print axioms DualPrimal.reserve_cost_level
#print axioms DualPrimal.reserve_common_levels
#print axioms DualPrimal.design_plane_live
#print axioms DualPrimal.design_plane_low
#print axioms DualPrimal.design_plane_split
#print axioms DualPrimal.design_plane_middle
#print axioms DualPrimal.design_plane_high
#print axioms DualPrimal.design_plane_den_pos
#print axioms DualPrimal.design_plane_ceiling_gap
#print axioms DualPrimal.design_plane_plateau_gap
#print axioms DualPrimal.design_plane_tight_gap
#print axioms DualPrimal.design_plane_strict_ceiling
#print axioms DualPrimal.design_plane_strict_plateau
#print axioms DualPrimal.design_plane_strict_tight
#print axioms DualPrimal.design_plane_endpoints
#print axioms DualPrimal.design_plane_plateau_margin
#print axioms DualPrimal.design_four_den_pos
#print axioms DualPrimal.design_four_fraction
#print axioms DualPrimal.design_four_plateau_gap
#print axioms DualPrimal.design_four_tight_gap
#print axioms DualPrimal.design_four_strict_plateau
#print axioms DualPrimal.design_four_strict_tight
#print axioms DualPrimal.design_four_endpoints
#print axioms DualPrimal.design_four_plateau_margin
#print axioms DualPrimal.design_contact
#print axioms DualPrimal.design_plane_ceiling_contact
#print axioms DualPrimal.design_plane_plateau_contact
#print axioms DualPrimal.design_four_plateau_contact
#print axioms DualPrimal.tight_inverse
#print axioms DualPrimal.tight_statistics
#print axioms DualPrimal.tight_value_test
#print axioms DualPrimal.tight_realization
#print axioms DualPrimal.tight_bottleneck
#print axioms DualPrimal.tight_optimum
#print axioms DualPrimal.tight_solution
#print axioms DualPrimal.design_plane_tight_low
#print axioms DualPrimal.design_plane_tight
#print axioms DualPrimal.design_four_tight
#print axioms DualPrimal.reaction_floor_rows
#print axioms DualPrimal.reaction_floor_square
#print axioms DualPrimal.reaction_floor_sum
#print axioms DualPrimal.reaction_floor_vector_iff
#print axioms DualPrimal.reaction_floor_rectangular
#print axioms DualPrimal.reaction_floor_iff
#print axioms DualPrimal.reaction_floor_spread_iff
#print axioms DualPrimal.reaction_floor_spread_rectangular
#print axioms DualPrimal.reaction_floor_cauchy
#print axioms DualPrimal.reaction_floor_action
#print axioms DualPrimal.reaction_floor_sub
#print axioms DualPrimal.reaction_floor_response
#print axioms DualPrimal.reaction_floor_response_iff
#print axioms DualPrimal.reserve_optimum
#print axioms DualPrimal.reserve_solution
#print axioms DualPrimal.design_plane_exact
#print axioms DualPrimal.design_quad_exact
#print axioms DualPrimal.floor_optimum
#print axioms DualPrimal.floor_solution
#print axioms DualPrimal.common_design_iff
#print axioms DualPrimal.common_levels_optima
#print axioms DualPrimal.floor_plane_exact
#print axioms DualPrimal.floor_quad_exact
#print axioms DualPrimal.frontier_square
#print axioms DualPrimal.frontier_head_limit
#print axioms DualPrimal.frontier_tail_limit
#print axioms DualPrimal.frontier_support_left
#print axioms DualPrimal.frontier_support_right
#print axioms DualPrimal.frontier_direction
#print axioms DualPrimal.frontier_tail
#print axioms DualPrimal.frontier_upper
#print axioms DualPrimal.frontier_exact
#print axioms DualPrimal.frontier_allocation
#print axioms DualPrimal.frontier_branch
#print axioms DualPrimal.frontier_start
#print axioms DualPrimal.frontier_end
#print axioms DualPrimal.frontier_empty
#print axioms DualPrimal.frontier_limits
#print axioms DualPrimal.frontier_clamp
#print axioms DualPrimal.frontier_constrained
#print axioms DualPrimal.frontier_end_witness
#print axioms DualPrimal.plane_axes_first
#print axioms DualPrimal.frontier_same_mass
#print axioms DualPrimal.frontier_coincidence
#print axioms DualPrimal.frontier_cost
#print axioms DualPrimal.frontier_examples
#print axioms DualPrimal.balance_exchange
#print axioms DualPrimal.balance_redistribute
#print axioms DualPrimal.balance_exists
#print axioms DualPrimal.mix_total
#print axioms DualPrimal.mix_moment_bound
#print axioms DualPrimal.mix_admissible
#print axioms DualPrimal.pool_exists
#print axioms DualPrimal.scale_sample
#print axioms DualPrimal.scale_mass
#print axioms DualPrimal.scale_spans
#print axioms DualPrimal.scale_orthogonal
#print axioms DualPrimal.scale_action
#print axioms DualPrimal.scale_dual
#print axioms DualPrimal.scale_statistics
#print axioms DualPrimal.scale_monotone
#print axioms DualPrimal.scale_safe
#print axioms DualPrimal.scale_protects
#print axioms DualPrimal.scale_sufficient
#print axioms DualPrimal.joint_row
#print axioms DualPrimal.joint_rescale
#print axioms DualPrimal.joint_necessary
#print axioms DualPrimal.joint_profile_iff
#print axioms DualPrimal.scalar_support_row
#print axioms DualPrimal.scalar_certificate_bound
#print axioms DualPrimal.scalar_certificate_gap
#print axioms DualPrimal.scalar_certificate_minimal
#print axioms DualPrimal.scalar_certificate_unique
#print axioms DualPrimal.scalar_fill
#print axioms DualPrimal.scalar_cap_order
#print axioms DualPrimal.scalar_clip_row
#print axioms DualPrimal.scalar_certificate_clip
#print axioms DualPrimal.joint_weight_pos
#print axioms DualPrimal.joint_weight_pool
#print axioms DualPrimal.joint_weight_floor
#print axioms DualPrimal.joint_weight_price
#print axioms DualPrimal.joint_to_scalar
#print axioms DualPrimal.joint_price_pos
#print axioms DualPrimal.joint_clip_row
#print axioms DualPrimal.joint_clip_cost
#print axioms DualPrimal.joint_clip_exists
#print axioms DualPrimal.joint_from_clip
#print axioms DualPrimal.joint_scalar_iff
#print axioms DualPrimal.joint_one_parameter
#print axioms DualPrimal.joint_of_minimum
#print axioms DualPrimal.joint_certificate
#print axioms DualPrimal.limit_monotone
#print axioms DualPrimal.limit_strict
#print axioms DualPrimal.limit_root
#print axioms DualPrimal.limit_continuous
#print axioms DualPrimal.limit_selection
#print axioms DualPrimal.triple_support_of_bounds
#print axioms DualPrimal.triple_tied
#print axioms DualPrimal.triple_single
#print axioms DualPrimal.triple_live
#print axioms DualPrimal.triple_level
#print axioms DualPrimal.triple_direction
#print axioms DualPrimal.triple_empty
#print axioms DualPrimal.triple_base_support
#print axioms DualPrimal.triple_shared_support
#print axioms DualPrimal.triple_free_support
#print axioms DualPrimal.triple_floor_support
#print axioms DualPrimal.triple_optimum
#print axioms DualPrimal.triple_base
#print axioms DualPrimal.triple_shared
#print axioms DualPrimal.triple_free
#print axioms DualPrimal.triple_floor
#print axioms DualPrimal.triple_frontier
#print axioms DualPrimal.triple_above
#print axioms DualPrimal.triple_contact
#print axioms DualPrimal.triple_multiplier_growth
#print axioms DualPrimal.triple_multiplier_endpoints
#print axioms DualPrimal.triple_scenarios
#print axioms DualPrimal.capacity_cancel
#print axioms DualPrimal.capacity_continuous
#print axioms DualPrimal.capacity_selection
#print axioms DualPrimal.strict_capacity_open
#print axioms DualPrimal.weak_capacity_open
#print axioms DualPrimal.weak_capacity_zero
#print axioms DualPrimal.capacity_large_parameter
#print axioms DualPrimal.strict_capacity_large
#print axioms DualPrimal.capacity_meet
#print axioms DualPrimal.scalar_crossing
#print axioms DualPrimal.capacity_no_domination
#print axioms DualPrimal.capacity_levels_order
#print axioms DualPrimal.capacity_sums_monotone
#print axioms DualPrimal.capacity_step
#print axioms DualPrimal.capacity_geometric
#print axioms DualPrimal.capacity_midpoint
#print axioms DualPrimal.capacity_start
#print axioms DualPrimal.scalar_bisection
#print axioms DualPrimal.tied_weight_pos
#print axioms DualPrimal.tied_floor_cost
#print axioms DualPrimal.tied_allocation
#print axioms DualPrimal.tied_level
#print axioms DualPrimal.tied_capacity_sums
#print axioms DualPrimal.tied_interval_lower
#print axioms DualPrimal.tied_crossing_interval
#print axioms DualPrimal.tied_certificate
#print axioms DualPrimal.tied_nonunique
#print axioms DualPrimal.tied_optimum
#print axioms DualPrimal.joint_ceiling_support
#print axioms DualPrimal.joint_ceiling_sum
#print axioms DualPrimal.joint_infeasible
#print axioms DualPrimal.joint_support
#print axioms DualPrimal.joint_row_equality
#print axioms DualPrimal.joint_scale_bound
#print axioms DualPrimal.joint_defect_square
#print axioms DualPrimal.joint_defect_zero
#print axioms DualPrimal.joint_pullback
#print axioms DualPrimal.joint_no_excess
#print axioms DualPrimal.joint_rigidity
#print axioms DualPrimal.joint_scalar_pooled
#print axioms DualPrimal.joint_factor
#print axioms DualPrimal.joint_all_designs
#print axioms DualPrimal.price_nonneg
#print axioms DualPrimal.price_weighted
#print axioms DualPrimal.price_exact
#print axioms DualPrimal.floor_price_identity
#print axioms DualPrimal.price_ceiling
#print axioms DualPrimal.price_square
#print axioms DualPrimal.price_line
#print axioms DualPrimal.joint_tangent
#print axioms DualPrimal.joint_concavity
#print axioms DualPrimal.joint_concave
#print axioms DualPrimal.threshold_level_pos
#print axioms DualPrimal.threshold_ratio_order
#print axioms DualPrimal.threshold_capacity
#print axioms DualPrimal.threshold_component
#print axioms DualPrimal.threshold_continuous
#print axioms DualPrimal.threshold_monotone
#print axioms DualPrimal.threshold_gap
#print axioms DualPrimal.threshold_large
#print axioms DualPrimal.threshold_pair
#print axioms DualPrimal.threshold_row
#print axioms DualPrimal.threshold_unit
#print axioms DualPrimal.threshold_support
#print axioms DualPrimal.corner_level_strict
#print axioms DualPrimal.corner_is_interior
#print axioms DualPrimal.corner_two_lines
#print axioms DualPrimal.joint_corner_criterion
#print axioms DualPrimal.many_capacity
#print axioms DualPrimal.many_ratio
#print axioms DualPrimal.many_square_profile
#print axioms DualPrimal.many_weights_bound
#print axioms DualPrimal.many_weights_strict
#print axioms DualPrimal.many_nonmaximal
#print axioms DualPrimal.many_enumerate
#print axioms DualPrimal.many_large_corner
#print axioms DualPrimal.many_square_corners
#print axioms DualPrimal.many_ramp
#print axioms DualPrimal.many_ramp_sum
#print axioms DualPrimal.many_term
#print axioms DualPrimal.many_level_formula
#print axioms DualPrimal.many_explicit
#print axioms DualPrimal.many_unbounded
#print axioms DualPrimal.threshold_free
#print axioms DualPrimal.threshold_exchange
#print axioms DualPrimal.threshold_location
#print axioms DualPrimal.threshold_profile
#print axioms DualPrimal.threshold_free_capacity
#print axioms DualPrimal.threshold_band
#print axioms DualPrimal.threshold_necessary
#print axioms DualPrimal.threshold_iff
#print axioms DualPrimal.threshold_minimum
#print axioms DualPrimal.threshold_tail_positive
#print axioms DualPrimal.threshold_expansion
#print axioms DualPrimal.threshold_finite
#print axioms DualPrimal.threshold_nested
#print axioms DualPrimal.threshold_decreasing
#print axioms DualPrimal.threshold_terminal
#print axioms DualPrimal.price_perspective
#print axioms DualPrimal.price_approach
#print axioms DualPrimal.price_approach_div
#print axioms DualPrimal.price_difference
#print axioms DualPrimal.price_variation
#print axioms DualPrimal.mem_corner_keys
#print axioms DualPrimal.corner_saturated
#print axioms DualPrimal.corner_keys_card
#print axioms DualPrimal.corner_levels_card
#print axioms DualPrimal.joint_corner_count
#print axioms DualPrimal.joint_corner_ncard
#print axioms DualPrimal.many_corner_lower
#print axioms DualPrimal.many_corner_ncard
#print axioms DualPrimal.velocity_coordinate
#print axioms DualPrimal.velocity_bound
#print axioms DualPrimal.velocity_clip
#print axioms DualPrimal.velocity_sum
#print axioms DualPrimal.velocity_capacity_identity
#print axioms DualPrimal.velocity_weak
#print axioms DualPrimal.velocity_strict
#print axioms DualPrimal.price_variation_certificate
#print axioms DualPrimal.tangent_certificate
#print axioms DualPrimal.tangent_price_injective
#print axioms DualPrimal.joint_corner_iff
#print axioms DualPrimal.joint_corner_locations
#print axioms DualPrimal.joint_corner_bound
#print axioms DualPrimal.joint_corner_sharp
#print axioms DualPrimal.joint_corner_dimension
#print axioms DualPrimal.joint_corner_finite_test
#print axioms DualPrimal.joint_corner_terminal
#print axioms DualPrimal.joint_many_iff
#print axioms DualPrimal.joint_six_levels
#print axioms DualPrimal.joint_six_ceiling
#print axioms DualPrimal.branch_mass_pos
#print axioms DualPrimal.branch_cost_one
#print axioms DualPrimal.large_level
#print axioms DualPrimal.branch_weight_sum
#print axioms DualPrimal.large_row
#print axioms DualPrimal.large_branch
#print axioms DualPrimal.large_clip
#print axioms DualPrimal.large_price
#print axioms DualPrimal.large_square
#print axioms DualPrimal.large_six
#print axioms DualPrimal.redundant_trial_pos
#print axioms DualPrimal.redundant_step_pos
#print axioms DualPrimal.redundant_row_bounds
#print axioms DualPrimal.redundant_row_strict
#print axioms DualPrimal.redundant_sum
#print axioms DualPrimal.redundant_profile
#print axioms DualPrimal.redundant_bound
#print axioms DualPrimal.redundant_corner
#print axioms DualPrimal.redundant_explicit
#print axioms DualPrimal.joint_corner_sharp_redundant
#print axioms DualPrimal.redundant_term
#print axioms DualPrimal.redundant_level_formula
#print axioms DualPrimal.redundant_levels
#print axioms DualPrimal.redundant_endpoint
#print axioms DualPrimal.step_triangle
#print axioms DualPrimal.step_forward
#print axioms DualPrimal.gain_identity_action
#print axioms DualPrimal.gain_identity_mass
#print axioms DualPrimal.gain_identity
#print axioms DualPrimal.step_rank_action
#print axioms DualPrimal.step_rank_loss
#print axioms DualPrimal.step_rank_gain
#print axioms DualPrimal.step_reverse
#print axioms DualPrimal.step_bound_iff
#print axioms DualPrimal.step_geometric
#print axioms DualPrimal.step_six_iff
#print axioms DualPrimal.six_parseval
#print axioms DualPrimal.six_scale_pos
#print axioms DualPrimal.six_probe_achieves
#print axioms DualPrimal.six_probe_sample
#print axioms DualPrimal.six_probe_witness
#print axioms DualPrimal.step_work_self
#print axioms DualPrimal.step_work_comm
#print axioms DualPrimal.step_work_add
#print axioms DualPrimal.step_work_sub
#print axioms DualPrimal.step_work_scale
#print axioms DualPrimal.passive_reaction_iff
#print axioms DualPrimal.step_polarization
#print axioms DualPrimal.step_reciprocal_gain
#print axioms DualPrimal.step_work_corrected
#print axioms DualPrimal.passive_gain_nonneg
#print axioms DualPrimal.passive_work_bound
#print axioms DualPrimal.passive_gain_upper
#print axioms DualPrimal.passive_rank
#print axioms DualPrimal.passive_rank_test
#print axioms DualPrimal.passive_sample_bound
#print axioms DualPrimal.passive_floor_failure
#print axioms DualPrimal.passive_gain_lower
#print axioms DualPrimal.passive_minimax
#print axioms DualPrimal.passive_design_iff
#print axioms DualPrimal.passive_six_minimax
#print axioms DualPrimal.passive_six_formula
#print axioms DualPrimal.passive_rank_path
#print axioms DualPrimal.passive_six_zero
#print axioms DualPrimal.passive_six_contraction
#print axioms DualPrimal.passive_six_radius
#print axioms DualPrimal.passive_six_design
#print axioms DualPrimal.passive_trace_reduction
#print axioms DualPrimal.passive_trace_early
#print axioms DualPrimal.passive_trace_ceiling
#print axioms DualPrimal.passive_trace_outside
#print axioms DualPrimal.passive_trace_top
#print axioms DualPrimal.passive_trace_jump
#print axioms DualPrimal.passive_trace_discontinuous
#print axioms DualPrimal.passive_trace_exists
#print axioms DualPrimal.passive_plateau
#print axioms DualPrimal.passive_support_restrict
#print axioms DualPrimal.passive_support_extend
#print axioms DualPrimal.passive_corner_transfer
#print axioms DualPrimal.passive_five_corners
#print axioms DualPrimal.passive_rate_minimax
#print axioms DualPrimal.passive_balance
#print axioms DualPrimal.passive_optimal_relaxation
#print axioms DualPrimal.passive_relaxed_example
#print axioms DualPrimal.shear_action
#print axioms DualPrimal.shear_positive_work
#print axioms DualPrimal.shear_not_reciprocal
#print axioms DualPrimal.shear_loss
#print axioms DualPrimal.shear_counterexample
#print axioms DualPrimal.nested_fixed_unique
#print axioms DualPrimal.nested_defect_limit
#print axioms DualPrimal.nested_limit_iff
#print axioms DualPrimal.nested_decay_suffices
#print axioms DualPrimal.nested_separate_iff
#print axioms DualPrimal.nested_half_maps
#print axioms DualPrimal.nested_path_exact
#print axioms DualPrimal.nested_exact_bias
#print axioms DualPrimal.nested_counterexample
#print axioms DualPrimal.nested_pair_outer_bound
#print axioms DualPrimal.nested_pair_inner_bound
#print axioms DualPrimal.nested_pair_outer
#print axioms DualPrimal.nested_pair_inner
#print axioms DualPrimal.nested_pair_iff
#print axioms DualPrimal.polar_root_exists
#print axioms DualPrimal.polar_root_increasing
#print axioms DualPrimal.polar_root_unique
#print axioms DualPrimal.polar_feasible
#print axioms DualPrimal.polar_tangent
#print axioms DualPrimal.polar_remainder
#print axioms DualPrimal.polar_minimum
#print axioms DualPrimal.polar_minimum_eq_iff
#print axioms DualPrimal.polar_root_bracket
#print axioms DualPrimal.polar_cost_bracket
#print axioms DualPrimal.polar_dot
#print axioms DualPrimal.polar_shift
#print axioms DualPrimal.polar_ge_two
#print axioms DualPrimal.polar_cap
#print axioms DualPrimal.polar_cost
#print axioms DualPrimal.polar_work
#print axioms DualPrimal.polar_unit_pair
#print axioms DualPrimal.polar_attained_gain
#print axioms DualPrimal.polar_attain
#print axioms DualPrimal.polar_threshold
#print axioms DualPrimal.polar_critical
#print axioms DualPrimal.spectral_crossing
#print axioms DualPrimal.scaled_product_lower
#print axioms DualPrimal.scaled_product
#print axioms DualPrimal.scaled_lower_pq
#print axioms DualPrimal.scaled_lower
#print axioms DualPrimal.spectral_budget
#print axioms DualPrimal.spectral_rotation
#print axioms DualPrimal.spectral_flip
#print axioms DualPrimal.spectral_critical
#print axioms DualPrimal.spectral_quarter
#print axioms DualPrimal.spectral_relaxation
#print axioms DualPrimal.spectral_gap
#print axioms DualPrimal.spectral_separation
#print axioms DualPrimal.general_shift
#print axioms DualPrimal.general_cap
#print axioms DualPrimal.gain_endpoint
#print axioms DualPrimal.gain_root
#print axioms DualPrimal.gain_feasible
#print axioms DualPrimal.gain_tangent
#print axioms DualPrimal.gain_remainder
#print axioms DualPrimal.gain_minimum
#print axioms DualPrimal.gain_unique
#print axioms DualPrimal.gain_attained_gain
#print axioms DualPrimal.gain_attain
#print axioms DualPrimal.gain_threshold
#print axioms DualPrimal.gain_critical
#print axioms DualPrimal.gain_gap
#print axioms DualPrimal.gain_window
#print axioms DualPrimal.gain_window_exists
#print axioms DualPrimal.completion_real_iff
#print axioms DualPrimal.completion_gap
#print axioms DualPrimal.completion_lower
#print axioms DualPrimal.completion_equal_iff
#print axioms DualPrimal.completion_witness
#print axioms DualPrimal.completion_minimum
#print axioms DualPrimal.completion_real_minimum
#print axioms DualPrimal.completion_comparison
#print axioms DualPrimal.completion_counterexample
#print axioms DualPrimal.completion_family_strict
#print axioms DualPrimal.completion_family_root
#print axioms DualPrimal.completion_family_witness
#print axioms DualPrimal.completion_family_identity
#print axioms DualPrimal.completion_family_bound
#print axioms DualPrimal.completion_family_minimum
#print axioms DualPrimal.completion_family_gap
