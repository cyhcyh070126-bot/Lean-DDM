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

#print axioms DualPrimal.eigen_bounds
#print axioms DualPrimal.dual_bounds
#print axioms DualPrimal.shared_spectrum
#print axioms DualPrimal.primal_dual
#print axioms DualPrimal.unit_exception
#print axioms DualPrimal.equal_norms

#print axioms DualPrimal.assembled_form
#print axioms DualPrimal.minimum_trace
#print axioms DualPrimal.minimum_corners
#print axioms DualPrimal.fine_dimension
#print axioms DualPrimal.correction_symmetric
#print axioms DualPrimal.correction_positive
#print axioms DualPrimal.exact_weight
#print axioms DualPrimal.exact_correction
#print axioms DualPrimal.mirror_bddc
#print axioms DualPrimal.refinement_invariant

#print axioms DualPrimal.weighted_bounds
#print axioms DualPrimal.minimax_grid
#print axioms DualPrimal.energy_iff_jumps
#print axioms DualPrimal.two_jump_bound
#print axioms DualPrimal.optimum_gap
#print axioms DualPrimal.single_jump
#print axioms DualPrimal.maximin_identity
#print axioms DualPrimal.relative_gap
#print axioms DualPrimal.spectrum_iff_jumps
#print axioms DualPrimal.spectral_saddle
#print axioms DualPrimal.strict_spectral_loss
#print axioms DualPrimal.inverse_test
#print axioms DualPrimal.optimal_grid
#print axioms DualPrimal.no_restricted_rule
#print axioms DualPrimal.sharp_penalty
#print axioms DualPrimal.restriction_price
#print axioms DualPrimal.same_blocks
#print axioms DualPrimal.twin_spectrum
#print axioms DualPrimal.sharp_block_price
#print axioms DualPrimal.spectral_obstruction

#print axioms DualPrimal.minimax_completions
#print axioms DualPrimal.deluxe_identity
#print axioms DualPrimal.stable_peak
#print axioms DualPrimal.deluxe_minimum
#print axioms DualPrimal.scalar_to_matrix_ratio
#print axioms DualPrimal.half_against_matrix
#print axioms DualPrimal.minimax_matrices
#print axioms DualPrimal.twin_deluxe
#print axioms DualPrimal.twin_common_deluxe

#print axioms DualPrimal.proportional_spectra
#print axioms DualPrimal.reciprocal_spectrum
#print axioms DualPrimal.completion_invariant
#print axioms DualPrimal.fixed_observation
#print axioms DualPrimal.link_spectrum
#print axioms DualPrimal.link_deluxe
#print axioms DualPrimal.equal_link_gap
#print axioms DualPrimal.middle_example
#print axioms DualPrimal.unique_link_choice
#print axioms DualPrimal.optimal_links

#print axioms DualPrimal.parts_definite
#print axioms DualPrimal.jointMin_least
#print axioms DualPrimal.fixed_pair_minimum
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
