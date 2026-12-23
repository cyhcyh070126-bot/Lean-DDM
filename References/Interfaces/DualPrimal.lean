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
