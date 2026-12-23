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
