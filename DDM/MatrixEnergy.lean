module

public import DDM.Interface
public import DDM.Error
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Finite-dimensional D-N with a relative perturbation measured against
the proposed correction. See docs/Blueprint/MatrixEnergy.md for the derivation. -/
open Matrix Filter Topology
noncomputable section
namespace DDM.MatrixEnergy

variable {J : Type*} [Fintype J]
variable {N D A : Matrix J J ℝ} {v t e : J → ℝ} {η ω Λ : ℝ}

def Q (M : Matrix J J ℝ) (x : J → ℝ) := x ⬝ᵥ (M *ᵥ x)

theorem nonneg (hn : N.PosSemidef) (x : J → ℝ) : 0 ≤ Q N x := by
  simpa only [Q, star_trivial] using hn.dotProduct_mulVec_nonneg x

theorem cross (hn : N.PosDef) (x y : J → ℝ) :
    x ⬝ᵥ (N *ᵥ y) = y ⬝ᵥ (N *ᵥ x) := by
  have he : Nᵀ = N := by simpa using hn.1.eq
  simpa only [he] using dotProduct_transpose_mulVec N x y

theorem expand (hn : N.PosDef) (x y : J → ℝ) (s : ℝ) :
    Q N (x - s • y) = Q N x - 2*s*(y ⬝ᵥ (N *ᵥ x)) + s^2*Q N y := by
  simp only [Q, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, cross hn x y]
  ring

theorem diff (hn : N.PosDef) (x y : J → ℝ) :
    Q N (x-y) = Q N x - 2*(y ⬝ᵥ (N *ᵥ x)) + Q N y := by
  simpa using expand hn x y 1

theorem relative (hn : N.PosDef) (hη : 0 ≤ η) (check : Q N t ≤ η^2*Q N v) :
    |v ⬝ᵥ (N *ᵥ t)| ≤ η * Q N v := by
  rcases hη.eq_or_lt with h | h
  · subst η
    have h0 : t = 0 := by
      by_contra hne
      have hp : 0 < Q N t := by simpa only [Q, star_trivial] using hn.dotProduct_mulVec_pos hne
      simpa using (hp.trans_le check)
    simp [h0]
  · have h₁ := nonneg hn.posSemidef (t - η • v)
    have h₂ := nonneg hn.posSemidef (t - (-η) • v)
    rw [expand hn] at h₁ h₂
    rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_right₀ h).mp <;> linarith only [check,h₁,h₂]

theorem reference_bound (hn : N.PosDef) (hd : D.PosSemidef)
    (link : N *ᵥ v = (N+D) *ᵥ e) :
    Q (N+D) e ≤ Q N v := by
  have h := nonneg hn.posSemidef (v-e)
  rw [diff hn, link] at h
  have he : Q N e ≤ Q (N+D) e := by
    rw [Q, Q, add_mulVec, dotProduct_add]
    exact le_add_of_nonneg_right (nonneg hd e)
  change 0 ≤ Q N v - 2*Q (N+D) e + Q N e at h
  linarith

theorem compare (hn : N.PosDef) (hd : D.PosSemidef) (hη : 0 ≤ η)
    (check : Q N t ≤ η^2*Q N v) (link : N *ᵥ (v-t) = (N+D) *ᵥ e) :
    Q (N+D) e ≤ (1+η)^2*Q N v := by
  apply (reference_bound hn hd link).trans
  rw [diff hn, cross hn t v]
  linarith only [check,(abs_le.mp (relative hn hη check)).1]

def rate (Λ η ω : ℝ) := 1 - ω * (2*(1-η) - ω*Λ) / (1+η)^2

theorem rate_range (hΛ : 1 ≤ Λ) (hη : 0 ≤ η) (hw : 0 < ω)
    (hs : ω*Λ < 2*(1-η)) : 0 ≤ rate Λ η ω ∧ rate Λ η ω < 1 := by
  have hp : 0 < (1+η)^2 := by positivity
  unfold rate
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith only [sq_nonneg (1-η-ω), hη,
      mul_le_mul_of_nonneg_left hΛ (sq_nonneg ω)]
  · exact sub_lt_self _ (div_pos (mul_pos hw (sub_pos.mpr hs)) hp)

theorem energy_step (hn : N.PosDef) (hd : D.PosSemidef)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (check : Q N t ≤ η^2*Q N v) (link : N *ᵥ (v-t) = (N+D) *ᵥ e) :
    Q (N+D) (e - ω • v) ≤ rate Λ η ω * Q (N+D) e := by
  have hcross : (1-η)*Q N v ≤ v ⬝ᵥ ((N+D) *ᵥ e) := by
    rw [← link,mulVec_sub,dotProduct_sub]
    change (1-η)*Q N v ≤ Q N v - _
    linarith only [(abs_le.mp (relative hn hη check)).2]
  calc
    _ ≤ Q (N+D) e - ω*(2*(1-η)-ω*Λ)*Q N v := by
      rw [expand (hn.add_posSemidef hd)]
      linarith only [mul_le_mul_of_nonneg_left hcross hw.le,
        mul_le_mul_of_nonneg_left (upper v) (sq_nonneg ω)]
    _ ≤ _ := by
      have hp := mul_pos hw (sub_pos.mpr hs)
      have hr := mul_le_mul_of_nonneg_left (compare hn hd hη check link) hp.le
      have hq : 0 < (1+η)^2 := by positivity
      rw [rate, sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div, div_le_iff₀ hq]
      linarith only [hr]


/-- The relative-to-proposal convention is a rescaled relative-to-reference
test. This identity alone does not supply the exact reference correction. -/
theorem rescaling (hn : N.PosDef) (hη : 0 ≤ η) (h1 : η < 1) (v t : J → ℝ) :
    Q N t ≤ η^2 * Q N v ↔ Q N (t - η^2 • v) ≤ η^2 * Q N (v-t) := by
  have hp : 0 < 1-η^2 := by nlinarith
  rw [expand hn, diff hn, cross hn t v]
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  · intro h
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h]

/-- Matching the relaxation to the allowable defect avoids a loss
in the generic sufficient energy factor. -/
theorem matched_step (hn : N.PosDef) (hd : D.PosSemidef)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u)
    (hw : 0 < ω) (hm : ω*Λ = 1-η^2)
    (check : Q N t ≤ η^2*Q N v) (link : N *ᵥ (v-t) = (N+D) *ᵥ e) :
    Q (N+D) (e-ω • v) ≤ (1-ω) * Q (N+D) e := by
  have h := reference_bound hn hd link
  rw [diff hn, cross hn t v] at h
  have hb : ω^2 * Q (N+D) v ≤ ω*(1-η^2) * Q N v := by
    rw [← hm, ← mul_assoc, ← sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (upper v) (sq_nonneg ω)
  rw [expand (hn.add_posSemidef hd), ← link, mulVec_sub, dotProduct_sub]
  change Q (N+D) e - 2*ω*(Q N v - _) + _ ≤ _
  linarith only [hb, mul_le_mul_of_nonneg_left h hw.le, mul_le_mul_of_nonneg_left check hw.le]

variable [DecidableEq J]

/-- Unrelaxed proposed correction. A rejected proposal can always be
replaced by the reference solve, meaning δ = 0. -/
def proposal (N D : Matrix J J ℝ) (b c x δ : J → ℝ) :=
  N⁻¹ *ᵥ (Interface.reaction N b x + Interface.reaction D c x + δ)

def accepts (N D : Matrix J J ℝ) (b c x δ : J → ℝ) (η : ℝ) :=
  Q N (N⁻¹ *ᵥ δ) ≤ η^2*Q N (proposal N D b c x δ)

theorem fallback (hn : N.PosDef) (D : Matrix J J ℝ) (b c x : J → ℝ) (η : ℝ) :
    accepts N D b c x 0 η := by
  have h := mul_nonneg (sq_nonneg η) (nonneg hn.posSemidef (proposal N D b c x 0))
  simpa [accepts,Q] using h

theorem correction (hn : N.PosDef) (b c x z δ : J → ℝ) (hz : (N+D) *ᵥ z = b+c) :
    N *ᵥ (proposal N D b c x δ - N⁻¹ *ᵥ δ) = (N+D) *ᵥ (x-z) := by
  have hi := mul_nonsing_inv N ((N.isUnit_iff_isUnit_det.mp hn.isUnit))
  rw [proposal, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hi, one_mulVec, one_mulVec,
      add_sub_cancel_right, mulVec_sub, hz, add_mulVec, Interface.reaction, Interface.reaction,
      sub_add_sub_comm]

theorem accepted_step (hn : N.PosDef) (hd : D.PosSemidef)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b c x z δ : J → ℝ) (hz : (N+D) *ᵥ z = b+c)
    (check : accepts N D b c x δ η) :
    Q (N+D) (Interface.step N D b c x δ ω - z) ≤ rate Λ η ω * Q (N+D) (x-z) := by
  rw [Interface.step, sub_right_comm]
  exact energy_step hn hd upper hη hw hs check (correction hn b c x z δ hz)

/-- Any history-dependent perturbations are allowed if each passes the relative test. -/
theorem converge (hn : N.PosDef) (hd : D.PosSemidef) (hΛ : 1 ≤ Λ)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b c z : J → ℝ) (hz : (N+D) *ᵥ z = b+c)
    (x δ : ℕ → J → ℝ) (check : ∀ n, accepts N D b c (x n) (δ n) η)
    (run : ∀ n, x (n+1) = Interface.step N D b c (x n) (δ n) ω) :
    Tendsto (fun n => Q (N+D) (x n-z)) atTop (𝓝 0) := by
  obtain ⟨hr,hl⟩ := rate_range hΛ hη hw hs
  apply Error.exact_limit hr hl (fun n => nonneg (hn.add_posSemidef hd).posSemidef _)
  intro n
  rw [run]
  exact accepted_step hn hd upper hη hw hs b c _ z _ hz (check n)


open scoped Classical

def safe (N D : Matrix J J ℝ) (b c x δ : J → ℝ) (η : ℝ) : J → ℝ :=
  if accepts N D b c x δ η then δ else 0

theorem safe_accepts (hn : N.PosDef) (D : Matrix J J ℝ) (b c x δ : J → ℝ) (η : ℝ) :
    accepts N D b c x (safe N D b c x δ η) η := by
  unfold safe
  split
  · assumption
  · exact fallback hn D b c x η

def loop (N D : Matrix J J ℝ) (b c : J → ℝ) (η ω : ℝ)
    (learn : ℕ → (J → ℝ) → J → ℝ) (init : J → ℝ) : ℕ → J → ℝ
  | 0 => init
  | n+1 =>
    let x := loop N D b c η ω learn init n
    Interface.step N D b c x (safe N D b c x (learn n x) η) ω

theorem closed_loop (hn : N.PosDef) (hd : D.PosSemidef) (hΛ : 1 ≤ Λ)
    (upper : ∀ u, Q (N+D) u ≤ Λ * Q N u)
    (hη : 0 ≤ η) (hw : 0 < ω) (hs : ω*Λ < 2*(1-η))
    (b c : J → ℝ) (learn : ℕ → (J → ℝ) → J → ℝ) (init : J → ℝ) :
    ∃! z : J → ℝ, Interface.reaction N b z + Interface.reaction D c z = 0 ∧
      Tendsto (fun n => Q (N+D) (loop N D b c η ω learn init n - z)) atTop (𝓝 0) := by
  obtain ⟨z,hz,uniq⟩ := Interface.wellposed hn hd b c
  refine ⟨z, ⟨hz,?_⟩, fun y h => uniq y h.1⟩
  let x := loop N D b c η ω learn init
  apply converge hn hd hΛ upper hη hw hs b c z ((Interface.balance_iff _ _ _ _ _).mp hz)
    x (fun k => safe N D b c (x k) (learn k (x k)) η)
  · exact fun _ => safe_accepts hn _ _ _ _ _ _
  · intro n
    unfold x
    rw [loop]

/-- The threshold cannot be weakened for the entire class. Take a
proportional stiffness D = (Λ-1) N and a fixed linear force defect. -/
def adversary (N : Matrix J J ℝ) (Λ η : ℝ) (_ : ℕ) (x : J → ℝ) :=
  (η * (Λ/(1-η))) • (N *ᵥ x)

omit [DecidableEq J] in
theorem scale (A : Matrix J J ℝ) (s : ℝ) (x : J → ℝ) :
    Q A (s • x) = s^2 * Q A x := by
  rw [Q,Q,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

omit [Fintype J] [DecidableEq J] in
theorem proportional (N : Matrix J J ℝ) (Λ : ℝ) :
    N + (Λ-1) • N = Λ • N := by
  rw [sub_smul, one_smul, add_sub_cancel]

theorem adverse_step (hn : N.PosDef) (hη : η < 1) (Λ ω : ℝ) (n : ℕ) (x : J → ℝ) :
    Interface.step N ((Λ-1) • N) 0 0 x
      (safe N ((Λ-1) • N) 0 0 x (adversary N Λ η n x) η) ω =
      (1 - ω * (Λ/(1-η))) • x := by
  let k := Λ/(1-η)
  let D := (Λ-1) • N
  let δ := adversary N Λ η n x
  have inv (s : ℝ) : N⁻¹ *ᵥ (s • (N *ᵥ x)) = s • x := by
    rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (N.isUnit_iff_isUnit_det.mp hn.isUnit),
        one_mulVec]
  have eq : Λ + η*k = k := by
    unfold k
    have h := sub_pos.mpr hη
    field_simp
    ring
  have pv : proposal N D 0 0 x δ = k • x := by
    rw [proposal, Interface.reaction, Interface.reaction, sub_zero, sub_zero,
        ← add_mulVec, proportional, smul_mulVec]
    change N⁻¹ *ᵥ (Λ • (N *ᵥ x) + (η*k) • (N *ᵥ x)) = k • x
    rw [← add_smul, eq, inv]
  have ok : accepts N D 0 0 x δ η := by
    rw [accepts, pv]
    change Q N (N⁻¹ *ᵥ ((η*k) • (N *ᵥ x))) ≤ η^2 * Q N (k • x)
    rw [inv,scale,scale,mul_pow,mul_assoc]
  rw [safe, ite_eq_left ok]
  change x - ω • proposal N D 0 0 x δ = (1 - ω*k) • x
  rw [pv,sub_smul,one_smul,smul_smul]

theorem obstruction (hn : N.PosDef) (hΛ : 1 ≤ Λ) (hη : η < 1)
    (outside : 2*(1-η) ≤ ω*Λ) {x : J → ℝ} (hx : x ≠ 0) :
    ((Λ-1) • N).PosSemidef ∧
    (∀ u, Q (N + (Λ-1) • N) u ≤ Λ * Q N u) ∧
    ¬ Tendsto (fun n => Q (N + (Λ-1) • N)
      (loop N ((Λ-1) • N) 0 0 η ω (adversary N Λ η) x n)) atTop (𝓝 0) := by
  have hd := hn.posSemidef.smul (sub_nonneg.mpr hΛ)
  refine ⟨hd, fun u => ?_, ?_⟩
  · rw [proportional,Q,Q,smul_mulVec,dotProduct_smul,smul_eq_mul]
  let A := N + (Λ-1) • N
  let seq := loop N ((Λ-1) • N) 0 0 η ω (adversary N Λ η) x
  have pos : 0 < Q A x := by
    simpa only [Q,star_trivial] using (hn.add_posSemidef hd).dotProduct_mulVec_pos hx
  have k : 2 ≤ ω*(Λ/(1-η)) := by
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hη)]
    exact outside
  have hq : 1 ≤ (1 - ω*(Λ/(1-η)))^2 := by nlinarith
  have low (n : ℕ) : Q A x ≤ Q A (seq n) := by
    induction n with
    | zero => simp [seq,loop]
    | succ n ih =>
      have h : seq (n+1) = (1 - ω*(Λ/(1-η))) • seq n := by
        unfold seq
        rw [loop]
        exact adverse_step hn hη Λ ω n _
      rw [h,scale]
      exact ih.trans (le_mul_of_one_le_left (pos.le.trans ih) hq)
  intro ht
  exact pos.not_ge (ge_of_tendsto' ht low)

end DDM.MatrixEnergy
