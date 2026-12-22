import Lean
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Uniform Dirichlet grid, one parallel restricted Schwarz update.
   See TwoPass.md for the stencil, row convention and source comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace OptimalCut

variable {L a b m n : ℕ}

def Grid (L a b : ℕ) : Prop := 0 < b ∧ b < a ∧ a < L
def Legal (a b m : ℕ) : Prop := b ≤ m ∧ m < a

abbrev Site (L : ℕ) := ↥(Finset.Ioo 0 L)
abbrev Field (L : ℕ) := Site L → ℝ

def point (j : ℕ) (h : 0 < j ∧ j < L) : Site L := ⟨j, Finset.mem_Ioo.mpr h⟩

def leftEnd (h : Grid L a b) := point a ⟨h.1.trans h.2.1, h.2.2⟩
def rightEnd (h : Grid L a b) := point b ⟨h.1, h.2.1.trans h.2.2⟩

def factor (L a b : ℕ) : ℝ := (b:ℝ) * (L - (a:ℝ)) / (a * (L - (b:ℝ)))
def left (b m : ℕ) : ℝ := (m:ℝ) / b
def right (L a m : ℕ) : ℝ := ((L:ℝ) - 1 - m) / (L - (a:ℝ))
def gain (L a b m : ℕ) : ℝ := factor L a b * max (left b m) (right L a m)
def crossing (L a b : ℕ) : ℝ := (b:ℝ) * (L - (1:ℝ)) / (L - (a:ℝ) + b)

theorem positive (h : Grid L a b) :
    (0:ℝ) < b ∧ (b:ℝ) < a ∧ (a:ℝ) < L :=
  ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

theorem factor_pos (h : Grid L a b) : 0 < factor L a b := by
  obtain ⟨hb,hba,ha⟩ := positive h
  exact div_pos (mul_pos hb (sub_pos.mpr ha))
    (mul_pos (hb.trans hba) (sub_pos.mpr (hba.trans ha)))

theorem admissible (h : Grid L a b) :
    (b:ℝ) ≤ crossing L a b ∧ crossing L a b ≤ (a:ℝ) - 1 := by
  obtain ⟨hb,_,ha⟩ := positive h
  have hs : (b:ℝ) + 1 ≤ a := by exact_mod_cast h.2.1
  have hd := add_pos (sub_pos.mpr ha) hb
  unfold crossing
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hs)]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hs)]

theorem neighbors (h : Grid L a b) :
    Legal a b ⌊crossing L a b⌋₊ ∧ Legal a b ⌈crossing L a b⌉₊ := by
  obtain ⟨hl,hu⟩ := admissible h
  have hl' := Nat.le_floor hl
  have hu' : ⌈crossing L a b⌉₊ ≤ a-1 := by
    apply Nat.ceil_le.mpr
    have ha : 1 ≤ a := h.1.trans h.2.1
    rw [Nat.cast_sub ha, Nat.cast_one]
    exact hu
  have hfc := Nat.floor_le_ceil (crossing L a b)
  have ha := h.1.trans h.2.1
  unfold Legal
  omega

theorem right_dominates (h : Grid L a b) (hm : (m:ℝ) ≤ crossing L a b) :
    left b m ≤ right L a m := by
  obtain ⟨hb,_,ha⟩ := positive h
  apply (div_le_div_iff₀ hb (sub_pos.mpr ha)).2
  linarith only [(le_div_iff₀ (add_pos (sub_pos.mpr ha) hb)).mp hm]

theorem left_dominates (h : Grid L a b) (hm : crossing L a b ≤ (m:ℝ)) :
    right L a m ≤ left b m := by
  obtain ⟨hb,_,ha⟩ := positive h
  apply (div_le_div_iff₀ (sub_pos.mpr ha) hb).2
  linarith only [(div_le_iff₀ (add_pos (sub_pos.mpr ha) hb)).mp hm]

theorem before (h : Grid L a b) (hm : m < n) (hn : (n:ℝ) ≤ crossing L a b) :
    gain L a b n < gain L a b m := by
  have hmn : (m:ℝ) < n := by exact_mod_cast hm
  unfold gain
  rw [max_eq_right (right_dominates h hn), max_eq_right (right_dominates h (hmn.le.trans hn))]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (sub_lt_sub_left hmn _) (sub_pos.mpr (positive h).2.2)) (factor_pos h)

theorem after (h : Grid L a b) (hm : m < n) (hx : crossing L a b ≤ (m:ℝ)) :
    gain L a b m < gain L a b n := by
  have hmn : (m:ℝ) < n := by exact_mod_cast hm
  unfold gain
  rw [max_eq_left (left_dominates h hx), max_eq_left (left_dominates h (hx.trans hmn.le))]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hmn (positive h).1) (factor_pos h)

def step (h : Grid L a b) (m : ℕ) : Field L →L[ℝ] Field L :=
  ContinuousLinearMap.pi fun j : Site L =>
    if j.val ≤ m then
      ((j.val:ℝ) / a) • ContinuousLinearMap.proj (leftEnd h)
    else
      (((L:ℝ) - j.val) / (L - (b:ℝ))) • ContinuousLinearMap.proj (rightEnd h)

def pair (h : Grid L a b) (m : ℕ) := (step h m).comp (step h m)

theorem step_left (h : Grid L a b) (e : Field L) (j : Site L) (hj : j.val ≤ m) :
    step h m e j = (j.val:ℝ) / a * e (leftEnd h) := by
  rw [step, ContinuousLinearMap.pi_apply, ite_eq_left hj]
  rfl

theorem step_right (h : Grid L a b) (e : Field L) (j : Site L) (hj : m < j.val) :
    step h m e j = ((L:ℝ) - j.val) / (L - (b:ℝ)) * e (rightEnd h) := by
  rw [step, ContinuousLinearMap.pi_apply, ite_eq_right (not_le.mpr hj)]
  rfl

theorem pair_left (h : Grid L a b) (hm : Legal a b m) (e : Field L)
    (j : Site L) (hj : j.val ≤ m) :
    pair h m e j = factor L a b * left b j.val * e (rightEnd h) := by
  rw [pair, ContinuousLinearMap.comp_apply, step_left h _ j hj,
      step_right h e (leftEnd h) hm.2]
  change _ * (((L:ℝ) - a) / (L - (b:ℝ)) * _) = _
  obtain ⟨hb,hba,ha⟩ := positive h
  have hp := hb.trans hba
  have hd := sub_pos.mpr (hba.trans ha)
  unfold factor left
  field_simp

theorem pair_right (h : Grid L a b) (hm : Legal a b m) (e : Field L)
    (j : Site L) (hj : m < j.val) :
    pair h m e j = factor L a b * (((L:ℝ) - j.val) / (L - (a:ℝ))) * e (leftEnd h) := by
  rw [pair, ContinuousLinearMap.comp_apply, step_right h _ j hj,
      step_left h e (rightEnd h) hm.1]
  change _ * ((b:ℝ) / a * _) = _
  obtain ⟨hb,hba,ha⟩ := positive h
  have hp := hb.trans hba
  have hd := sub_pos.mpr (hba.trans ha)
  have hda := sub_pos.mpr ha
  unfold factor
  field_simp

theorem gain_upper (h : Grid L a b) (hm : Legal a b m) :
    ‖pair h m‖ ≤ gain L a b m := by
  obtain ⟨hb,_,ha⟩ := positive h
  have hq := (factor_pos h).le
  have hg : 0 ≤ gain L a b m :=
    mul_nonneg hq (le_max_of_le_left (div_nonneg (Nat.cast_nonneg m) hb.le))
  apply ContinuousLinearMap.opNorm_le_bound _ hg
  intro e
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hg (norm_nonneg e))).mpr
  intro j
  have aux (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ max (left b m) (right L a m))
      (i : Site L) : ‖factor L a b * r * e i‖ ≤ gain L a b m * ‖e‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq hr)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu hq) (norm_le_pi_norm e i)
      (norm_nonneg _) hg
  rcases le_or_gt j.val m with hj|hj
  · rw [pair_left h hm e j hj]
    apply aux _ (div_nonneg (Nat.cast_nonneg _) hb.le)
    exact le_max_of_le_left (div_le_div_of_nonneg_right (by exact_mod_cast hj) hb.le)
  · rw [pair_right h hm e j hj]
    have hjL : (j.val:ℝ) < L := by exact_mod_cast (Finset.mem_Ioo.mp j.property).2
    have hjm : (m:ℝ) + 1 ≤ j.val := by exact_mod_cast hj
    apply aux _ (div_nonneg (sub_nonneg.mpr hjL.le) (sub_pos.mpr ha).le)
    apply le_max_of_le_right
    unfold right
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr ha).le

theorem gain_lower (h : Grid L a b) (hm : Legal a b m) :
    gain L a b m ≤ ‖pair h m‖ := by
  let u : Field L := fun _ => 1
  have hu : ‖u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    exact le_of_eq (norm_one (α := ℝ))
  have bound (j : Site L) : pair h m u j ≤ ‖pair h m‖ := by
    have h1 := norm_le_pi_norm (pair h m u) j
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (((pair h m).le_opNorm u).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu)))
  unfold gain
  rw [mul_max_of_nonneg _ _ (factor_pos h).le]
  apply max_le
  · let i : Site L := point m ⟨lt_of_lt_of_le h.1 hm.1,hm.2.trans h.2.2⟩
    have p := bound i
    rw [pair_left h hm u i le_rfl] at p
    change factor L a b * left b m * 1 ≤ _ at p
    rwa [mul_one] at p
  · let i : Site L := point (m+1) ⟨Nat.succ_pos _,lt_of_le_of_lt hm.2 h.2.2⟩
    have p := bound i
    rw [pair_right h hm u i (Nat.lt_succ_self m)] at p
    change factor L a b * (((L:ℝ) - ((m+1:ℕ):ℝ)) / (L - (a:ℝ))) * 1 ≤ _ at p
    rw [Nat.cast_add, Nat.cast_one, mul_one, add_comm (m:ℝ) 1, ← sub_sub] at p
    exact p

theorem exact_gain (h : Grid L a b) (hm : Legal a b m) :
    ‖pair h m‖ = gain L a b m :=
  le_antisymm (gain_upper h hm) (gain_lower h hm)

def best (L a b : ℕ) : ℝ :=
  min (gain L a b ⌊crossing L a b⌋₊) (gain L a b ⌈crossing L a b⌉₊)

theorem strict_outside (h : Grid L a b)
    (hf : m ≠ ⌊crossing L a b⌋₊) (hc : m ≠ ⌈crossing L a b⌉₊) :
    best L a b < gain L a b m := by
  rcases le_total (m:ℝ) (crossing L a b) with hl|hr
  · have hx := (Nat.cast_nonneg b (α := ℝ)).trans (admissible h).1
    exact lt_of_le_of_lt (min_le_left _ _)
      (before h (lt_of_le_of_ne (Nat.le_floor hl) hf) (Nat.floor_le hx))
  · exact lt_of_le_of_lt (min_le_right _ _)
      (after h (lt_of_le_of_ne (Nat.ceil_le.mpr hr) (Ne.symm hc)) (Nat.le_ceil _))

theorem optimal (h : Grid L a b) :
    IsLeast {r : ℝ | ∃ m, Legal a b m ∧ ‖pair h m‖ = r} (best L a b) := by
  obtain ⟨hf,hc⟩ := neighbors h
  refine ⟨?_, ?_⟩
  · unfold best
    rcases le_total (gain L a b ⌊crossing L a b⌋₊) (gain L a b ⌈crossing L a b⌉₊) with hl|hr
    · exact ⟨_,hf,(exact_gain h hf).trans (min_eq_left hl).symm⟩
    · exact ⟨_,hc,(exact_gain h hc).trans (min_eq_right hr).symm⟩
  · rintro _ ⟨m,hm,rfl⟩
    rw [exact_gain h hm]
    by_cases h1 : m = ⌊crossing L a b⌋₊
    · rw [h1]
      exact min_le_left _ _
    by_cases h2 : m = ⌈crossing L a b⌉₊
    · rw [h2]
      exact min_le_right _ _
    exact (strict_outside h h1 h2).le

theorem minimizers (h : Grid L a b) (hm : Legal a b m) :
    ‖pair h m‖ = best L a b ↔
    (m = ⌊crossing L a b⌋₊ ∧ gain L a b m ≤ gain L a b ⌈crossing L a b⌉₊) ∨
    (m = ⌈crossing L a b⌉₊ ∧ gain L a b m ≤ gain L a b ⌊crossing L a b⌋₊) := by
  rw [exact_gain h hm]
  constructor
  · intro he
    by_cases hf : m = ⌊crossing L a b⌋₊
    · exact Or.inl ⟨hf, he.le.trans (min_le_right _ _)⟩
    by_cases hc : m = ⌈crossing L a b⌉₊
    · exact Or.inr ⟨hc, he.le.trans (min_le_left _ _)⟩
    exact absurd he.le (not_le.mpr (strict_outside h hf hc))
  · rintro (⟨rfl,hc⟩|⟨rfl,hf⟩)
    · exact (min_eq_left hc).symm
    · exact (min_eq_right hf).symm

/- An exact local residual correction uses zero correction at both ends.
   The right patch is indexed from the right physical boundary. -/
def Solves (n : ℕ) (u z : ℕ → ℝ) : Prop :=
  z 0 = 0 ∧ z n = 0 ∧ ∀ k, k+2 ≤ n →
    2*z (k+1) - z k - z (k+2) = 2*u (k+1) - u k - u (k+2)

theorem local_formula {u z : ℕ → ℝ} (hn : 0 < n) (hu : u 0 = 0)
    (hz : Solves n u z) (j : ℕ) (hj : j ≤ n) :
    u j - z j = (j:ℝ) / n * u n := by
  have slope (i : ℕ) (hi : i ≤ n) : u i - z i = (i:ℝ) * (u 1 - z 1) := by
    induction i using Nat.twoStepInduction with
    | zero => simp [hu,hz.1]
    | one => simp
    | more i p r =>
      have e := hz.2.2 i hi
      specialize p (by omega)
      specialize r (by omega)
      push_cast at r ⊢
      linarith only [p,r,e]
  have he := slope n le_rfl
  rw [hz.2.1, sub_zero] at he
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [slope j hj, he]
  field_simp

theorem exists_solve (u : ℕ → ℝ) (hn : 0 < n) (hu : u 0 = 0) :
    ∃ z, Solves n u z := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  refine ⟨fun i => u i - (i:ℝ) / n * u n, ?_, ?_, ?_⟩
  · simp [hu]
  · simp [hn']
  · intro k _
    push_cast
    ring

def extend (e : Field L) (j : ℕ) : ℝ :=
  if h : 0 < j ∧ j < L then e (point j h) else 0

theorem extend_at (e : Field L) (j : Site L) : extend e j.val = e j := by
  simp [extend, Finset.mem_Ioo.mp j.property, point]

theorem assemble (h : Grid L a b) (hm : Legal a b m) (e : Field L)
    {z w : ℕ → ℝ} (hz : Solves a (extend e) z)
    (hw : Solves (L-b) (fun j => extend e (L-j)) w) (j : Site L) :
    e j - (if j.val ≤ m then z j.val else w (L-j.val)) = step h m e j := by
  have hj := Finset.mem_Ioo.mp j.property
  have hb := h.2.1.trans h.2.2
  rcases le_or_gt j.val m with hl|hr
  · rw [ite_eq_left hl, step_left h e j hl]
    have eq := local_formula (h.1.trans h.2.1) (by simp [extend]) hz j.val
      (hl.trans hm.2.le)
    rw [extend_at e j] at eq
    exact eq.trans (congrArg _ (extend_at e (leftEnd h)))
  · rw [ite_eq_right (not_le.mpr hr), step_right h e j hr]
    have eq := local_formula (Nat.sub_pos_of_lt hb) (by simp [extend]) hw (L-j.val)
      (Nat.sub_le_sub_left (hm.1.trans hr.le) L)
    rw [Nat.sub_sub_self hj.2.le, Nat.sub_sub_self hb.le, extend_at e j,
        Nat.cast_sub hj.2.le, Nat.cast_sub hb.le] at eq
    exact eq.trans (congrArg _ (extend_at e (rightEnd h)))

theorem cubic (h : Grid L a b) (hm : Legal a b m) (e : Field L) :
    step h m (pair h m e) = factor L a b • step h m e := by
  obtain ⟨hb,_,ha⟩ := positive h
  have ha' := sub_pos.mpr ha
  have left_trace : pair h m e (leftEnd h) = factor L a b * e (leftEnd h) := by
    rw [pair_right h hm e _ hm.2]
    change factor L a b * (((L:ℝ)-a)/(L-a)) * _ = _
    rw [div_self ha'.ne', mul_one]
  have right_trace : pair h m e (rightEnd h) = factor L a b * e (rightEnd h) := by
    rw [pair_left h hm e _ hm.1]
    change factor L a b * ((b:ℝ)/b) * _ = _
    rw [div_self hb.ne', mul_one]
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt j.val m with hj|hj
  · rw [step_left h _ j hj, step_left h _ j hj, left_trace, mul_left_comm]
  · rw [step_right h _ j hj, step_right h _ j hj, right_trace, mul_left_comm]

end OptimalCut


-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `OptimalCut)
  unless names.contains `OptimalCut.optimal && names.contains `OptimalCut.minimizers do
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
    IO.println ("CUT " ++ record.compress)

#print axioms OptimalCut.optimal
#print axioms OptimalCut.minimizers

#print axioms OptimalCut.assemble
#print axioms OptimalCut.exact_gain
#print axioms OptimalCut.cubic
#print axioms OptimalCut.exists_solve
