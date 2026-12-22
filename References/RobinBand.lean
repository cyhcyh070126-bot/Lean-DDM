import Lean
import DDM.Modes
import Mathlib.Analysis.SpecialFunctions.Exp

/- The finite-band, zero-overlap branch of the equal-parameter symbol in
Gander (2006), (4.12), (4.15) and (4.18). See RobinBand.md. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace RobinBand
open DDM.Modes DDM.Robust

def decay (η k : ℝ) := Real.sqrt (η + k^2)
def ret (η L p k : ℝ) := (reflect p (decay η k))^2 * Real.exp (-2*L*decay η k)
def best (a b : ℝ) := Real.sqrt (a*b)

variable {a b p s η l u k : ℝ}

theorem positive (hη : 0 < η) (k : ℝ) : 0 < decay η k := by
  unfold decay
  positivity

theorem ordered (η : ℝ) (hl : 0 ≤ l) (hu : l ≤ u) : decay η l ≤ decay η u := by
  exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hl hu 2) _)

theorem worst_endpoint (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    |reflect p a| = robin a b p ∨ |reflect p b| = robin a b p := by
  have H := (robin_iff ha hab hp (robin a b p)).mpr le_rfl
  rcases le_total (-reflect p b) (reflect p a) with h | h
  · left
    exact le_antisymm (H a le_rfl hab) (by rw [robin, max_eq_left h]; exact le_abs_self _)
  · right
    exact le_antisymm (H b hab le_rfl) (by rw [robin, max_eq_right h]; exact neg_le_abs _)

theorem nonneg (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) : 0 ≤ robin a b p :=
  (abs_nonneg _).trans ((robin_iff ha hab hp _).mpr le_rfl a le_rfl hab)

theorem return_max (hη : 0 < η) (hl : 0 ≤ l) (hu : l ≤ u) (hp : 0 < p) :
    IsGreatest (ret η 0 p '' Set.Icc l u) ((robin (decay η l) (decay η u) p)^2) := by
  have ha := positive hη l
  have hab := ordered η hl hu
  have he (x : ℝ) : ret η 0 p x = |reflect p (decay η x)|^2 := by
    simp [ret, sq_abs]
  constructor
  · rcases worst_endpoint ha hab hp with e | e
    · exact ⟨l, ⟨le_rfl, hu⟩, by rw [he, e]⟩
    · exact ⟨u, ⟨hu, le_rfl⟩, by rw [he, e]⟩
  · rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
    rw [he]
    exact pow_le_pow_left₀ (abs_nonneg _) ((robin_iff ha hab hp _).mpr le_rfl _
      (ordered η hl hx) (ordered η (hl.trans hx) hy)) 2

theorem strictly_increasing (ha : 0 < a) (hp : 0 < p) (hs : p < s) :
    reflect p a < reflect s a := by
  unfold reflect
  rw [div_lt_div_iff₀ (by positivity : 0 < p+a) (by linarith : 0 < s+a)]
  linarith [mul_lt_mul_of_pos_right hs ha]

theorem balance (ha : 0 < a) (hb : 0 < b) :
    reflect (best a b) a = -reflect (best a b) b := by
  unfold best reflect
  rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  linarith [Real.sq_sqrt (mul_pos ha hb).le]

theorem minimizer_unique (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    (robin a b p)^2 ≤ (robin a b (best a b))^2 ↔ p = best a b := by
  have hb := ha.trans_le hab
  have ht : 0 < best a b := Real.sqrt_pos.mpr (mul_pos ha hb)
  have he := balance ha hb
  rw [sq_le_sq₀ (nonneg ha hab hp) (nonneg ha hab ht)]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [robin, robin, he, max_self, max_le_iff] at h
  rcases lt_trichotomy p (best a b) with hl | hl | hl
  · exact False.elim ((not_le_of_gt (neg_lt_neg (strictly_increasing hb hp hl))) h.2)
  · exact hl
  · exact False.elim ((not_le_of_gt (strictly_increasing ha ht hl)) (h.1.trans_eq he.symm))

theorem optimal_factor (ha : 0 < a) (hab : a ≤ b) :
    robin a b (best a b) = (Real.sqrt b - Real.sqrt a)/(Real.sqrt b + Real.sqrt a) := by
  have hb := ha.trans_le hab
  have he := balance ha hb
  rw [robin, ← he, max_self, reflect, best, Real.sqrt_mul ha.le]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * Real.sqrt b * Real.sq_sqrt ha.le

theorem fourth_power (hη : 0 < η) (l u : ℝ) :
    (best (decay η l) (decay η u))^4 = (η + l^2)*(η + u^2) := by
  rw [best, show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (mul_pos (positive hη l) (positive hη u)).le,
    mul_pow, decay, decay, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem uniform_overlap (hη : 0 < η) {L : ℝ} (hL : 0 < L) (hp : 0 < p)
    (hl : 0 ≤ l) : Real.exp (-2*L*decay η l) < 1 ∧
      ∀ k, l ≤ k → ret η L p k ≤ Real.exp (-2*L*decay η l) := by
  constructor
  · rw [Real.exp_lt_one_iff]
    have := positive hη l
    have := mul_pos hL this
    linarith
  · intro k hk
    have t := positive hη k
    have hbound : |reflect p (decay η k)| ≤ 1 := by
      rw [reflect, abs_div, abs_of_pos (add_pos hp t), div_le_one (add_pos hp t), abs_le]
      constructor <;> linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [sq_abs, one_pow] at hsq
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hsq).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (ordered η hl hk) (by linarith)))

theorem interval_test (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) (c : ℝ) :
    robin a b p ≤ c ↔ (1-c)*b ≤ (1+c)*p ∧ (1-c)*p ≤ (1+c)*a := by
  have hb := ha.trans_le hab
  rw [robin, max_le_iff, reflect, reflect, ← neg_div, div_le_iff₀ (add_pos hp ha),
    div_le_iff₀ (add_pos hp hb)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem band_possible (ha : 0 < a) (hab : a ≤ b) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    (∃ p : ℝ, 0 < p ∧ robin a b p ≤ c) ↔ (1-c)^2 * b ≤ (1+c)^2 * a := by
  have hm : 0 < 1-c := by linarith
  have hp : 0 < 1+c := by linarith
  constructor
  · rintro ⟨p, h, he⟩
    obtain ⟨hl, hu⟩ := (interval_test ha hab h c).mp he
    linarith [mul_le_mul_of_nonneg_left hl hm.le, mul_le_mul_of_nonneg_left hu hp.le]
  · intro h
    refine ⟨(1+c)*a/(1-c), by positivity, (interval_test ha hab (by positivity) c).mpr ?_⟩
    rw [← mul_div_assoc, le_div_iff₀ hm, mul_div_cancel₀ _ hm.ne']
    exact ⟨by linarith, le_rfl⟩

theorem no_uniform_band (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ b, a < b ∧ ∀ p : ℝ, 0 < p → c < robin a b p := by
  have hm : 0 < 1-c := by linarith
  let b := a + (1+c)^2*a/(1-c)^2
  have hab : a < b := by unfold b; exact lt_add_of_pos_right _ (by positivity)
  refine ⟨b, hab, fun p hp => lt_of_not_ge fun h => ?_⟩
  have he := (band_possible ha hab.le hc hc').mp ⟨p, hp, h⟩
  unfold b at he
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (1-c)^2 ≠ 0)] at he
  linarith [mul_pos (pow_pos hm 2) ha]

/-- Independent perturbations of the two scalar local maps. -/
def cycle (q : ℝ) (f g : ℝ → ℝ) := (mix q 1 0 g) ∘ (mix q 1 0 f)

def controls (η l u p ε d : ℝ) : Prop :=
  ∀ k ∈ Set.Icc l u, ∀ f g : ℝ → ℝ, Slope ε f → Slope ε g →
    Slope d (cycle (reflect p (decay η k)) f g)

theorem one_mode {ε d : ℝ} (q : ℝ) (he : 0 ≤ ε) :
    (∀ f g : ℝ → ℝ, Slope ε f → Slope ε g → Slope d (cycle q f g)) ↔
      (|q| + ε)^2 ≤ d := by
  constructor
  · intro h
    have H (a : ℝ) (ha : |a| = ε) : (q-a)^2 ≤ d := by
      have hs : Slope ε (fun x => a*x) := ha ▸ linear_slope a
      have hv := h _ _ hs hs 1 0
      simp only [cycle, Function.comp_apply, mix, mul_one, mul_zero, one_mul, add_zero,
        sub_zero, abs_one] at hv
      linarith [(abs_le.mp hv).2]
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq, ← sub_neg_eq_add]
      exact H (-ε) (by rw [abs_neg, abs_of_nonneg he])
    · rw [abs_of_nonpos hq, show -q + ε = -(q-ε) by ring, neg_sq]
      exact H ε (abs_of_nonneg he)
  · intro hb f g hf hg x y
    have H : ∀ z : ℝ → ℝ, Slope ε z → Slope (|q| + ε) (mix q 1 0 z) := by
      intro z hz
      simpa [radius] using upper q 1 0 hz
    refine le_trans (H g hg (mix q 1 0 f x) (mix q 1 0 f y)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (H f hf x y) (by positivity : 0 ≤ |q| + ε)) ?_
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem robust_band (hη : 0 < η) (hl : 0 ≤ l) (hu : l ≤ u) (hp : 0 < p)
    {ε d : ℝ} (he : 0 ≤ ε) :
    controls η l u p ε d ↔ (robin (decay η l) (decay η u) p + ε)^2 ≤ d := by
  have ha := positive hη l
  have hab := ordered η hl hu
  constructor
  · intro h
    rcases worst_endpoint ha hab hp with e | e
    · rw [← e]
      exact (one_mode _ he).mp (h l ⟨le_rfl,hu⟩)
    · rw [← e]
      exact (one_mode _ he).mp (h u ⟨hu,le_rfl⟩)
  · intro h x hx
    apply (one_mode _ he).mpr
    have ha' := (robin_iff ha hab hp _).mpr le_rfl _ (ordered η hl hx.1)
      (ordered η (hl.trans hx.1) hx.2)
    exact le_trans (pow_le_pow_left₀ (by positivity) (add_le_add_left ha' ε) 2) h

theorem robust_possible (hη : 0 < η) (hl : 0 ≤ l) (hu : l ≤ u)
    {ε : ℝ} (he : 0 ≤ ε) :
    (∃ p d : ℝ, 0 < p ∧ d < 1 ∧ controls η l u p ε d) ↔
    robin (decay η l) (decay η u) (best (decay η l) (decay η u)) + ε < 1 := by
  have ha := positive hη l
  have hab := ordered η hl hu
  have hs : 0 < best (decay η l) (decay η u) :=
    Real.sqrt_pos.mpr (mul_pos ha (positive hη u))
  constructor
  · rintro ⟨p,d,hp,hd,h⟩
    have h1 := (robust_band hη hl hu hp he).mp h
    have h2 : robin (decay η l) (decay η u) p + ε < 1 := by
      by_contra! hn
      nlinarith
    exact lt_of_le_of_lt (add_le_add_left (robin_optimum ha hab hp) ε) h2
  · intro h
    refine ⟨_, _, hs, ?_, (robust_band hη hl hu hs he).mpr le_rfl⟩
    have := nonneg ha hab hs
    nlinarith
end RobinBand

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `RobinBand)
  unless names.contains `RobinBand.robust_possible && names.contains `RobinBand.minimizer_unique do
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
    IO.println ("ROBIN " ++ record.compress)

#print axioms RobinBand.robust_possible
#print axioms RobinBand.minimizer_unique
