import Elasticity

/- Choice of receiving stiffness for a pair of condensed positive definite subdomains. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Receiver
open Matrix Filter Topology DDM DDM.MatrixEnergy DDM.SharpDN

variable {J : Type*} [Fintype J] {N D : Matrix J J ℝ} {l u : ℝ}
  {z f g : J → ℝ}

theorem work_sum (N D : Matrix J J ℝ) (v : J → ℝ) :
    Q (N+D) v = Q N v + Q D v := by
  rw [Q,add_mulVec,dotProduct_add]
  rfl

theorem positive_ratio (hn : N.PosDef) (hd : D.PosDef)
    (h : Ends N (N+D) (1+l) (1+u)) : 0 < l ∧ l ≤ u := by
  obtain ⟨v,hv,e⟩ := h.2.2.2.1
  rw [work_sum] at e
  have hn' := SharpDN.positive hn hv
  refine ⟨?_,by linarith only [h.2.1]⟩
  exact (mul_pos_iff_of_pos_right hn').mp (by linarith only [e,SharpDN.positive hd hv])

theorem switch (hn : N.PosDef) (hd : D.PosDef)
    (h : Ends N (N+D) (1+l) (1+u)) :
    Ends D (D+N) (1+1/u) (1+1/l) := by
  obtain ⟨hl,hlu⟩ := positive_ratio hn hd h
  have hu := hl.trans_le hlu
  refine ⟨by positivity,add_le_add le_rfl (one_div_le_one_div_of_le hl hlu),?_,?_,?_⟩
  · intro x
    obtain ⟨a,b⟩ := h.2.2.1 x
    rw [work_sum] at a b ⊢
    rw [add_mul,one_mul,add_mul,one_mul,one_div_mul_eq_div,one_div_mul_eq_div]
    exact ⟨add_le_add le_rfl ((div_le_iff₀ hu).mpr (by linarith only [b])),
      add_le_add le_rfl ((le_div_iff₀ hl).mpr (by linarith only [a]))⟩
  · obtain ⟨v,hv,e⟩ := h.2.2.2.2
    refine ⟨v,hv,?_⟩
    rw [work_sum] at e ⊢
    rw [add_mul,one_mul,one_div_mul_eq_div]
    exact congrArg (Q D v + ·) ((eq_div_iff hu.ne').mpr (by linarith only [e]))
  · obtain ⟨v,hv,e⟩ := h.2.2.2.1
    refine ⟨v,hv,?_⟩
    rw [work_sum] at e ⊢
    rw [add_mul,one_mul,one_div_mul_eq_div]
    exact congrArg (Q D v + ·) ((eq_div_iff hl.ne').mpr (by linarith only [e]))

theorem both [Nonempty J] (hn : N.PosDef) (hd : D.PosDef) :
    ∃ l u, 0 < l ∧ l ≤ u ∧ Ends N (N+D) (1+l) (1+u) ∧ Ends D (D+N) (1+1/u) (1+1/l) := by
  obtain ⟨a,b,_,hab⟩ := extrema hn hd.posSemidef
  have h : Ends N (N+D) (1+(a-1)) (1+(b-1)) := by
    rw [add_sub_cancel,add_sub_cancel]; exact hab
  have hr := positive_ratio hn hd h
  exact ⟨a-1,b-1,hr.1,hr.2,h,switch hn hd h⟩

variable [DecidableEq J]

def best (N D : Matrix J J ℝ) (f g z : J → ℝ) (w q : ℝ) :=
  Uniform N D f g z w q ∧ ∀ t R, 0 ≤ R → Uniform N D f g z t R → q ≤ R

theorem choices (hn : N.PosDef) (hd : D.PosDef)
    (h : Ends N (N+D) (1+l) (1+u)) (hz : (N+D) *ᵥ z = f+g) :
    best N D f g z (2/(2+l+u)) ((u-l)/(2+l+u)) ∧
    best D N g f z (2*l*u/(2*l*u+l+u)) ((u-l)/(2*l*u+l+u)) := by
  obtain ⟨hl,hlu⟩ := positive_ratio hn hd h
  have hu := hl.trans_le hlu
  have hr : (D+N) *ᵥ z = g+f := by rw [add_comm D,hz,add_comm]
  constructor
  · have k := optimal hn hd.posSemidef h hz
    rw [show 1+l+(1+u)=2+l+u by ring,show 1+u-(1+l)=u-l by ring] at k
    exact k
  · have k := optimal hd hn.posSemidef (switch hn hd h) hr
    have ep : 0 < 2*l*u+l+u := by positivity
    have es : 0 < 1+1/u+(1+1/l) := by positivity
    have a : 2/(1+1/u+(1+1/l))=2*l*u/(2*l*u+l+u) := by
      rw [div_eq_div_iff es.ne' ep.ne']; field_simp; ring
    have b : (1+1/l-(1+1/u))/(1+1/u+(1+1/l))=(u-l)/(2*l*u+l+u) := by
      rw [div_eq_div_iff es.ne' ep.ne']; field_simp; ring
    rw [a,b] at k
    exact k

theorem improvement (hl : 0 < l) (hlu : l ≤ u) :
    (u-l)/(2*l*u+l+u) < (u-l)/(2+l+u) ↔ l < u ∧ 1 < l*u := by
  have hu := hl.trans_le hlu
  rcases hlu.eq_or_lt with e|e
  · rw [e]; simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_lt_mul_iff_right₀ (sub_pos.mpr e)]
  constructor
  · intro h; exact ⟨e,by linarith⟩
  · rintro ⟨_,h⟩; linarith

def from_all (N D : Matrix J J ℝ) (f g z : J → ℝ) (w : ℝ) :=
  ∀ x, Tendsto (fun n : ℕ => (update N D f g w)^[n] x) atTop (𝓝 z)

theorem half_iff [Nonempty J] (hn : N.PosDef) (hd : D.PosDef)
    (h : Ends N (N+D) (1+l) (1+u)) (hz : (N+D) *ᵥ z = f+g) :
    from_all N D f g z (1/2) ↔ u < 3 := by
  have hu := h.1.trans_le h.2.1
  have a : from_all N D f g z (1/2) ↔ 0 < (1/2:ℝ) ∧ 1/2 < 2/(1+u) := by
    rw [← convergence_iff hn hd.posSemidef h hz]
    exact forall_congr' fun x => energy_topology hn _ z
  rw [a,lt_div_iff₀ hu]
  constructor
  · intro p; linarith only [p.2]
  · intro p; exact ⟨by norm_num,by linarith⟩

theorem reverse_half [Nonempty J] (hn : N.PosDef) (hd : D.PosDef)
    (h : Ends N (N+D) (1+l) (1+u)) (hz : (N+D) *ᵥ z = f+g) :
    from_all D N g f z (1/2) ↔ 1/3 < l := by
  have hr : (D+N) *ᵥ z = g+f := by rw [add_comm D,hz,add_comm]
  rw [half_iff hd hn (switch hn hd h) hr,div_lt_iff₀ (positive_ratio hn hd h).1]
  constructor <;> intro a <;> linarith

end Receiver

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `Receiver)
  unless names.contains `Receiver.switch && names.contains `Receiver.choices do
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
    IO.println ("MECHRECEIVER " ++ record.compress)

#print axioms Receiver.work_sum
#print axioms Receiver.positive_ratio
#print axioms Receiver.switch
#print axioms Receiver.both
#print axioms Receiver.choices
#print axioms Receiver.improvement
#print axioms Receiver.half_iff
#print axioms Receiver.reverse_half
