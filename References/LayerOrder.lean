import Receiver
import StripTest

/- Two mirrored strips with the same pair of materials in opposite order. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace LayerOrder
open Matrix Filter Topology DDM DDM.MatrixEnergy DDM.SharpDN Strip StripModes Receiver

def shape (a h : ℝ) := 1 + 2 * (a/h)^2

def excess (t k : ℝ) := (t^2-1)*(k^2-1)/(t^2*(1+k)-1)

def soft (a h g k : ℝ) := sliceMatrix a a h (k*g) g
def hard (a h g k : ℝ) := sliceMatrix a a h g (k*g)

variable {a h g k t : ℝ}

theorem shape_pos (ha : 0 < a) (hh : 0 < h) : 1 < shape a h := by
  unfold shape
  exact lt_add_of_pos_right _ (by positivity)

theorem excess_nonneg (ht : 1 < t) (hk : 1 ≤ k) : 0 ≤ excess t k := by
  have h1 : 0 < t^2-1 := by nlinarith
  have h2 : 0 ≤ k^2-1 := by nlinarith
  have h3 : 0 < t^2*(1+k)-1 := by nlinarith [mul_pos h1 (show 0 < k by linarith)]
  exact div_nonneg (mul_nonneg h1.le h2) h3.le

theorem even_stiffness (a h g k : ℝ) : inPhase a a h (k*g) g = inPhase a a h g (k*g) := by
  unfold inPhase
  congr 1 <;> ring

theorem odd_stiffness (ha : 0 < a) (hh : 0 < h) (hg : 0 < g) (hk : 1 ≤ k) :
    antiPhase a a h (k*g) g = g*h/(2*a)*(shape a h-1/(shape a h*(1+k))) ∧
    antiPhase a a h g (k*g) = g*h/(2*a)*k*(shape a h-k/(shape a h*(1+k))) := by
  have hkp : 0 < k := by linarith
  have ht : 0 < shape a h := lt_trans zero_lt_one (shape_pos ha hh)
  unfold antiPhase s2
  constructor <;> field_simp <;> unfold shape <;> field_simp
  ring

theorem ratio (ht : 1 < t) (hk : 1 ≤ k) :
    k*(t-k/(t*(1+k))) = (1+excess t k)*(t-1/(t*(1+k))) := by
  have ht' : 0 < t := by linarith
  have hk' : 0 < k := by linarith
  have hn : 0 < t^2*(1+k)-1 := by nlinarith [mul_pos (pow_pos ht' 2) hk']
  unfold excess
  field_simp
  ring

theorem layer_pair (ha : 0 < a) (hh : 0 < h) (hg : 0 < g) (hk : 1 ≤ k) :
    let N := soft a h g k
    let D := hard a h g k
    let d := excess (shape a h) k
    N.PosDef ∧ D.PosDef ∧ Ends N (N+D) (1+1) (1+(1+d)) := by
  have hgk : 0 < k*g := mul_pos (by linarith) hg
  obtain ⟨hn,sn⟩ := physical ha ha hh hgk hg
  obtain ⟨hd,sd⟩ := physical ha ha hh hg hgk
  refine ⟨hn,hd,?_⟩
  have e := ModeRange.sharp hn hd sn sd
  obtain ⟨h₀,h₂⟩ := ModeRange.eigenvalues hn sn
  have hdiv : antiPhase a a h g (k*g)/antiPhase a a h (k*g) g =
      1+excess (shape a h) k := by
    rw [div_eq_iff h₂.ne', (odd_stiffness ha hh hg hk).2, (odd_stiffness ha hh hg hk).1,
      mul_assoc _ k,ratio (shape_pos ha hh) hk]
    ring
  have hd0 := excess_nonneg (shape_pos ha hh) hk
  have hl : (1:ℝ)+1 ≤ 1+(1+excess (shape a h) k) := by linarith
  rw [← even_stiffness, div_self h₀.ne',hdiv,min_eq_left hl,max_eq_right hl] at e
  exact e

theorem role_effect (ha : 0 < a) (hh : 0 < h) (hg : 0 < g) (hk : 1 ≤ k)
    (f q z : Trace) (hz : (soft a h g k+hard a h g k) *ᵥ z=f+q) :
    let N := soft a h g k
    let D := hard a h g k
    let d := excess (shape a h) k
    (from_all N D f q z (1/2) ↔ d < 2) ∧ from_all D N q f z (1/2) ∧
    d/(2+2*d) < 1/2 ∧
    ∀ R, 0 ≤ R → (Uniform D N q f z (1/2) R ↔ d/(2+2*d) ≤ R) := by
  intro N D d
  obtain ⟨hn,hd,e⟩ := layer_pair ha hh hg hk
  have hr : (D+N) *ᵥ z = q+f := by rw [add_comm D,hz,add_comm]
  have hp : 0 ≤ d := excess_nonneg (shape_pos ha hh) hk
  refine ⟨(half_iff hn hd e hz).trans ?_,(reverse_half hn hd e hz).mpr (by norm_num),
    ?_,?_⟩
  · constructor <;> intro h' <;> linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · intro R hR
    have rev : Ends D (D+N) (1+1/(1+d)) (1+1/1) := switch hn hd e
    rw [uniform_iff hd hn.posSemidef hr hR,endpoints hd rev (by norm_num)]
    have heq : 1-1/2*(1+1/(1+d)) = d/(2+2*d) := by field_simp; ring
    rw [heq,max_eq_left]
    have hpos : 0 ≤ d/(2+2*d) := by positivity
    linarith

theorem square : excess (shape 1 1) 5 = 192/53 ∧
    excess (shape 1 1) 5 / (2 + 2*excess (shape 1 1) 5) = 96/245 := by
  norm_num [excess,shape]

theorem switch_test : (¬ from_all StripTest.receiver StripTest.sender
    StripTest.load 0 StripTest.solution (1/2)) ∧
    from_all StripTest.sender StripTest.receiver 0 StripTest.load StripTest.solution (1/2) := by
  have he : (soft 1 1 1 5+hard 1 1 1 5) *ᵥ StripTest.solution = StripTest.load+0 := by
    simpa only [soft,hard,mul_one,StripTest.receiver,StripTest.sender] using StripTest.balance
  obtain ⟨h₁,h₂,_⟩ := role_effect (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ he
  have hs : ¬ from_all (soft 1 1 1 5) (hard 1 1 1 5)
      StripTest.load 0 StripTest.solution (1/2) := by rw [h₁,square.1]; norm_num
  have hl : StripTest.receiver = soft 1 1 1 5 := by simp only [soft,StripTest.receiver,mul_one]
  have hr : StripTest.sender = hard 1 1 1 5 := by simp only [hard,StripTest.sender,mul_one]
  rw [hl,hr]
  exact ⟨hs,h₂⟩

end LayerOrder

-- Export the real direct references, including Mathlib, for this separate check.
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.map Prod.fst |>.filter (fun n => n.getRoot == `LayerOrder)
  unless names.contains `LayerOrder.role_effect && names.contains `LayerOrder.switch_test do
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
    IO.println ("MECHLAYERORDER " ++ record.compress)

#print axioms LayerOrder.shape_pos
#print axioms LayerOrder.excess_nonneg
#print axioms LayerOrder.even_stiffness
#print axioms LayerOrder.odd_stiffness
#print axioms LayerOrder.ratio
#print axioms LayerOrder.layer_pair
#print axioms LayerOrder.role_effect
#print axioms LayerOrder.square
#print axioms LayerOrder.switch_test
