module
public import LineFit
public import VaryingTrace

@[expose] public section
noncomputable section
open Matrix Filter Topology DDM.MatrixEnergy DDM.SchurLine DDM.LineFit
namespace DDM.CoupledSearch

variable {I : Type} [Fintype I] [DecidableEq I]
variable {N D A C : Matrix I I ℝ} {a b d : ℝ} {f z : I → ℝ}

def Run (N D : Matrix I I ℝ) (a b d : ℝ) (f : I → ℝ) (X : ℕ → I → ℝ) : Prop :=
  ∀ k, ∃ p, Q N (residual N D f (X k)-p) ≤ d * score N D f (X k) ∧
    Dominates N D a b f (X k) p (X (k+1))

theorem residual_error (hn : N.PosDef) (hd : D.PosSemidef) (hz : (N+D) *ᵥ z = f)
    (x : I → ℝ) : Q N (x-z) ≤ Q (N+D) (x-z) ∧ Q (N+D) (x-z) ≤ score N D f x := by
  constructor
  · have he (y) : Q (N+D) y = Q N y + Q D y := by
      simp only [Q,add_mulVec,dotProduct_add]
    rw [he]
    exact le_add_of_nonneg_right (nonneg hd _)
  · exact reference_bound hn hd (by rw [equation hn,mulVec_sub,hz])

variable {X : ℕ → I → ℝ}

theorem rate (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (hu : 0 ≤ d) (hc : 0 < margin a b d)
    (hx : Run N D a b d f X) (k : ℕ) :
    score N D f (X k) ≤ (factor a b d)^k * score N D f (X 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p,hp,hy⟩ := hx k
    rw [pow_succ',mul_assoc]
    exact (progress hn hd h hu hc hp hy).trans
      (mul_le_mul_of_nonneg_left ih (factor_range hu hc).1)

theorem limit [Nonempty I] (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (hu : 0 ≤ d) (hc : 0 < margin a b d)
    (hz : (N+D) *ᵥ z = f) (hx : Run N D a b d f X) :
    Tendsto X atTop (𝓝 z) := by
  rw [SharpDN.energy_topology hn]
  obtain ⟨hl,ht⟩ := factor_range hu hc
  have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one hl ht).mul_const (score N D f (X 0))
  rw [zero_mul] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
  · exact fun _ => nonneg hn.posSemidef _
  · intro n
    obtain ⟨h1,h2⟩ := residual_error hn hd hz (X n)
    exact h1.trans (h2.trans (rate hn hd h hu hc hx n))

def check (N : Matrix I I ℝ) (d : ℝ) (r p : I → ℝ) :=
  if Q N (r-p) ≤ d*Q N r then p else r

def solve (N D : Matrix I I ℝ) (a b d : ℝ) (f x : I → ℝ)
    (P E : ℕ → (I → ℝ) → I → ℝ) : ℕ → I → ℝ
  | 0 => x
  | k+1 =>
    let u := solve N D a b d f x P E k
    LineFit.select N D a b f u (check N d (residual N D f u) (P k u)) (E k u)

theorem guarded (hn : N.PosDef) (D : Matrix I I ℝ) (a b : ℝ) (hu : 0 ≤ d)
    (f x : I → ℝ) (P E : ℕ → (I → ℝ) → I → ℝ) :
    Run N D a b d f (solve N D a b d f x P E) := by
  intro k
  rw [solve]
  refine ⟨_,?_,selected hn D a b f _ _ _⟩
  unfold check score
  split
  · assumption
  · rw [sub_self,show Q N 0 = 0 by simp [Q]]
    exact mul_nonneg hu (nonneg hn.posSemidef _)

theorem certified [Nonempty I] (hn : N.PosDef) (hd : D.PosSemidef) (f : I → ℝ) :
    ∃ z a b, (N+D) *ᵥ z = f ∧ 1 ≤ a ∧ SharpDN.Ends N (N+D) a b ∧
      ∀ d : ℝ, 0 ≤ d → d < 4*a*b/(a+b)^2 →
      ∀ (x : I → ℝ) (P E : ℕ → (I → ℝ) → I → ℝ),
        Tendsto (solve N D a b d f x P E) atTop (𝓝 z) := by
  obtain ⟨z,a,b,hz,_,ha,h,_⟩ := SharpDN.dirichlet_neumann hn hd f 0
  rw [add_zero] at hz
  refine ⟨z,a,b,hz,ha,h,?_⟩
  intro d hu ht x P E
  have hc : 0 < margin a b d := by rw [margin,threshold h.1 h.2.1]; exact sub_pos.mpr ht
  exact limit hn hd h hu hc hz (guarded hn D a b hu f x P E)

open DDM.TraceRatio DDM.MortarWork

theorem observation [Nonempty I] (ha : A.PosDef) (hn : N.PosDef)
    (hg : 0 < (gain A N C)^2) (r y : I → ℝ)
    (hy : Q A (project A C *ᵥ r - y) ≤ (gain A N C)^2 * (d*Q N r)) :
    Q N (r - (project A C)⁻¹ *ᵥ y) ≤ d*Q N r := by
  apply le_of_mul_le_mul_left _ hg
  apply (NoisyTrace.stable ha hn C _).trans
  rw [mulVec_sub,TraceChange.onto (NoisyTrace.invertible ha hn C hg)]
  exact hy

theorem via_transfer [Nonempty I] (ha : A.PosDef) (hn : N.PosDef)
    (hd : D.PosSemidef) (h : SharpDN.Ends N (N+D) a b)
    (hu : 0 ≤ d) (hc : 0 < margin a b d) (hz : (N+D) *ᵥ z = f)
    (hg : 0 < (gain A N C)^2) (Y : ℕ → I → ℝ)
    (hy : ∀ k, Q A (project A C *ᵥ residual N D f (X k) - Y k) ≤
      (gain A N C)^2 * (d * score N D f (X k)))
    (hx : ∀ k, Dominates N D a b f (X k) ((project A C)⁻¹ *ᵥ Y k) (X (k+1))) :
    Tendsto X atTop (𝓝 z) :=
  limit hn hd h hu hc hz (fun k => ⟨_,observation ha hn hg _ _ (hy k),hx k⟩)

end DDM.CoupledSearch
