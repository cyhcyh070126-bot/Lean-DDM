module
public import LineBarrier

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.SchurLine
namespace DDM.LineFit

variable {I : Type} [Fintype I] {N D : Matrix I I ℝ} {a b d : ℝ}

/-- Total even at a zero direction. -/
def step (N : Matrix I I ℝ) (r v : I → ℝ) := (v ⬝ᵥ (N *ᵥ r)) / Q N v

theorem minimum (hn : N.PosDef) (r v : I → ℝ) (t : ℝ) :
    Q N (r - step N r v • v) ≤ Q N (r - t • v) := by
  by_cases hv : v = 0
  · simp [hv]
  have h := SharpDN.positive hn hv
  have h1 : step N r v * Q N v = v ⬝ᵥ (N *ᵥ r) := div_mul_cancel₀ _ h.ne'
  rw [expand hn,expand hn,← h1]
  linarith only [mul_nonneg (sq_nonneg (t-step N r v)) h.le]

variable [DecidableEq I]

/-- Uniform reduction by searching only on the given line. -/
def Reduces (a b d : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (N D : Matrix J J ℝ),
    N.PosDef → D.PosSemidef → SharpDN.Ends N (N+D) a b →
    ∀ r p : J → ℝ, Q N (r-p) ≤ d*Q N r →
      ∃ t : ℝ, Q N (r - t • image N D a b p) ≤ q*Q N r

theorem sharp (ha : 1 ≤ a) (hab : a ≤ b) (hu : 0 ≤ d) :
    Reduces a b d ↔ d < 4*a*b/(a+b)^2 := by
  constructor
  · rintro ⟨q,_,hlt,hq⟩
    by_contra! hd
    obtain ⟨E,r,p,hs,he,hr,hp,ho⟩ := LineBarrier.obstruction ha hab hd
    obtain ⟨t,ht⟩ := hq (Fin 2) 1 E PosDef.one hs he r p hp
    exact (mul_lt_of_lt_one_left hr hlt).not_ge ((ho t).trans ht)
  · intro hd
    have hc : 0 < margin a b d := by
      rw [margin,threshold (by linarith : 0 < a) hab]
      exact sub_pos.mpr hd
    obtain ⟨hl,ht⟩ := factor_range hu hc
    refine ⟨_,hl,ht,?_⟩
    intro J _ _ M E hm he h r p hp
    exact ⟨_,decrease hm he h hu hc hp⟩

def residual (N D : Matrix I I ℝ) (f x : I → ℝ) := N⁻¹ *ᵥ ((N+D) *ᵥ x - f)

theorem equation (hn : N.PosDef) (D : Matrix I I ℝ) (f x : I → ℝ) :
    N *ᵥ residual N D f x = (N+D) *ᵥ x - f := by
  exact TraceChange.onto hn.isUnit _

def point (a b t : ℝ) (x p : I → ℝ) := x - (t*(2/(a+b))) • p

theorem transport (N D : Matrix I I ℝ) (f x p : I → ℝ) (a b t : ℝ) :
    residual N D f (point a b t x p) =
      residual N D f x - t • image N D a b p := by
  simp only [residual,point,mulVec_sub,mulVec_smul,image,MortarWork.project,
    ← mulVec_mulVec,smul_smul]
  abel

def score (N D : Matrix I I ℝ) (f x : I → ℝ) := Q N (residual N D f x)

/-- History, learned solvers or nonlinear updates may supply the extra candidate. -/
def select (N D : Matrix I I ℝ) (a b : ℝ) (f x p extra : I → ℝ) :=
  let t := step N (residual N D f x) (image N D a b p)
  let y := point a b t x p
  if score N D f extra ≤ score N D f y then extra else y

def Dominates (N D : Matrix I I ℝ) (a b : ℝ) (f x p y : I → ℝ) :=
  ∀ t : ℝ, score N D f y ≤ score N D f (point a b t x p)

theorem selected (hn : N.PosDef) (D : Matrix I I ℝ) (a b : ℝ) (f x p extra : I → ℝ) :
    Dominates N D a b f x p (select N D a b f x p extra) := by
  intro t
  let r := residual N D f x
  let v := image N D a b p
  have ht : score N D f (point a b (step N r v) x p) ≤
      score N D f (point a b t x p) := by
    rw [score,score,transport,transport]
    exact minimum hn r v t
  unfold select
  dsimp only
  split
  · rename_i h
    exact h.trans ht
  · exact ht

theorem progress (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (hu : 0 ≤ d) (hc : 0 < margin a b d)
    {f x p y : I → ℝ}
    (hp : Q N (residual N D f x - p) ≤ d * score N D f x)
    (hy : Dominates N D a b f x p y) :
    score N D f y ≤ factor a b d * score N D f x := by
  apply (hy (margin a b d/32)).trans
  rw [score,transport]
  exact decrease hn hd h hu hc hp

end DDM.LineFit
