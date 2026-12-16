module
public import SearchSpace

@[expose] public section
noncomputable section
open Matrix Filter Topology DDM.MatrixEnergy DDM.LineFit DDM.SearchSpace DDM.SchurLine
namespace DDM.WindowDN

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N D : Matrix I I ℝ} {a b d : ℝ} {f z : I → ℝ}

/-- A moving trial space can include any memory, even dependent or zero columns. -/
def space (N D : Matrix I I ℝ) (d : ℝ) (f x p : I → ℝ) (history : Set (I → ℝ)) :=
  Submodule.span ℝ (insert (CoupledSearch.check N d (LineFit.residual N D f x) p) history)

def iterate (hn : N.PosDef) (D : Matrix I I ℝ) (d : ℝ)
    (f x : I → ℝ) (P : ℕ → (I → ℝ) → I → ℝ) (H : ℕ → (I → ℝ) → Set (I → ℝ)) :
    ℕ → I → ℝ
  | 0 => x
  | k+1 =>
    let u := iterate hn D d f x P H k
    Classical.choose (attained hn D f u (space N D d f u (P k u) (H k u)))

theorem admissible (hn : N.PosDef) (D : Matrix I I ℝ) (a b : ℝ) (hu : 0 ≤ d)
    (f x : I → ℝ) (P : ℕ → (I → ℝ) → I → ℝ) (H : ℕ → (I → ℝ) → Set (I → ℝ)) :
    CoupledSearch.Run N D a b d f (iterate hn D d f x P H) := by
  intro k
  let u := iterate hn D d f x P H k
  let W := space N D d f u (P k u) (H k u)
  let p := CoupledSearch.check N d (LineFit.residual N D f u) (P k u)
  have hp : p ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  rw [iterate]
  refine ⟨p,?_,contains_line (Classical.choose_spec (attained hn D f u W)) hp a b⟩
  change Q N (LineFit.residual N D f u-p) ≤ d * Q N (LineFit.residual N D f u)
  unfold p CoupledSearch.check
  split
  · assumption
  · rw [sub_self,show Q N 0 = 0 by simp [Q]]
    exact mul_nonneg hu (nonneg hn.posSemidef _)

theorem converges (hn : N.PosDef) (hd : D.PosSemidef)
    (h : SharpDN.Ends N (N+D) a b) (hu : 0 ≤ d) (hc : d < 4*a*b/(a+b)^2)
    (hz : (N+D) *ᵥ z = f) (x : I → ℝ)
    (P : ℕ → (I → ℝ) → I → ℝ) (H : ℕ → (I → ℝ) → Set (I → ℝ)) :
    Tendsto (iterate hn D d f x P H) atTop (𝓝 z) := by
  have hm : 0 < margin a b d := by
    rw [margin,threshold h.1 h.2.1]
    exact sub_pos.mpr hc
  exact CoupledSearch.limit hn hd h hu hm hz (admissible hn D a b hu f x P H)

end DDM.WindowDN
