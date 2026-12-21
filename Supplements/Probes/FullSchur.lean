module
public import MatrixMinimax
public import TraceInterval

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy
namespace DDM.Probes
variable {I J : Type*} [Fintype I] [Fintype J]
variable {L U D : Matrix J J ℝ} {α κ : ℝ}


def traceMap (I J : Type*) : (I ⊕ J → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun u := fun j => u (.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stiff_pd (h : L.PosDef) : PD (stiffness L) :=
  ⟨stiff_pos h,fun _ hn => SharpDN.positive h hn⟩

variable [DecidableEq I] {A C : Matrix I I ℝ} {B E : Matrix I J ℝ}

theorem block_trace (hl : (fromBlocks A B Bᴴ L).PosDef) :
    Condenses (traceMap I J) (stiffness (fromBlocks A B Bᴴ L)) (stiffness (Schur.S A B L)) := by
  intro x
  let v := Schur.recover A B 0 x
  let g := Schur.S A B L *ᵥ x
  have h := (Schur.condensation hl 0 v g x).mpr ⟨rfl,by simp [g,Schur.rhs]⟩
  refine ⟨Sum.elim v x,rfl,?_⟩
  apply LinearMap.ext
  intro w
  change w ⬝ᵥ (fromBlocks A B Bᴴ L *ᵥ Sum.elim v x) = (traceMap I J w) ⬝ᵥ g
  have hw : w = Sum.elim (w ∘ Sum.inl) (traceMap I J w) := by
    funext i
    cases i <;> rfl
  rw [h]
  conv_lhs => rw [hw]
  rw [sumElim_dotProduct_sumElim,dotProduct_zero,zero_add]

def admissible (A : Matrix I I ℝ) (B : Matrix I J ℝ) (L : Matrix J J ℝ)
    (C : Matrix I I ℝ) (E : Matrix I J ℝ) (U : Matrix J J ℝ) :=
  Realizable (traceMap I J) (stiffness (fromBlocks A B Bᴴ L))
    (stiffness (fromBlocks C E Eᴴ U))

theorem block_interval (hl : (fromBlocks A B Bᴴ L).PosDef) (hu : (fromBlocks C E Eᴴ U).PosDef)
    (hd : (fromBlocks C E Eᴴ U - fromBlocks A B Bᴴ L).PosSemidef) (W : Form (J → ℝ)) :
    Fits (stiffness (Schur.S A B L)) (stiffness (Schur.S C E U)) W ↔
      admissible A B L C E U W :=
  trace_interval (stiff_pd hl) (stiff_gap hl hu hd) (block_trace hl) (block_trace hu) W

/-- An adversary for every proposed trace is realizable before condensation.
The full interval allows dense coupling and the load acts on the trace. -/
theorem full_minimax [Nonempty J] [DecidableEq J]
    (hl : (fromBlocks A B Bᴴ L).PosDef) (hu : (fromBlocks C E Eᴴ U).PosDef)
    (hd : (fromBlocks C E Eᴴ U - fromBlocks A B Bᴴ L).PosSemidef) :
    let N := Schur.S A B L
    let M := Schur.S C E U
    ∃ a k, 1 ≤ k ∧ SharpDN.Ends N M a k ∧ ∀ f,
      Sharp (admissible A B L C E U) (stiffness N) (force f)
        (centerSol N M k f) (budgetSol N M k f) := by
  obtain ⟨a,k,hk,he,all⟩ := schur_minimax hl hu hd
  exact ⟨a,k,hk,he,fun f => (all f).change (block_interval hl hu hd)⟩

end DDM.Probes
