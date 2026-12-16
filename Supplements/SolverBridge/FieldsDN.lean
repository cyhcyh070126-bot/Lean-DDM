module
public import CoupledSearch

@[expose] public section
noncomputable section
open Matrix Filter Topology DDM.MatrixEnergy DDM.Schur
open DDM.LineFit DDM.CoupledSearch
namespace DDM.FieldsDN

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq K]
variable {A : Matrix I I ℝ} {B : Matrix I J ℝ} {H : Matrix J J ℝ}
  {L : Matrix K K ℝ} {E : Matrix K J ℝ} {R : Matrix J J ℝ}

def field (A : Matrix I I ℝ) (B : Matrix I J ℝ) (f : I → ℝ) (x : J → ℝ) :=
  Sum.elim (recover A B f x) x

theorem field_energy (h : (fromBlocks A B Bᴴ H).PosDef) (f : I → ℝ) (x z : J → ℝ) :
    Q (fromBlocks A B Bᴴ H) (field A B f x - field A B f z) =
    Q (S A B H) (x-z) := by
  have he : field A B f x - field A B f z =
      Sum.elim (-((A⁻¹ * B) *ᵥ (x-z))) (x-z) := by
    have hu : recover A B f x - recover A B f z = -((A⁻¹ * B) *ᵥ (x-z)) := by
      simp only [recover,← mulVec_mulVec,mulVec_sub]
      abel
    funext j
    cases j with
    | inl i => exact congrFun hu i
    | inr i => rfl
  rw [he]
  simpa only [energy,Q,star_trivial] using harmonic_value h (x-z)

theorem mechanical (h : (fromBlocks A B Bᴴ H).PosDef)
    (g : (fromBlocks L E Eᴴ R).PosDef) (l : I → ℝ) (r : K → ℝ)
    (u v z : J → ℝ) :
    (S A B H + S L E R) *ᵥ z = rhs A B l u + rhs L E r v ↔
    A *ᵥ recover A B l z + B *ᵥ z = l ∧
    L *ᵥ recover L E r z + E *ᵥ z = r ∧
    (Bᴴ *ᵥ recover A B l z + H *ᵥ z - u) +
      (Eᴴ *ᵥ recover L E r z + R *ᵥ z - v) = 0 := by
  have hx := (inner_row h l (recover A B l z) z).mpr rfl
  have hy := (inner_row g r (recover L E r z) z).mpr rfl
  rw [and_iff_right hx,and_iff_right hy,
    Interface.recovered_reaction h l _ u z hx,Interface.recovered_reaction g r _ v z hy,
    Interface.balance_iff]

variable [DecidableEq J]

theorem full_error (h : (fromBlocks A B Bᴴ H).PosDef)
    (g : (fromBlocks L E Eᴴ R).PosDef) (l : I → ℝ) (r : K → ℝ)
    (f x z : J → ℝ) (hz : (S A B H + S L E R) *ᵥ z = f) :
    Q (fromBlocks A B Bᴴ H) (field A B l x - field A B l z) +
    Q (fromBlocks L E Eᴴ R) (field L E r x - field L E r z) ≤
      score (S A B H) (S L E R) f x := by
  rw [field_energy h,field_energy g]
  have he := (residual_error (positive h) (positive g).posSemidef hz x).2
  simpa only [Q,add_mulVec,dotProduct_add] using he

omit [DecidableEq J] in
theorem continuous_field (A : Matrix I I ℝ) (B : Matrix I J ℝ) (l : I → ℝ) :
    Continuous (field A B l) := by
  apply continuous_pi
  rintro (i|j)
  · change Continuous (fun x => recover A B l x i)
    simp only [recover,mulVec,dotProduct,Pi.sub_apply]
    fun_prop
  · exact continuous_apply j

theorem two_blocks [Nonempty J] (h : (fromBlocks A B Bᴴ H).PosDef)
    (g : (fromBlocks L E Eᴴ R).PosDef) (l : I → ℝ) (r : K → ℝ)
    (u v : J → ℝ) :
    ∃ z a b, 1 ≤ a ∧ SharpDN.Ends (S A B H) (S A B H + S L E R) a b ∧
      (A *ᵥ recover A B l z + B *ᵥ z = l ∧
       L *ᵥ recover L E r z + E *ᵥ z = r ∧
       (Bᴴ *ᵥ recover A B l z + H *ᵥ z - u) +
       (Eᴴ *ᵥ recover L E r z + R *ᵥ z - v) = 0) ∧
      ∀ d : ℝ, 0 ≤ d → d < 4*a*b/(a+b)^2 →
      ∀ (x : J → ℝ) (P W : ℕ → (J → ℝ) → J → ℝ),
      let X := solve (S A B H) (S L E R) a b d (rhs A B l u + rhs L E r v) x P W
      Tendsto X atTop (𝓝 z) ∧
      Tendsto (field A B l ∘ X) atTop (𝓝 (field A B l z)) ∧
      Tendsto (field L E r ∘ X) atTop (𝓝 (field L E r z)) := by
  obtain ⟨z,a,b,hz,ha,he,hc⟩ :=
    certified (positive h) (positive g).posSemidef (rhs A B l u + rhs L E r v)
  refine ⟨z,a,b,ha,he,(mechanical h g l r u v z).mp hz,?_⟩
  intro d hd ht x P W
  have hx := hc d hd ht x P W
  exact ⟨hx,(continuous_field A B l).continuousAt.tendsto.comp hx,
    (continuous_field L E r).continuousAt.tendsto.comp hx⟩

end DDM.FieldsDN
