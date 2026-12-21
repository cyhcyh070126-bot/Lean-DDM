module
public import Compression

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]

variable {D N M : Form X} {B F : Form V}

/-- Positive definite symmetric form. -/
def PD (B : Form V) : Prop := Pos B ∧ ∀ x, x ≠ 0 → 0 < B x x

theorem PD.increase (hb : PD B) (hg : Pos (F-B)) : PD F :=
  ⟨hb.1.plus_gap hg,fun x hx => (hb.2 x hx).trans_le (hg.bounds x)⟩

theorem PD.nondegenerate (h : PD B) : B.Nondegenerate := by
  constructor <;> intro v hv <;> by_contra hn <;> exact (h.2 v hn).ne' (hv v)

theorem PD.pull_inj (h : PD D) {E : V →ₗ[ℝ] X} (he : Function.Injective E) :
    PD (pull E D) := by
  refine ⟨h.1.pullback E,fun v hv => h.2 (E v) ?_⟩
  exact fun e => hv (he (e.trans (map_zero E).symm))

def Reciprocal (B : Form V) (H : Form (Load V)) : Prop :=
  ∀ x g, H (B x) g = g x

variable {H G : Form (Load V)} [FiniteDimensional ℝ V]

theorem PD.solve (hb : PD B) (f : Load V) : ∃ x, B x = f :=
  (B.toDual hb.nondegenerate).surjective f

theorem PD.inverse (hb : PD B) : ∃ H, PD H ∧ Reciprocal B H := by
  let e := B.toDual hb.nondegenerate
  refine ⟨pull e.symm.toLinearMap B,hb.pull_inj e.symm.injective,?_⟩
  intro x g
  change B (e.symm (e x)) (e.symm g) = _
  rw [e.symm_apply_apply,hb.1.1.eq]
  exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hb.nondegenerate) g x

theorem dual_inverse (h : PD H) : ∃ B, PD B ∧ Reciprocal B H := by
  obtain ⟨G,hg,e⟩ := h.inverse
  let j := (Module.evalEquiv ℝ V).toLinearMap
  refine ⟨pull j G,hg.pull_inj (Module.evalEquiv ℝ V).injective,?_⟩
  intro x g
  obtain ⟨u,hu⟩ := h.solve (j x)
  have hx : pull j G x = u := by
    apply LinearMap.ext
    intro y
    rw [pull_eval,← hu,e]
    rfl
  rw [hx,hu]
  rfl

/-- A supporting affine functional of the dual energy. -/
theorem dual_bound (hb : PD B) (e : Reciprocal B H) (x : V) (f : Load V) :
    2*f x - B x x ≤ H f f := by
  obtain ⟨y,rfl⟩ := hb.solve f
  rw [e]
  have h := hb.1.2 (x-y)
  simp only [map_sub,LinearMap.sub_apply,hb.1.1.eq x y] at h
  linarith only [h]

theorem inverse_order (hb : PD B) (hf : PD F) (hh : PD H) (hg : PD G)
    (eb : Reciprocal B H) (ef : Reciprocal F G) : Pos (F-B) ↔ Pos (H-G) := by
  constructor
  · intro h
    constructor
    · constructor
      intro x y
      simp only [LinearMap.sub_apply,hh.1.1.eq x y,hg.1.1.eq x y]
    intro f
    obtain ⟨x,rfl⟩ := hf.solve f
    rw [LinearMap.sub_apply,LinearMap.sub_apply,ef]
    linarith only [dual_bound hb eb x (F x),h.bounds x]
  intro h
  constructor
  · constructor
    intro x y
    simp only [LinearMap.sub_apply,hb.1.1.eq x y,hf.1.1.eq x y]
  intro x
  have hp := h.bounds (B x)
  rw [eb] at hp
  rw [LinearMap.sub_apply,LinearMap.sub_apply]
  linarith only [dual_bound hf ef x (B x),hp]

theorem inverse_interval {A : Form V} {P : Form (Load V)}
    (hb : PD B) (hf : PD F) (ha : PD A) (hh : PD H) (hg : PD G) (hp : PD P)
    (eb : Reciprocal B H) (ef : Reciprocal F G) (ea : Reciprocal A P) :
    Fits B F A ↔ Fits G H P := by
  rw [Fits,Fits,inverse_order hb ha hh hp eb ea,inverse_order ha hf hp hg ea ef,and_comm]

end DDM.Probes
