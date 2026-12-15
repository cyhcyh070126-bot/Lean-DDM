module

public import DDM.VonNeumann
public import DDM.Stable

@[expose] public section
/-! Ciaramella and Gander (2018), Part III, Theorem 2.6.
All sums in this file are algebraic sums, including before closedness is proved. -/
open Filter Topology
noncomputable section
namespace DDM.ClosedSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (A B : Submodule ℝ V)

def BoundedSplit (C : ℝ) : Prop :=
  ∀ x ∈ A ⊔ B, ∃ u ∈ A, ∃ v ∈ B, u + v = x ∧ max ‖u‖ ‖v‖ ≤ C * ‖x‖

variable [CompleteSpace V] [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]

theorem lift (h : IsClosed (↑(A ⊔ B) : Set V)) : ∃ C > 0, BoundedSplit A B C := by
  let : CompleteSpace A := (VonNeumann.closed A).completeSpace_coe
  let : CompleteSpace B := (VonNeumann.closed B).completeSpace_coe
  let : CompleteSpace ↥(A ⊔ B) := h.completeSpace_coe
  let T := (A.subtypeL.coprod B.subtypeL).codRestrict (A ⊔ B)
    (fun x => Submodule.mem_sup.mpr ⟨_, x.1.property, _, x.2.property, rfl⟩)
  have onto : Function.Surjective T := by
    intro x
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp x.property
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩), Subtype.ext e⟩
  obtain ⟨C,hC,hT⟩ := T.exists_preimage_norm_le onto
  refine ⟨C,hC,fun x hx => ?_⟩
  obtain ⟨w,hw,hb⟩ := hT ⟨x,hx⟩
  exact ⟨_,w.1.property,_,w.2.property,congrArg Subtype.val hw,hb⟩

theorem reduced {C : ℝ} (hc : 0 < C)
    (control : ∀ u ∈ A, u ∈ (A ⊓ B)ᗮ → ∀ v ∈ B, ‖u‖ ≤ C * ‖u+v‖) :
    IsClosed (↑(A ⊔ B) : Set V) := by
  let J := A ⊓ B
  let : J.HasOrthogonalProjection := VonNeumann.projectable A B
  let R := A ⊓ Jᗮ
  have hr : IsClosed (R : Set V) := (VonNeumann.closed A).inter J.isClosed_orthogonal
  let : CompleteSpace R := hr.completeSpace_coe
  let : CompleteSpace B := (VonNeumann.closed B).completeSpace_coe
  let T := R.subtypeL.coprod B.subtypeL
  have he : (↑(A ⊔ B) : Set V) = Set.range T := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
      have hp := J.starProjection_apply_mem u
      refine ⟨(⟨u-J.starProjection u, A.sub_mem hu hp.1,
        Submodule.sub_starProjection_mem_orthogonal u⟩,
        ⟨J.starProjection u+v, B.add_mem hp.2 hv⟩), ?_⟩
      exact (add_assoc _ _ _).symm.trans (congrArg (· + v) (sub_add_cancel _ _))
    · rintro ⟨w,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,w.1.property.1,_,w.2.property,rfl⟩
  rw [he]
  apply AntilipschitzWith.isClosed_range (K := ⟨1+C,by linarith⟩) _ T.uniformContinuous
  apply T.antilipschitz_of_bound
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  change max ‖u‖ ‖v‖ ≤ (1+C) * ‖u+v‖
  have hb := control u hu.1 hu.2 v hv
  have hv' := norm_sub_le (u+v) u
  rw [add_sub_cancel_left] at hv'
  exact max_le (by linarith [norm_nonneg (u+v)]) (by linarith)

theorem closed_iff :
    IsClosed (↑(A ⊔ B) : Set V) ↔ ∃ C > 0, BoundedSplit A B C := by
  refine ⟨lift A B, ?_⟩
  rintro ⟨C,hc,h⟩
  apply reduced A B hc
  intro u hu hj v hv
  obtain ⟨a,ha,b,hb,e,hm⟩ := h _ (Submodule.mem_sup.mpr ⟨u,hu,v,hv,rfl⟩)
  have d : a-u = v-b := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm v]; exact e
  have hd : a-u ∈ A ⊓ B := ⟨A.sub_mem ha hu, d.symm ▸ B.sub_mem hv hb⟩
  have hz := (Submodule.mem_orthogonal _ _).mp hj _ hd
  have hsq := norm_add_sq_real (a-u) u
  rw [sub_add_cancel, hz, mul_zero, add_zero] at hsq
  apply le_trans _ (max_le_iff.mp hm).1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖a-u‖])

theorem dual_closed (h : IsClosed (↑(A ⊔ B) : Set V)) :
    IsClosed (↑(Aᗮ ⊔ Bᗮ) : Set V) := by
  obtain ⟨C,hc,hs⟩ := lift A B h
  let : CompleteSpace ↥(A ⊔ B) := h.completeSpace_coe
  apply reduced Aᗮ Bᗮ hc
  intro y hy hj z hz
  rw [Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal] at hj
  obtain ⟨a,ha,b,hb,e,hm⟩ := hs y hj
  have h1 := (A.mem_orthogonal' y).mp hy a ha
  have h2 := (B.mem_orthogonal' z).mp hz b hb
  have eq : inner ℝ (y+z) b = ‖y‖^2 := by
    rw [inner_add_left,h2,add_zero,← real_inner_self_eq_norm_sq]
    conv_rhs => rhs; rw [← e]
    rw [inner_add_right,h1,zero_add]
  have hle := (real_inner_le_norm (y+z) b).trans
    (mul_le_mul_of_nonneg_left (max_le_iff.mp hm).2 (norm_nonneg _))
  rw [eq] at hle
  rcases (norm_nonneg y).eq_or_lt with he|hp
  · rw [← he]; exact mul_nonneg hc.le (norm_nonneg _)
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hle]

theorem orthogonal_iff :
    IsClosed (↑(A ⊔ B) : Set V) ↔ IsClosed (↑(Aᗮ ⊔ Bᗮ) : Set V) := by
  refine ⟨dual_closed A B, fun h => ?_⟩
  simpa only [Submodule.orthogonal_orthogonal] using dual_closed Aᗮ Bᗮ h

theorem stable_of_top (h : A ⊔ B = ⊤) : ∃ K, 1 ≤ K ∧ Projection.Stable A B K := by
  obtain ⟨C,hc,hs⟩ := lift A B (by rw [h]; exact isClosed_univ)
  refine ⟨1+2*C^2,by linarith [sq_nonneg C],fun x => ?_⟩
  obtain ⟨u,hu,v,hv,e,hm⟩ := hs x (by rw [h]; trivial)
  refine ⟨u,hu,v,hv,e,?_⟩
  have hx := pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp hm).1 2
  have hy := pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp hm).2 2
  linarith only [hx,hy,sq_nonneg ‖x‖]

theorem convergence (h : A ⊔ B = ⊤) (x : V) :
    Tendsto (fun n : ℕ => ‖(Projection.additive A B)^[n] x‖^2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ‖(Projection.sweep A B)^[n] x‖^2) atTop (𝓝 0) := by
  obtain ⟨_,hk,hs⟩ := stable_of_top A B h
  exact ⟨Projection.additive_converge A B hk hs x, Projection.sweep_converge A B hk hs x⟩

end DDM.ClosedSum
